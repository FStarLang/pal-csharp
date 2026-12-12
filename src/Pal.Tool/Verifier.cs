using System.Diagnostics;
using Pal.Compiler.Diagnostics;

namespace Pal.Tool;

internal static class Verifier
{
    private static readonly string[] Options = [
        "--cache_checked_modules", "--cache_dir", "cache", "--include", "cache",
        "--include", "pulse", "--include", "generated",
        "--already_cached", "Prims,FStar,Pulse,Pulse.Main,Pulse.Nolib,Pulse.Class,Pulse.Lib,PulseCore"
    ];

    internal static int Run(string output, Func<string, int> translate, bool make, int? jobs, bool fresh, List<string> inputs)
    {
        var directory = Directory.CreateDirectory(output);
        using var outputLock = new FileStream(Path.Combine(directory.FullName, ".palcs.lock"),
            FileMode.OpenOrCreate, FileAccess.ReadWrite, FileShare.None);
        var report = Path.Combine(output, VerificationDiagnostic.FileName);
        File.Delete(report);
        // Never mix evidence from different runs, especially after a failed proof.
        var work = directory.CreateSubdirectory(Path.Combine("runs",
            $"{DateTime.UtcNow:yyyyMMddTHHmmssZ}-{Guid.NewGuid():N}"));
        Console.Error.WriteLine($"palcs: audit directory: {work.FullName}");
        if (make)
        {
            var inputDir = work.CreateSubdirectory("inputs");
            for (var i = 0; i < inputs.Count; i++)
                File.Copy(inputs[i], Path.Combine(inputDir.FullName, $"{i}-{Path.GetFileName(inputs[i])}.txt"));
            File.WriteAllText(Path.Combine(inputDir.FullName, "paths.json"),
                System.Text.Json.JsonSerializer.Serialize(inputs.Select(Path.GetFullPath)));
        }

        var generated = work.CreateSubdirectory("generated").FullName;
        var status = translate(generated);
        if (status != 0) return status;
        var workspace = make ? new ProofWorkspace(directory.FullName, fresh) : null;
        var toolchain = Toolchain.Resolve(workspace?.Previous);
        work.CreateSubdirectory("cache");
        var pulse = work.CreateSubdirectory("pulse").FullName;
        var bundled = Path.Combine(AppContext.BaseDirectory, "pulse");
        foreach (var file in Sources(bundled))
            File.Copy(file, Path.Combine(pulse, Path.GetFileName(file)));
        var sources = Sources(pulse).Concat(Sources(generated))
            .Select(p => Path.GetRelativePath(work.FullName, p).Replace(Path.DirectorySeparatorChar, '/')).ToArray();

        var log = Path.Combine(work.FullName, "messages");
        using (var writer = File.CreateText(log))
            status = workspace != null ? Make(toolchain, workspace, work.FullName, sources, writer, jobs)
                : Check(toolchain.Exe, work.FullName, sources, writer).GetAwaiter().GetResult();
        using var reader = File.OpenText(log);
        var auditReport = Path.Combine(work.FullName, VerificationDiagnostic.FileName);
        var reported = Report.Run(generated, quiet: true, input: reader, reportPath: auditReport);
        if (reported != 0) return reported;
        File.Copy(auditReport, report, overwrite: true);
        return status;
    }

    private static IEnumerable<string> Sources(string dir) =>
        Directory.EnumerateFiles(dir).Where(p => Path.GetExtension(p) is ".fst" or ".fsti");

    private sealed record Rule(string Source, string[] Needs);

    private static Dictionary<string, Rule> LocalRules(string graph)
    {
        var all = new Dictionary<string, Rule>(StringComparer.Ordinal);
        foreach (var block in graph.ReplaceLineEndings("\n").Split("\n\n"))
        {
            var lines = block.Trim().Split(" \\\n\t", StringSplitOptions.None);
            if (!lines[0].StartsWith("cache/", StringComparison.Ordinal) ||
                !lines[0].EndsWith(".checked:", StringComparison.Ordinal)) continue;
            if (lines.Length < 2) throw new InvalidDataException("Malformed F* dependency rule.");
            var key = lines[0][..^1];
            var src = lines[1].Replace("\\ ", " ");
            if (!all.TryAdd(key, new(src, lines.Skip(2).Where(p => p.StartsWith("cache/", StringComparison.Ordinal)).ToArray())))
                throw new InvalidDataException($"Conflicting Pulse modules: {key}");
        }

        return all;
    }

    private static string Key(string file) => "cache/" + Path.GetFileName(file) + ".checked";

    // Select the local proof closure from F*'s full-library dependency analysis.
    private static Dictionary<string, Rule> Plan(string graph, string[] sources)
    {
        var all = LocalRules(graph);
        foreach (var src in sources)
            if (!all.TryGetValue(Key(src), out var rule) || rule.Source != src)
                throw new InvalidDataException($"F* did not resolve a unique dependency rule for {src}.");
        var needed = new Dictionary<string, Rule>(StringComparer.Ordinal);
        var pending = new Stack<string>(sources.Where(p => p.StartsWith("generated/", StringComparison.Ordinal)).Select(Key));
        while (pending.TryPop(out var key))
        {
            if (!all.TryGetValue(key, out var rule))
                throw new InvalidDataException($"Missing F* dependency rule for {key}.");
            if (!needed.TryAdd(key, rule)) continue;
            foreach (var prerequisite in rule.Needs) pending.Push(prerequisite);
            // Importing an interface alone does not establish that its implementation verifies.
            if (Path.GetExtension(rule.Source) == ".fsti" &&
                all.ContainsKey(Key(Path.ChangeExtension(rule.Source, ".fst"))))
                pending.Push(Key(Path.ChangeExtension(rule.Source, ".fst")));
        }
        return needed;
    }

    private static async Task<int> Check(string exe, string work, string[] sources, TextWriter log)
    {
        Console.Error.WriteLine("palcs verify: resolving F* module dependencies");
        var dep = await Invoke(exe, work, ["--dep", "full", "-o", "deps", .. sources]);
        if (dep.Status != 0)
        {
            Console.Error.Write(dep.Messages);
            return dep.Status;
        }
        var remaining = Plan(File.ReadAllText(Path.Combine(work, "deps")), sources);
        Console.Error.WriteLine($"palcs verify: checking {remaining.Count} Pulse modules and interfaces");
        int started = 0, total = remaining.Count;
        while (remaining.Count > 0)
        {
            var ready = remaining.Where(p => !p.Value.Needs.Any(remaining.ContainsKey)).ToArray();
            if (ready.Length == 0) throw new InvalidDataException("Cycle in the F* dependency graph.");
            foreach (var p in ready)
            {
                Console.Error.WriteLine($"palcs verify: [{++started}/{total}] starting F* on {p.Value.Source}");
                var result = await Invoke(exe, work, ["--message_format", "json", p.Value.Source]);
                log.Write(result.Messages);
                if (result.Status != 0) return result.Status;
                remaining.Remove(p.Key);
            }
        }
        return 0;
    }

    private static int Make(Toolchain.Identity toolchain, ProofWorkspace workspace, string audit, string[] sources, TextWriter log, int? jobs)
    {
        var exe = toolchain.Exe;
        var work = workspace.Root;
        // The included dependency file and the recipe expand these paths in Make
        // and the shell. Reject syntax, rather than trying to escape it twice.
        static bool Safe(char c) => char.IsLetterOrDigit(c) || c is '/' or '.' or '-' or '_';
        var names = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        foreach (var path in sources)
        {
            if (!path.All(Safe)) throw new InvalidDataException($"Unsupported path in F* Makefile: {path}");
            if (!names.Add(Path.GetFileName(path))) throw new InvalidDataException($"Conflicting Pulse modules: {path}");
        }
        if (new[] { exe, toolchain.Z3, work }.Any(path => !path.All(c => Safe(c) || c == ' ')))
            throw new InvalidDataException("Unsupported toolchain or build directory path in F* Makefile.");

        using var resource = typeof(Verifier).Assembly.GetManifestResourceStream("palcs.Verification.mk")
            ?? throw new InvalidDataException("Missing verification Makefile template.");
        using var template = new StreamReader(resource);
        workspace.Prepare(audit, toolchain, template.ReadToEnd().Replace("@FSTAR_EXE@", exe).Replace("@Z3_EXE@", toolchain.Z3));
        (int Status, bool CacheReusable) result;
        try { result = RunMake(work, audit, sources, log, jobs); }
        finally { workspace.Snapshot(audit, toolchain); }
        if (result.CacheReusable) workspace.Commit(toolchain);
        return result.Status;
    }

    private static (int Status, bool CacheReusable) RunMake(string work, string audit, string[] sources, TextWriter log, int? jobs)
    {
        var rebuiltList = Path.Combine(work, "rebuilt-targets");
        File.Delete(rebuiltList);
        var start = new ProcessStartInfo("make") { WorkingDirectory = work, UseShellExecute = false };
        // A parent jobserver may schedule proofs, but inherited flags/overrides
        // must not skip recipes, hide failures, or change verification options.
        var flags = (Environment.GetEnvironmentVariable("MAKEFLAGS") ?? "").Split(' ', StringSplitOptions.RemoveEmptyEntries);
        if (flags.Any(f => f is "--just-print" or "--touch" or "--ignore-errors" or "--dry-run" ||
            (!f.StartsWith("--") && !f.Contains('=') && f.IndexOfAny(['n', 't', 'i']) >= 0)))
            throw new InvalidDataException("Make flags could finish without successfully checking every module");
        start.Environment["MAKEFLAGS"] = string.Join(' ', flags.Where(f => f.StartsWith("--jobserver-auth=", StringComparison.Ordinal)
            || f.StartsWith("--jobserver-fds=", StringComparison.Ordinal) || f == "-j" || (f.StartsWith("-j") && int.TryParse(f[2..], out _))));
        start.Environment.Remove("GNUMAKEFLAGS");
        start.Environment.Remove("MAKEFILES");
        if (jobs is int n) start.ArgumentList.Add($"-j{n}");
        start.ArgumentList.Add("verify");
        using var child = Process.Start(start) ?? throw new IOException("Could not start GNU Make.");
        child.WaitForExit();
        // Make owns dependency analysis and scheduling. Read its graph only to
        // collect diagnostics and ensure skipped jobs cannot look like success.
        var graph = Path.Combine(work, ".depend");
        if (!File.Exists(graph) && child.ExitCode != 0) return (child.ExitCode, false);
        var rules = LocalRules(File.Exists(graph) ? File.ReadAllText(graph) : "");
        var rebuilt = File.Exists(rebuiltList) ? File.ReadAllLines(rebuiltList).ToHashSet() : [];
        using var manifest = File.CreateText(Path.Combine(audit, "targets.tsv"));
        bool coversRoots = sources.Where(s => s.StartsWith("generated/", StringComparison.Ordinal))
            .All(s => rules.TryGetValue(Key(s), out var rule) && rule.Source == s);
        bool complete = coversRoots;
        bool failedTarget = false;
        foreach (var target in rules.Keys)
        {
            var file = new FileInfo(Path.Combine(work, target));
            var messages = file.FullName + ".log";
            bool checkedTarget = file.Exists && file.Length > 0 && File.Exists(messages);
            bool ran = rebuilt.Contains(target);
            failedTarget |= ran && !file.Exists && File.Exists(messages);
            var disposition = ran ? (checkedTarget ? "rebuilt" : "failed")
                : (checkedTarget && child.ExitCode == 0 ? "reused" : "not-confirmed");
            manifest.WriteLine($"{disposition}\t{target}");
            if (File.Exists(messages))
                foreach (var line in File.ReadLines(messages))
                    if (ran || line.TrimStart().StartsWith('{')) log.WriteLine(line);
            complete &= checkedTarget;
        }
        // Inherited Make flags such as -n or -i must not turn skipped/failed proofs green.
        if (child.ExitCode == 0 && !complete)
        {
            Console.Error.WriteLine("palcs make: Make exited without successfully checking every module");
            return (1, false);
        }
        // Make has joined its jobs. A failed recipe leaves no .checked target,
        // so Make will retry it and its dependents without discarding other proofs.
        return (child.ExitCode, child.ExitCode == 0 || (child.ExitCode == 2 && coversRoots && failedTarget));
    }

    private sealed record Result(int Status, string Messages);

    private static async Task<Result> Invoke(string exe, string work, string[] args)
    {
        var start = new ProcessStartInfo(exe) {
            WorkingDirectory = work, UseShellExecute = false, RedirectStandardOutput = true, RedirectStandardError = true
        };
        foreach (var arg in Options.Concat(args)) start.ArgumentList.Add(arg);
        using var child = Process.Start(start) ?? throw new IOException($"Could not start {exe}.");
        var stdout = child.StandardOutput.ReadToEndAsync();
        var stderr = child.StandardError.ReadToEndAsync();
        await child.WaitForExitAsync();
        return new(child.ExitCode, await stdout + await stderr);
    }
}
