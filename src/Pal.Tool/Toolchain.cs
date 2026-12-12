using System.ComponentModel;
using System.Diagnostics;
using System.Formats.Tar;
using System.IO.Compression;
using System.Runtime.InteropServices;
using System.Security.Cryptography;

namespace Pal.Tool;

internal static class Toolchain
{
    private const string Solver = "5.3.0";
    private static readonly HttpClient Client = new();

    internal sealed record Identity(string Nightly, string Exe, string ExeHash, string Z3, string Z3Hash, string EnvironmentHash);

    internal static string Hash(string path)
    {
        using var file = File.OpenRead(path);
        return Convert.ToHexString(SHA256.HashData(file));
    }

    public static string Resolve() => Resolve(null).Exe;

    internal static Identity Resolve(Identity? previous)
    {
        var source = "the pinned F* toolchain";
        try
        {
            var nightly = "nightly-" + ReadPin("fstar-version");
            if (Environment.GetEnvironmentVariable("PALCS_FSTAR") is { } path)
            {
                source = $"PALCS_FSTAR='{path}'";
                return Check(Path.GetFullPath(path), nightly, previous);
            }

            if (!OperatingSystem.IsLinux() || RuntimeInformation.OSArchitecture != Architecture.X64 ||
                !File.Exists("/etc/os-release") || !File.ReadLines("/etc/os-release").Any(
                    l => l == "ID=ubuntu" || l == "ID=\"ubuntu\""))
                throw new InvalidOperationException("Automatic F* installation supports Ubuntu x64 only; " +
                    $"set PALCS_FSTAR to an installed {nightly} fstar.exe.");

            var digest = ReadPin("fstar-linux-x64.sha256");
            var cacheHome = Environment.GetEnvironmentVariable("XDG_CACHE_HOME");
            if (cacheHome == null || !Path.IsPathFullyQualified(cacheHome))
            {
                var home = Environment.GetFolderPath(Environment.SpecialFolder.UserProfile);
                if (!Path.IsPathFullyQualified(home))
                    throw new InvalidOperationException("Cannot locate user cache; set XDG_CACHE_HOME or PALCS_FSTAR.");
                cacheHome = Path.Combine(home, ".cache");
            }
            var cache = Path.Combine(cacheHome, "palcs", "toolchains");
            var target = Path.Combine(cache, $"{nightly}-linux-x64-{digest}");
            source = $"{nightly} at '{target}'";
            Directory.CreateDirectory(cache);
            using var installLock = Lock(target + ".lock");
            string executable = Path.Combine(target, "bin", "fstar.exe");
            if (File.Exists(executable))
            {
                try { return Check(executable, nightly, previous); }
                catch (Exception e) when (IsExpected(e) || e is InvalidOperationException)
                {
                    Console.Error.WriteLine($"palcs: repairing invalid cached F*: {e.Message}");
                }
            }

            var url = $"https://github.com/FStarLang/FStar-nightly/releases/download/{nightly}/fstar-Linux-x86_64.tar.gz";
            // A killed installer may leave a partial archive or tree, but never a published install.
            var staging = target + ".installing";
            if (Directory.Exists(staging)) Directory.Delete(staging, recursive: true);
            var work = Directory.CreateDirectory(staging);
            try
            {
                Console.Error.WriteLine($"palcs: installing F* {nightly} from {url}");
                using (var file = new FileStream(Path.Combine(work.FullName, "archive.gz"), FileMode.CreateNew, FileAccess.ReadWrite))
                {
                    using var timeout = new CancellationTokenSource(TimeSpan.FromMinutes(10));
                    using var response = Client.GetAsync(url, HttpCompletionOption.ResponseHeadersRead, timeout.Token)
                        .GetAwaiter().GetResult();
                    response.EnsureSuccessStatusCode();
                    response.Content.CopyToAsync(file, timeout.Token).GetAwaiter().GetResult();
                    file.Position = 0;
                    var actual = Convert.ToHexStringLower(SHA256.HashData(file));
                    if (actual != digest)
                        throw new InvalidOperationException($"SHA256 mismatch for {url}: expected {digest}, got {actual}.");
                    file.Position = 0;
                    using var gzip = new GZipStream(file, CompressionMode.Decompress);
                    TarFile.ExtractToDirectory(gzip, work.FullName, overwriteFiles: false);
                }

                var staged = Path.Combine(work.FullName, "fstar");
                Check(Path.Combine(staged, "bin", "fstar.exe"), nightly, null);
                if (Directory.Exists(target)) Directory.Delete(target, recursive: true);
                Directory.Move(staged, target);
                return Check(executable, nightly, null);
            }
            finally { work.Delete(recursive: true); }
        }
        catch (Exception e) when (IsExpected(e) || e is InvalidOperationException)
        {
            throw new IOException($"Cannot resolve {source}: {e.Message}", e);
        }
    }

    private static bool IsExpected(Exception e) => e is IOException or InvalidDataException or UnauthorizedAccessException
        or HttpRequestException or Win32Exception or OperationCanceledException or ArgumentException or NotSupportedException;

    private static string ReadPin(string name)
    {
        using var stream = typeof(Toolchain).Assembly.GetManifestResourceStream("palcs." + name)
            ?? throw new InvalidOperationException($"Missing embedded toolchain pin '{name}'.");
        using var reader = new StreamReader(stream);
        return reader.ReadToEnd().Trim();
    }

    private static FileStream Lock(string path)
    {
        var elapsed = Stopwatch.StartNew();
        while (true)
        {
            try { return new FileStream(path, FileMode.OpenOrCreate, FileAccess.ReadWrite, FileShare.None); }
            catch (IOException e) when (e.HResult == 11) // EAGAIN from the Linux file lock
            {
                if (elapsed.Elapsed >= TimeSpan.FromMinutes(15))
                    throw new InvalidOperationException($"Timed out waiting for the F* installer lock '{path}'.", e);
                Thread.Sleep(250);
            }
        }
    }

    private static Identity Check(string executable, string nightly, Identity? previous)
    {
        if (!File.Exists(executable)) throw new InvalidOperationException($"F* executable not found: '{executable}'.");
        var hash = Hash(executable);
        var environment = Environment.GetEnvironmentVariables().Cast<System.Collections.DictionaryEntry>()
            .Where(e => e.Key is string key && (key.StartsWith("FSTAR", StringComparison.Ordinal) ||
                key.StartsWith("Z3", StringComparison.Ordinal) || key is "PATH" or "LD_LIBRARY_PATH"))
            .OrderBy(e => (string)e.Key, StringComparer.Ordinal).Select(e => $"{e.Key}={e.Value}");
        var envHash = Convert.ToHexString(SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(string.Join('\0', environment))));
        if (previous is not null && previous.Nightly == nightly && previous.Exe == executable &&
            previous.ExeHash == hash && previous.EnvironmentHash == envHash &&
            File.Exists(previous.Z3) && Hash(previous.Z3) == previous.Z3Hash)
            return previous;
        var version = Probe(executable, "--version").Split('\n')[0].TrimEnd();
        if (version != $"F* {nightly}")
            throw new InvalidOperationException($"Expected F* {nightly}, got '{version}' from '{executable}'.");
        var solver = Probe(executable, "--locate_z3", Solver);
        if (!Path.IsPathFullyQualified(solver) || !File.Exists(solver))
            throw new InvalidOperationException($"F* could not locate Z3 {Solver} (reported '{solver}').");
        var solverVersion = Probe(solver, "--version");
        if (solverVersion != $"Z3 version {Solver}" && !solverVersion.StartsWith($"Z3 version {Solver} - ", StringComparison.Ordinal))
            throw new InvalidOperationException($"Expected Z3 {Solver}, got '{solverVersion}' from '{solver}'.");
        return new(nightly, executable, hash, solver, Hash(solver), envHash);
    }

    private static string Probe(string exe, params string[] args)
    {
        var startInfo = new ProcessStartInfo(exe) { UseShellExecute = false, RedirectStandardOutput = true, RedirectStandardError = true };
        foreach (var arg in args) startInfo.ArgumentList.Add(arg);
        using var process = Process.Start(startInfo) ?? throw new InvalidOperationException($"Could not start '{exe}'.");
        var stdout = process.StandardOutput.ReadToEndAsync();
        var stderr = process.StandardError.ReadToEndAsync();
        try
        {
            Task.WhenAll(stdout, stderr, process.WaitForExitAsync()).WaitAsync(TimeSpan.FromSeconds(30)).GetAwaiter().GetResult();
        }
        catch (TimeoutException)
        {
            if (!process.HasExited) process.Kill(entireProcessTree: true);
            throw new InvalidOperationException($"'{exe} {string.Join(" ", args)}' timed out.");
        }
        if (process.ExitCode != 0)
            throw new InvalidOperationException($"'{exe} {string.Join(" ", args)}' exited {process.ExitCode}: {stderr.Result.Trim()}");
        return stdout.Result.Trim();
    }
}
