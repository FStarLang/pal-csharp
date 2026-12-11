using System.Text.Json;

namespace Pal.Tool;

// The marker identifies the cache's toolchain, not the result of the last proof.
internal sealed class ProofWorkspace
{
    private readonly string root;
    private readonly string state;
    internal Toolchain.Identity? Previous { get; }
    internal string Root => root;

    internal ProofWorkspace(string output, bool fresh)
    {
        root = Path.Combine(output, "work");
        var marker = Path.Combine(root, ".palcs-work");
        Directory.CreateDirectory(root);
        if (!File.Exists(marker) && Directory.EnumerateFileSystemEntries(root).Any())
            throw new IOException($"Refusing to use nonempty, unmanaged proof directory: {root}");
        if (!File.Exists(marker)) File.WriteAllText(marker, "palcs\n");
        state = Path.Combine(root, "toolchain.json");
        if (!fresh && File.Exists(state))
        {
            try { Previous = JsonSerializer.Deserialize<Toolchain.Identity>(File.ReadAllText(state)); }
            catch (JsonException e) { throw new InvalidDataException($"Invalid {state}; rebuild with --fresh.", e); }
        }
        File.Delete(state);
    }

    internal void Prepare(string audit, Toolchain.Identity toolchain, string makefile)
    {
        var cold = Previous != toolchain;
        foreach (var dir in new[] { "pulse", "generated" })
        {
            var dest = Directory.CreateDirectory(Path.Combine(root, dir));
            var incoming = Directory.GetFiles(Path.Combine(audit, dir))
                .Where(IsSource).ToDictionary(p => Path.GetFileName(p), StringComparer.Ordinal);
            foreach (var old in dest.GetFiles().Where(f => IsSource(f.Name) && !incoming.ContainsKey(f.Name)))
            {
                old.Delete();
                cold = true;
            }
            foreach (var (name, path) in incoming)
            {
                var target = Path.Combine(dest.FullName, name);
                bool exists = File.Exists(target);
                if (!exists || !File.ReadAllBytes(path).AsSpan().SequenceEqual(File.ReadAllBytes(target)))
                {
                    File.Copy(path, target, overwrite: true);
                    // Copy preserves the input mtime, which need not be newer than a proof.
                    File.SetLastWriteTimeUtc(target, DateTime.UtcNow);
                    // Adding an interface can change resolution of an existing implementation.
                    if (!exists && name.EndsWith(".fsti", StringComparison.Ordinal)) cold = true;
                }
            }
        }
        var mk = Path.Combine(root, "Makefile");
        if (!File.Exists(mk) || File.ReadAllText(mk) != makefile)
        {
            File.WriteAllText(mk, makefile);
            cold = true;
        }
        var cache = Directory.CreateDirectory(Path.Combine(root, "cache"));
        if (cold)
        {
            foreach (var file in cache.GetFiles()) file.Delete();
            File.Delete(Path.Combine(root, ".depend"));
        }
    }

    private static bool IsSource(string file) => Path.GetExtension(file) is ".fst" or ".fsti";

    internal void Snapshot(string audit, Toolchain.Identity toolchain)
    {
        File.WriteAllText(Path.Combine(audit, "toolchain.json"), JsonSerializer.Serialize(toolchain));
        File.Copy(Path.Combine(root, "Makefile"), Path.Combine(audit, "Makefile"));
        var dest = Directory.CreateDirectory(Path.Combine(audit, "cache"));
        foreach (var file in Directory.EnumerateFiles(Path.Combine(root, "cache")))
            File.Copy(file, Path.Combine(dest.FullName, Path.GetFileName(file)));
        // Make compares mtimes, so preserve the inputs' build timestamps as well.
        foreach (var dir in new[] { "generated", "pulse" })
        {
            foreach (var file in Directory.EnumerateFiles(Path.Combine(root, dir)).Where(IsSource))
                File.SetLastWriteTimeUtc(Path.Combine(audit, dir, Path.GetFileName(file)), File.GetLastWriteTimeUtc(file));
            Directory.SetLastWriteTimeUtc(Path.Combine(audit, dir), Directory.GetLastWriteTimeUtc(Path.Combine(root, dir)));
        }
        var graph = Path.Combine(root, ".depend");
        if (File.Exists(graph))
        {
            File.Copy(graph, Path.Combine(audit, ".depend.original"));
            // F* writes absolute prerequisites for discovered support sources.
            // Replaying the snapshot must never read a later mutable workspace.
            var relative = File.ReadAllText(graph).Replace(root.Replace(" ", "\\ ") + "/pulse/", "pulse/");
            var relocated = Path.Combine(audit, ".depend");
            File.WriteAllText(relocated, relative);
            File.SetLastWriteTimeUtc(relocated, File.GetLastWriteTimeUtc(graph));
        }
    }

    internal void Commit(Toolchain.Identity toolchain)
    {
        File.WriteAllText(state + ".tmp", JsonSerializer.Serialize(toolchain));
        File.Move(state + ".tmp", state, overwrite: true);
    }
}
