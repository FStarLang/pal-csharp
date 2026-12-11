// EXPECT: PALCS0001.*ghost local
using PalLang;

public static class GhostLocalFallback
{
    public static void Bad(int n, Ghost<int> fallback = default)
    {
        var before = Pal.Proof?.Snapshot(n) ?? fallback;
    }
}
