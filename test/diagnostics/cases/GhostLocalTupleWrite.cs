// EXPECT: PALCS0001.*ghost local
using PalLang;

public static class GhostLocalTupleWrite
{
    public static void Bad(int n)
    {
        var before = Pal.Proof?.Snapshot(n) ?? default;
        (before, n) = (default(Ghost<int>), 0);
    }
}
