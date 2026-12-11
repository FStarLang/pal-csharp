// EXPECT: PALCS0001.*ghost local
using PalLang;

public static class GhostLocalRebound
{
    public static void Bad(int n)
    {
        var before = Pal.Proof?.Snapshot(n) ?? default;
        before = default;
    }
}
