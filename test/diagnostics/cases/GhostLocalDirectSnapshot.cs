// EXPECT: PALCS0001.*ghost local
using PalLang;

public static class GhostLocalDirectSnapshot
{
    public static void Bad(int[] a)
    {
        var before = Pal.Proof!.Snapshot(Pal.Contents(a));
    }
}
