// EXPECT: PALCS0001.*ghost local
using PalLang;

public static class GhostLocalEager
{
    public static void Bad(int[] a)
    {
        Ghost<Seq<int>> before = Pal.Contents(a);
    }
}
