// EXPECT: PALCS0001.*ghost local
using PalLang;

public static class GhostLocalFor
{
    public static void Bad(int[] a)
    {
        for (Ghost<Seq<int>> before = Pal.Contents(a); a.Length > 0;)
        {
            Pal.Decreases(a.Length);
            break;
        }
    }
}
