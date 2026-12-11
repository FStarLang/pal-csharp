// EXPECT: PALCS0716
using PalLang;

public static class GhostCallArgument
{
    public static int Keep(int x, Ghost<int> witness = default) => x;
    public static int Eager(int x) => Keep(x, witness: x++);
}
