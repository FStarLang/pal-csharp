// EXPECT: PALCS0717
using PalLang;

public static class GhostValueInCode
{
    public static int Read(Ghost<int> witness = default) => witness.Value;
}
