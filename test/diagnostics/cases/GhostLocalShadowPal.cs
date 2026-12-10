// EXPECT: PALCS0001.*ghost local
// Only shadow the library when palcs compiles this case in isolation.
#if PAL
using PalLang;

namespace PalLang
{
    public static class Pal
    {
        public static readonly ProofContext? Proof =
            System.Environment.TickCount == 0 ? null : throw new System.InvalidOperationException();
    }
}

public static class GhostLocalShadowPal
{
    public static void Bad(int n)
    {
        var before = Pal.Proof?.Snapshot(n) ?? default;
    }
}
#endif
