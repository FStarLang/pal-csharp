// EXPECT: PALCS0001.*ghost local
using PalLang;

public static class GhostLocalReceiver
{
    private const ProofContext? Proof = null;

    public static void Bad(int n)
    {
        var before = Proof?.Snapshot(n) ?? default;
    }
}
