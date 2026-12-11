// EXPECT: PALCS0001.*ghost local
using PalLang;

public static class GhostLocalMethod
{
    private static Ghost<T> Snapshot<T, U>(this ProofContext context, T value) => default;

    public static void Bad(int n)
    {
        var before = Pal.Proof?.Snapshot<int, int>(n) ?? default;
    }
}
