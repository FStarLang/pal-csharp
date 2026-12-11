// EXPECT: PALCS0717
using PalLang;

public static class GhostValueInLemmaArgument
{
    [Lemma]
    public static void Step(int x) { }
    public static void Eager(Ghost<int> witness = default) => Step(witness.Value);
}
