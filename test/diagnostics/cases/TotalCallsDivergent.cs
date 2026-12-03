// EXPECT: PALCS0596
// D1 (doc/divergence-plan.md). A `[Divergent]` method is a Pulse `divergent fn`, whose
// contract is partial correctness. A total method that called it would claim a termination
// its callee does not promise, so the call is refused: the caller must be `[Divergent]` too.
using PalLang;

public static class TotalCallsDivergent
{
    [Divergent]
    public static void Spin()
    {
        while (true)
        {
        }
    }

    public static void Total() => Spin();
}
