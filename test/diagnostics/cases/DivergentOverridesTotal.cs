// EXPECT: PALCS0598
// D2 (doc/divergence-plan.md). Divergence is part of a slot's contract. A caller that
// dispatches through a total slot is promised termination, so an override of it may not
// be `[Divergent]`.
using PalLang;

public abstract class TotalSlot
{
    [Model]
    protected abstract SpecInt Count { get; }

    [Frac("p")]
    public abstract int Run();
}

public sealed class DivergentOverride : TotalSlot
{
    private int n;

    [Model]
    private SpecInt N => n;

    protected override SpecInt Count => N;

    public DivergentOverride()
    {
        n = 0;
    }

    [Divergent]
    public override int Run()
    {
        while (true)
        {
        }
    }
}
