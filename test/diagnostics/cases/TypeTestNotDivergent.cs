// EXPECT: PALCS0597
// D3 (doc/divergence-plan.md). A type test that may fail is R9.22's `try_recover`, which is
// `stt_div`: it needs no witness at the type asked for, so it can recover a function stored
// after the question was posed and tie a loop through the heap. A method that tests a type
// must therefore be `[Divergent]`.
using PalLang;

public abstract class TestedBase
{
    [Model]
    protected abstract int Value { get; }

    [Spec]
    public int Item => Value;

    [Ensures("@this.Item == value")]
    public abstract void Set(int value);
}

public sealed class TestedLeaf : TestedBase
{
    private int stored;

    [Model]
    private int OwnValue => stored;

    protected override int Value => OwnValue;

    public override void Set(int value) { stored = value; }
}

public static class TypeTestNotDivergent
{
    public static void Probe(TestedBase value)
    {
        if (value is TestedLeaf leaf)
        {
            leaf.Set(1);
        }
    }
}
