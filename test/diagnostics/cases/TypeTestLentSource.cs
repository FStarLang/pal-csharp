// EXPECT: PALCS0866
using PalLang;

public abstract class LentBase
{
    [Model]
    protected abstract int Value { get; }

    [Spec]
    public int Item => Value;

    [Ensures("@this.Item == value")]
    public abstract void Set(int value);
}

public sealed class LentLeaf : LentBase
{
    private int stored;

    [Model]
    private int OwnValue => stored;

    protected override int Value => OwnValue;

    public override void Set(int value) { stored = value; }
}

public static class LentProbe
{
    public static void Probe(LentBase value)
    {
        if (value is LentLeaf leaf)
        {
            value.Set(1);
        }
    }
}
