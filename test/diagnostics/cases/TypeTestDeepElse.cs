// EXPECT: PALCS0866
using PalLang;

public abstract class EdgeBase
{
    [Model]
    protected abstract int Value { get; }

    [Spec]
    public int Item => Value;

    [Ensures("@this.Item == value")]
    public abstract void Set(int value);
}

public sealed class EdgeLeaf : EdgeBase
{
    private int stored;

    [Model]
    private int OwnValue => stored;

    protected override int Value => OwnValue;

    public override void Set(int value) { stored = value; }
}

public abstract class EdgeMiddle : EdgeBase
{
    [Model]
    protected abstract int MiddleValue { get; }

    protected override int Value => MiddleValue;
}

public sealed class EdgeDeep : EdgeMiddle
{
    private int stored;

    [Model]
    private int OwnValue => stored;

    protected override int MiddleValue => OwnValue;

    public override void Set(int value) { stored = value; }
}

public static class EdgeProbe
{
    public static void Probe(EdgeBase value)
    {
        if (value is EdgeDeep deep)
        {
            deep.Set(1);
        }
        else
        {
            value.Set(2);
        }
    }
}
