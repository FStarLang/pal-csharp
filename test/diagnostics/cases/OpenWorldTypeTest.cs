// EXPECT: PALCS0627
using PalLang;

public abstract class OpenWorldBase<T>
{
    [Model]
    protected abstract T Value { get; }
}

public sealed class OpenWorldLeaf<T> : OpenWorldBase<T>
{
    private T stored;

    [Model]
    private T OwnValue => stored;

    protected override T Value => OwnValue;

    [Ensures("true")]
    public OpenWorldLeaf(T value) { stored = value; }
}

public static class OpenWorldProbe
{
    [Ensures("true")]
    public static bool Test<T>([Frac("p")] OpenWorldBase<T> value) => value is OpenWorldLeaf<T>;
}
