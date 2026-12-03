// EXPECT: PALCS0867
// R9.25. A dispatched method does not lend its receiver: the trade back is proved
// where the window's class is known, which a vtable slot is not.
using PalLang;

public abstract class Store
{
    [Model]
    protected abstract SpecInt Value { get; }

    [Spec]
    public SpecInt Item => Value;

    [Ensures("Result == @this.Item")]
    [Ensures("@this.Item == Old(@this.Item)")]
    public abstract int Get();
}

public class Plain : Store
{
    private int stored;

    [Model]
    private SpecInt OwnValue => stored;

    protected override SpecInt Value => OwnValue;

    [Ensures("@this.Item == value")]
    public Plain(int value) { stored = value; }

    public override int Get() => stored;

    [return: Lends("this")]
    public virtual Store Window() => new Cached(this);
}

public sealed class Cached : Store
{
    [Lent] private readonly Plain source;

    [Model]
    private SpecInt OwnValue => source.Item;

    protected override SpecInt Value => OwnValue;

    [Ensures("@this.Item == Old(source.Item)")]
    public Cached(Plain source) { this.source = source; }

    public override int Get() => source.Get();
}

public static class Clients
{
    public static int Id(int a) => a;
}
