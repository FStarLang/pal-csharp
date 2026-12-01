// EXPECT: PALCS0550
// R9.25. The receiver a lending method lent is the window's until `Pal.Restore`
// gives it back, exactly as for a lending constructor (R9.24).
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

public sealed class Plain : Store
{
    private int stored;

    [Model]
    private SpecInt OwnValue => stored;

    protected override SpecInt Value => OwnValue;

    [Ensures("@this.Item == value")]
    public Plain(int value) { stored = value; }

    public override int Get() => stored;

    [return: Lends("this")]
    [Restores("@this.Item == Result.Item")]
    public Store Window() => new Cached(this);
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
    public static int Peek(int a)
    {
        var s = new Plain(a);
        var w = s.Window();
        int x = s.Get();
        Pal.Restore(w, s);
        return x;
    }
}
