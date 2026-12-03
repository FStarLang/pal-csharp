// EXPECT: PALCS0867
// R9.24. Only a lent window gives an owner back; any other object holds nothing to return.
using PalLang;

public sealed class Box
{
    private int stored;

    [Model]
    private SpecInt Own => stored;

    [Spec]
    public SpecInt Item => Own;

    [Ensures("@this.Item == value")]
    public Box(int value) { stored = value; }

    [Ensures("Result == @this.Item")]
    public int Get() => stored;
}

public sealed class View
{
    [Lent] private readonly Box source;

    [Model]
    private SpecInt Own => source.Item;

    [Spec]
    public SpecInt Item => Own;

    [Ensures("@this.Item == Old(source.Item)")]
    public View(Box source) { this.source = source; }
}
public static class Clients
{
    public static int Peek(int a)
    {
        var s = new Box(a);
        var t = new Box(a);
        Pal.Restore(t, s);
        return 0;
    }
}
