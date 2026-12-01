// EXPECT: PALCS0867
// R9.24. A lent field is `readonly`: the reference holds the owner, so the record cannot
// be allowed to hold a different one.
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
    [Lent] private Box source;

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
        var w = new View(s);
        int x = s.Get();
        Pal.Restore(w, s);
        return x;
    }
}
