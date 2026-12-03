// EXPECT: PALCS0550
// R9.24. An owner lent to a window is the window's until `Pal.Restore` gives it back:
// the lender cannot read it in the meantime, so the window's view of it cannot go stale.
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
        var w = new View(s);
        int x = s.Get();
        Pal.Restore(w, s);
        return x;
    }
}
