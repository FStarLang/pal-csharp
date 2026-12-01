// EXPECT: PALCS0550
// R9.24. `Pal.Restore` ends the window: what it held went back to the lender.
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
    public static int Keep(View v) => 0;

    public static int Peek(int a)
    {
        var s = new Box(a);
        var w = new View(s);
        Pal.Restore(w, s);
        int k = Keep(w);
        return s.Get() + k;
    }
}
