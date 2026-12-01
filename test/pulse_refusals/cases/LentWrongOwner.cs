// EXPECT-PULSE: var_w.lent_source == var_t
// R9.24. A window gives back the owner it was lent and no other: `Pal.Restore(w, t)` with
// `t` lent to a different window cannot be proved, because the owner a window's reference
// names is fixed by its constructor.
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
    public static int Swap(int a, int b)
    {
        var s = new Box(a);
        var t = new Box(b);
        var w = new View(s);
        var u = new View(t);
        // MARKER
        Pal.Restore(w, t);
        Pal.Restore(u, s);
        return s.Get();
    }
}
