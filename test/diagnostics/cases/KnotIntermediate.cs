// EXPECT: PALCS0868
// D4. A class between a root and its leaves does not fill a knot slot (one returning the
// root) yet: the leaf's slot would have to be threaded through the intermediate record.
using PalLang;

public abstract class Cell
{
    [Model]
    protected abstract SpecInt Value { get; }

    [Spec]
    public SpecInt Item => Value;

    [Divergent]
    [return: Lends("this")]
    [Restores("@this.Item == Result.Item")]
    [Ensures("Result.Item == Old(@this.Item)")]
    public abstract Cell View();
}

public abstract class Middle : Cell
{
    [Model]
    protected abstract SpecInt Inner { get; }

    protected override SpecInt Value => Inner;
}

public sealed class Box : Middle
{
    private int stored;

    [Model]
    private SpecInt OwnValue => stored;

    protected override SpecInt Inner => OwnValue;

    [Ensures("@this.Item == value")]
    public Box(int value) { stored = value; }

    public override Cell View() => new Box(stored);
}

public static class Clients
{
    public static int Id(int a) => a;
}
