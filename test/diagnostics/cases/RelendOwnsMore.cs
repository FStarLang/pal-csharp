// EXPECT: PALCS0867
// R9.27. A view re-lending its own `[Lent]` field keeps its receiver open for the trade,
// which is only sound when the view owns nothing besides what it was lent.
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

public sealed class Box : Cell
{
    private int stored;

    [Model]
    private SpecInt OwnValue => stored;

    protected override SpecInt Value => OwnValue;

    [Ensures("@this.Item == value")]
    public Box(int value) { stored = value; }

    public override Cell View() => new Lens(this);
}

public sealed class Lens : Cell
{
    [Lent] private readonly Box source;
    private readonly int[] scratch;

    [Model]
    private SpecInt OwnValue => source.Item;

    protected override SpecInt Value => OwnValue;

    [Ensures("@this.Item == Old(source.Item)")]
    public Lens(Box source) { this.source = source; scratch = new int[1]; }

    public override Cell View() => new Lens(source);
}

public static class Clients
{
    public static int Id(int a) => a;
}
