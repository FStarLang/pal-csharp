// EXPECT: PALCS0868
// D4. A virtual slot returning its own root class names the record it belongs to, which
// is admitted only as a divergent computation, so it must be `[Divergent]`.
using PalLang;

public abstract class Cell
{
    [Model]
    protected abstract SpecInt Value { get; }

    [Spec]
    public SpecInt Item => Value;

    [return: Lends("this")]
    [Restores("@this.Item == Result.Item")]
    [Ensures("Result.Item == Old(@this.Item)")]
    public abstract Cell View();
}

public static class Clients
{
    public static int Id(int a) => a;
}
