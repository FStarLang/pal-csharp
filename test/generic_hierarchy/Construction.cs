using PalLang;

namespace PalCSharp.Tests;

public class ConstructionCell<T>
{
    protected T stored;

    [Model]
    private T Value => stored;

    [Spec]
    public T Item => Value;

    [Ensures("Pal.Same(@this.Item, value)")]
    public ConstructionCell(T value)
    {
        stored = value;
        T read = Read();
        Pal.Assert(Pal.Same(read, value));
    }

    [Frac("p")]
    [Ensures("Pal.Same(Result, @this.Item)")]
    public virtual T Read() => stored;
}

[Invariant("tag == 7")]
public sealed class ConstructionLeaf<U> : ConstructionCell<U>
{
    private int tag = 7;

    [Ensures("Pal.Same(@this.Item, value)")]
    public ConstructionLeaf(U value) : base(value) { tag = 7; }

    public override U Read()
    {
        if (tag != 7) throw new System.InvalidOperationException();
        return base.Read();
    }

}

public static class ConstructionClients
{
    [Ensures("Pal.Same(Result, value)")]
    public static T Run<T>(T value)
    {
        ConstructionCell<T> cell = new ConstructionLeaf<T>(value);
        return cell.Read();
    }

}

public class ImplicitBase
{
    private int number = 17;

    [Model]
    private SpecInt Value => number;

    [Spec]
    public SpecInt Item => Value;

    [Ensures("@this.Item == 17")]
    public ImplicitBase() { }

    [Frac("p")]
    [Ensures("Result == @this.Item")]
    public virtual int Read() => number;
}

[Invariant("ready")]
public sealed class ImplicitLeaf : ImplicitBase
{
    private bool ready = true;

    [Ensures("@this.Item == 17")]
    public ImplicitLeaf()
    {
        int read = Read();
        Pal.Assert(read == 17);
    }

    public override int Read()
    {
        if (!ready) throw new System.InvalidOperationException();
        return base.Read();
    }
}
