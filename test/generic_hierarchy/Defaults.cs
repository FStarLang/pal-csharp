using PalLang;

namespace PalCSharp.Tests;

public abstract class DefaultSlot<T, Tag>
{
    [Model]
    protected abstract T Value { get; }

    [Spec]
    public T Item => Value;

    [Frac("p")]
    [Ensures("Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], @this.Item)")]
    public abstract T[] Snapshot();
}

public sealed class DefaultLeaf<Stamp, Element, Extra> : DefaultSlot<Element, Stamp>
{
    private Element stored;

    [Model]
    private Element OwnValue => stored;

    protected override Element Value => OwnValue;

    [Ensures("Pal.Same(@this.Item, value)")]
    public DefaultLeaf(Element value) { stored = value; }

    public override Element[] Snapshot()
    {
        Element[] result = new Element[1];
        result[0] = stored;
        return result;
    }
}

public sealed class DefaultIntLeaf : DefaultSlot<int, bool>
{
    private int stored;

    [Model]
    private int OwnValue => stored;

    protected override int Value => OwnValue;

    [Ensures("@this.Item == value")]
    public DefaultIntLeaf(int value) { stored = value; }

    public override int[] Snapshot()
    {
        int[] result = new int[1];
        result[0] = stored;
        return result;
    }
}

public static class DefaultClients
{
    [Ensures("Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], cell.Item)")]
    public static T[] Snapshot<T, Tag>([Frac("p")] DefaultSlot<T, Tag> cell) => cell.Snapshot();

    [Ensures("Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], value)")]
    public static T[] Install<T, Tag, Extra>(T value)
    {
        DefaultSlot<T, Tag> cell = new DefaultLeaf<Tag, T, Extra>(value);
        return Snapshot(cell);
    }

    [Ensures("Result.Length == 1 && Pal.Contents(Result)[0] == value")]
    public static int[] InstallClosed(int value)
    {
        DefaultSlot<int, bool> cell = new DefaultIntLeaf(value);
        return Snapshot(cell);
    }
}
