using PalLang;

namespace PalCSharp.Tests;

public sealed class DispatchNode<T>
{
    private T value;
    private DispatchNode<T>? next;

    [Model]
    private SpecList<T> Items => SpecList.Cons(value, next!.Items);

    [Spec]
    public SpecList<T> Elements => Items;

    [Ensures("@this.Elements == SpecList.Cons(value, tail.Elements)")]
    public DispatchNode(T value, DispatchNode<T>? tail)
    {
        this.value = value;
        next = tail;
    }

    [Frac("p")]
    [Requires("!@this.Elements.IsEmpty")]
    [Ensures("Pal.Same(Result, @this.Elements.Head)")]
    public T Read() => value;

    [Requires("!@this.Elements.IsEmpty")]
    [Ensures("@this.Elements == SpecList.Cons(item, Old(@this.Elements.Tail))")]
    [Ensures("Pal.Same(Result, Old(@this.Elements.Head))")]
    public T Exchange(T item)
    {
        T old = value;
        value = item;
        return old;
    }
}

public sealed class RecursiveCell<T, Tag> : Slot<T, Tag>
{
    private DispatchNode<T> root;

    [Model]
    [Refine("!Result.IsEmpty")]
    private SpecList<T> Contents => root.Elements;

    protected override T Value => Contents.Head;

    [Ensures("Pal.Same(@this.Item, value)")]
    public RecursiveCell(T value)
    {
        root = new DispatchNode<T>(value, new DispatchNode<T>(value, null));
    }

    public override T Read() => root.Read();

    public override T Replace(T value) => root.Exchange(value);
}

public static class RecursiveCellClients
{
    [Ensures("Result == oldValue")]
    public static int Run(int oldValue, int newValue)
    {
        var cell = new RecursiveCell<int, bool>(oldValue);
        return CellClients.Update(cell, newValue);
    }
}
