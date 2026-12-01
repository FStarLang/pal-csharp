using PalLang;
using System;

namespace PalCSharp.Tests;

public class InheritedCell<T, Tag>
{
    protected T stored;

    [Model]
    private T Value => stored;

    [Spec]
    public T Item => Value;

    [Ensures("Pal.Same(@this.Item, value)")]
    public InheritedCell(T value) { stored = value; }

    [Frac("p")]
    [Ensures("Pal.Same(Result, @this.Item)")]
    public virtual T Read() => stored;

    [Frac("p")]
    [Ensures("Pal.Same(Result, @this.Item)")]
    public T ReadThrough() => Read();

    [Ensures("Pal.Same(@this.Item, value) && Pal.Same(Result, value)")]
    public virtual T Replace(T value)
    {
        stored = value;
        return ReadThrough();
    }

    [Frac("p")]
    [Ensures("Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], @this.Item)")]
    public virtual T[] Snapshot()
    {
        T[] result = new T[1];
        result[0] = Read();
        return result;
    }
}

[Invariant("ready")]
public sealed class InheritedChild<Stamp, Element> : InheritedCell<Element, Stamp>
{
    private bool ready;

    [Ensures("Pal.Same(@this.Item, value)")]
    public InheritedChild(Element value, Element baseValue) : base(baseValue)
    {
        stored = value;
        ready = true;
    }

    public override Element Read()
    {
        if (!ready) throw new InvalidOperationException();
        return base.Read();
    }

    public override Element Replace(Element value)
    {
        if (!ready) throw new InvalidOperationException();
        return base.Replace(value);
    }
}

[Invariant("ready")]
public sealed class InheritedInt : InheritedCell<int, bool>
{
    private bool ready;

    [Ensures("@this.Item == value")]
    public InheritedInt(int value) : base(value) { ready = true; }

    public override int Read()
    {
        if (!ready) throw new InvalidOperationException();
        return base.Read();
    }
}

public static class InheritedClients
{
    [Ensures("Pal.Same(Result, cell.Item)")]
    public static T Read<T, Tag>([Frac("p")] InheritedCell<T, Tag> cell) => cell.ReadThrough();

    [Ensures("Pal.Same(Result, value)")]
    public static T Install<T, Tag>(T value)
    {
        InheritedCell<T, Tag> cell = new InheritedChild<Tag, T>(value, value);
        return Read(cell);
    }

    [Ensures("Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], value)")]
    public static T[] Snapshot<T, Tag>(T value)
    {
        InheritedCell<T, Tag> cell = new InheritedChild<Tag, T>(value, value);
        return cell.Snapshot();
    }

    [Ensures("Pal.Same(cell.Item, value) && Pal.Same(Result, value)")]
    public static T Replace<T, Tag>(InheritedCell<T, Tag> cell, T value) => cell.Replace(value);

    [Ensures("Result == value")]
    public static int Closed(int value)
    {
        InheritedCell<int, bool> cell = new InheritedInt(value);
        return Replace(cell, value);
    }
}
