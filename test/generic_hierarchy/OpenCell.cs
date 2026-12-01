using PalLang;
using System;

namespace PalCSharp.Tests;

public class OpenCell<T, Tag>
{
    private T stored;

    [Model]
    private T Value => stored;

    [Spec]
    public T Item => Value;

    [Ensures("Pal.Same(@this.Item, value)")]
    public OpenCell(T value) { stored = value; }

    [Frac("p")]
    [Ensures("Pal.Same(Result, @this.Item)")]
    public virtual T Read() => stored;

    [Frac("p")]
    [Ensures("Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], @this.Item)")]
    public virtual T[] Snapshot()
    {
        T[] result = new T[1];
        result[0] = stored;
        return result;
    }

    [Frac("p")]
    [Throws(typeof(InvalidOperationException), "fail")]
    [Ensures("!fail && Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], @this.Item)")]
    public virtual T[] SnapshotOrThrow(bool fail)
    {
        if (fail) throw new InvalidOperationException();
        T[] result = new T[1];
        result[0] = stored;
        return result;
    }

    [Ensures("Pal.Same(@this.Item, value)")]
    [Ensures("Pal.Same(Result, Old(@this.Item))")]
    public virtual T Replace(T value)
    {
        T previous = stored;
        stored = value;
        return previous;
    }
}

public static class OpenCellClients
{
    [Throws(typeof(InvalidOperationException), "fail")]
    [Ensures("!fail && Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], cell.Item)")]
    public static T[] SnapshotOrThrow<T, Tag>([Frac("p")] OpenCell<T, Tag> cell, bool fail)
        => cell.SnapshotOrThrow(fail);

    [Ensures("Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], cell.Item)")]
    public static T[] Snapshot<T, Tag>([Frac("p")] OpenCell<T, Tag> cell) => cell.Snapshot();

    [Ensures("Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], value)")]
    public static T[] InstallSnapshot<T, Tag>(T value)
    {
        var cell = new OpenCell<T, Tag>(value);
        return Snapshot(cell);
    }

    [Ensures("Pal.Same(cell.Item, value)")]
    [Ensures("Pal.Same(Result, Old(cell.Item))")]
    public static T Update<T, Tag>(OpenCell<T, Tag> cell, T value)
    {
        T previous = cell.Replace(value);
        T current = cell.Read();
        Pal.Assert(Pal.Same(current, value));
        return previous;
    }

    [Ensures("Result == oldValue")]
    public static int Run(int oldValue, int newValue)
    {
        var cell = new OpenCell<int, bool>(oldValue);
        return Update(cell, newValue);
    }
}
