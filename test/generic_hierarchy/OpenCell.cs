using PalLang;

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
