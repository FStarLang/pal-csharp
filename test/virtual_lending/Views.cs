using PalLang;

namespace PalCSharp.Tests;

public abstract class Cell<T>
{
    [Model]
    protected abstract T Value { get; }

    [Spec]
    public T Item => Value;

    [Ensures("Pal.Same(Result, @this.Item)")]
    [Ensures("Pal.Same(@this.Item, Old(@this.Item))")]
    public abstract T Get();

    [Ensures("Pal.Same(@this.Item, value)")]
    public abstract void Set(T value);

    [Divergent]
    [return: Lends("this")]
    [Restores("Pal.Same(@this.Item, Result.Item)")]
    [Ensures("Pal.Same(Result.Item, Old(@this.Item))")]
    public abstract Cell<T> View();
}

public sealed class Box<T> : Cell<T>
{
    private T stored;

    [Model]
    private T OwnValue => stored;

    protected override T Value => OwnValue;

    [Ensures("Pal.Same(@this.Item, value)")]
    public Box(T value) { stored = value; }

    public override T Get() => stored;

    public override void Set(T value) { stored = value; }

    public override Cell<T> View() => new Lens<T>(this);
}

public sealed class Lens<T> : Cell<T>
{
    [Lent] private readonly Box<T> source;

    [Model]
    private T OwnValue => source.Item;

    protected override T Value => OwnValue;

    [Ensures("Pal.Same(@this.Item, Old(source.Item))")]
    public Lens(Box<T> source) { this.source = source; }

    public override T Get() => source.Get();

    public override void Set(T value) { source.Set(value); }

    public override Cell<T> View() => new Lens<T>(source);
}

public static class ViewClients
{
    // R9.25/D4. A view got by dispatch: calls on it dispatch too, and the cell it was
    // lent from comes back at the value the view was left at.
    [Divergent]
    [Ensures("Result == newValue")]
    public static int Dispatched(int oldValue, int newValue)
    {
        Cell<int> c = new Box<int>(oldValue);
        var w = c.View();
        w.Set(newValue);
        Pal.Restore(w, c);
        return c.Get();
    }

    // R9.27. A view at the leaf's own static type calls the override directly.
    [Divergent]
    [Ensures("Result == newValue")]
    public static int Direct(int oldValue, int newValue)
    {
        var b = new Box<int>(oldValue);
        var w = b.View();
        w.Set(newValue);
        Pal.Restore(w, b);
        return b.Get();
    }

    // R9.27. A view of a view is lent from the first, which is lent from the cell.
    [Divergent]
    [Ensures("Result == newValue")]
    public static int Nested(int oldValue, int newValue)
    {
        Cell<int> c = new Box<int>(oldValue);
        var w = c.View();
        var v = w.View();
        v.Set(newValue);
        Pal.Restore(v, w);
        Pal.Restore(w, c);
        return c.Get();
    }
}
