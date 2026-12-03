using PalLang;

namespace PalCSharp.Tests;

public class Set<T>
{
    protected T stored;

    [Model]
    protected virtual T OwnValue => stored;

    [Spec]
    public T Item => OwnValue;

    [Ensures("Pal.Same(@this.Item, value)")]
    public Set(T value) { stored = value; }

    [Ensures("Pal.Same(Result, @this.Item)")]
    [Ensures("Pal.Same(@this.Item, Old(@this.Item))")]
    public virtual T Get() => stored;

    [Ensures("Pal.Same(@this.Item, value)")]
    public virtual void Put(T value) { stored = value; }

    [Divergent]
    [return: Lends("this")]
    [Restores("Pal.Same(@this.Item, Result.Item)")]
    [Ensures("Pal.Same(Result.Item, Old(@this.Item))")]
    public virtual Set<T> View() => new Sub<T>(this);
}

// R9.27a. A window onto a concrete class. It inherits the class's fields but declares its
// own abstraction function, over the set it was lent (held at Set's own leaf).
public sealed class Sub<T> : Set<T>
{
    [Lent] private readonly Set<T> source;

    [Model]
    private T Viewed => source.Item;

    protected override T OwnValue => Viewed;

    [Ensures("Pal.Same(@this.Item, Old(source.Item))")]
    public Sub(Set<T> source) : base(source.Get()) { this.source = source; }

    public override T Get() => source.Get();

    public override void Put(T value) { source.Put(value); }

    public override Set<T> View() => new Sub<T>(source);
}

public static class SetClients
{
    // R9.27a. A concrete set, viewed by dispatch and at its own type, and a view of a view.
    [Divergent]
    [Ensures("Result == newValue")]
    public static int Dispatched(int oldValue, int newValue)
    {
        Set<int> s = new Set<int>(oldValue);
        var w = s.View();
        w.Put(newValue);
        Pal.Restore(w, s);
        return s.Get();
    }

    [Divergent]
    [Ensures("Result == newValue")]
    public static int Nested(int oldValue, int newValue)
    {
        var s = new Set<int>(oldValue);
        var w = s.View();
        var v = w.View();
        v.Put(newValue);
        Pal.Restore(v, w);
        Pal.Restore(w, s);
        return s.Get();
    }
}
