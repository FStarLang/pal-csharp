using PalLang;

namespace PalCSharp.Tests;

public abstract class Store<T>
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
}

public sealed class Plain<T> : Store<T>
{
    private T stored;

    [Model]
    private T OwnValue => stored;

    protected override T Value => OwnValue;

    [Ensures("Pal.Same(@this.Item, value)")]
    public Plain(T value) { stored = value; }

    public override T Get() => stored;

    public override void Set(T value) { stored = value; }
}

[Invariant("Pal.Implies(fresh, Pal.Same(cache, source.Item))")]
public sealed class Cached<T> : Store<T>
{
    [Lent] private readonly Plain<T> source;
    private T cache;
    private bool fresh;

    [Model]
    private T OwnValue => source.Item;

    protected override T Value => OwnValue;

    [Ensures("Pal.Same(@this.Item, Old(source.Item))")]
    public Cached(Plain<T> source, T seed) { this.source = source; cache = seed; fresh = false; }

    public override T Get()
    {
        if (fresh) return cache;
        cache = source.Get();
        fresh = true;
        return cache;
    }

    public override void Set(T value) { source.Set(value); fresh = false; }
}

public static class StoreClients
{
    [Ensures("Pal.Same(store.Item, value)")]
    [Ensures("Pal.Same(Result, value)")]
    public static T Update<T>(Store<T> store, T value)
    {
        T before = store.Get();
        store.Set(value);
        return store.Get();
    }

    [Ensures("Result == newValue")]
    public static int Ordinary(int oldValue, int newValue)
    {
        var s = new Plain<int>(oldValue);
        return Update(s, newValue);
    }

    [Ensures("Result == newValue")]
    public static int Window(int oldValue, int newValue)
    {
        var s = new Plain<int>(oldValue);
        var w = new Cached<int>(s, 0);
        return Update(w, newValue);
    }

    // R9.23. The leaf converted for the call is cast back afterwards.
    [Ensures("Result == newValue")]
    public static int WindowAgain(int oldValue, int newValue)
    {
        var s = new Plain<int>(oldValue);
        var w = new Cached<int>(s, 0);
        Update(w, newValue);
        return w.Get();
    }

    // R9.23. An indexed parameter is handed on with its index.
    [Ensures("Pal.Same(store.Item, value)")]
    [Ensures("Pal.Same(Result, value)")]
    public static T Twice<T>(Store<T> store, T value)
    {
        Update(store, value);
        return Update(store, value);
    }

    // R9.24. The owner lent to a window comes back after calls on the window, at the
    // value the window last gave it.
    [Ensures("Result == newValue")]
    public static int Lend(int oldValue, int newValue)
    {
        var s = new Plain<int>(oldValue);
        var w = new Cached<int>(s, 0);
        Update(w, newValue);
        Pal.Restore(w, s);
        return s.Get();
    }

    // R9.24. A lent owner given back is the lender's again, to use and lend again.
    [Ensures("Result == second")]
    public static int LendTwice(int first, int second)
    {
        var s = new Plain<int>(first);
        var w = new Cached<int>(s, 0);
        Update(w, first);
        Pal.Restore(w, s);
        s.Set(second);
        var v = new Cached<int>(s, 0);
        int got = v.Get();
        Pal.Restore(v, s);
        return got;
    }

    [Ensures("Result != null")]
    public static Store<int> Make(int value) => new Plain<int>(value);

    // R9.23. A base reference held without its record is given one at the call.
    [Ensures("Result == newValue")]
    public static int Fresh(int oldValue, int newValue)
    {
        var store = Make(oldValue);
        Update(store, newValue);
        return store.Get();
    }
}
