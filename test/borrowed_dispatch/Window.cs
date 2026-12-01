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
    private Plain<T> source;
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
}
