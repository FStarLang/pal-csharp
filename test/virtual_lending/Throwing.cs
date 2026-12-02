using System;
using PalLang;

namespace PalCSharp.Tests;

// S1. A knot that may throw, rooted at a concrete class, like `SortedSet.GetViewBetween`.
public class Range<T>
{
    protected T stored;

    [Model]
    protected virtual T OwnValue => stored;

    [Spec]
    public T Item => OwnValue;

    [Ensures("Pal.Same(@this.Item, value)")]
    public Range(T value) { stored = value; }

    [Ensures("Pal.Same(Result, @this.Item)")]
    [Ensures("Pal.Same(@this.Item, Old(@this.Item))")]
    public virtual T Get() => stored;

    [Ensures("Pal.Same(@this.Item, value)")]
    public virtual void Put(T value) { stored = value; }

    [Divergent]
    [Throws(typeof(ArgumentException), "lo > hi")]
    [return: Lends("this")]
    [Restores("Pal.Same(@this.Item, Result.Item)")]
    [Ensures("Pal.Same(Result.Item, Old(@this.Item))")]
    public virtual Range<T> Between(int lo, int hi)
    {
        if (lo > hi) throw new ArgumentException("lo > hi");
        return new SubRange<T>(this);
    }
}

public sealed class SubRange<T> : Range<T>
{
    [Lent] private readonly Range<T> source;

    [Model]
    private T Viewed => source.Item;

    protected override T OwnValue => Viewed;

    [Ensures("Pal.Same(@this.Item, Old(source.Item))")]
    public SubRange(Range<T> source) : base(source.Get()) { this.source = source; }

    public override T Get() => source.Get();

    public override void Put(T value) { source.Put(value); }

    public override Range<T> Between(int lo, int hi)
    {
        if (lo > hi) throw new ArgumentException("lo > hi");
        return new SubRange<T>(source);
    }
}

public static class RangeClients
{
    [Divergent]
    [Ensures("Result == newValue")]
    public static int Dispatched(int oldValue, int newValue)
    {
        Range<int> s = new Range<int>(oldValue);
        var w = s.Between(1, 2);
        w.Put(newValue);
        Pal.Restore(w, s);
        return s.Get();
    }

    // S1. A view that is refused lent nothing, and the exception reaches the caller.
    [Divergent]
    [Throws(typeof(ArgumentException), "lo > hi")]
    [Ensures("Result == value")]
    public static int Propagated(int value, int lo, int hi)
    {
        Range<int> s = new Range<int>(value);
        var w = s.Between(lo, hi);
        Pal.Restore(w, s);
        return s.Get();
    }
}
