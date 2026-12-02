// Divergent virtual methods (doc/divergence-plan.md D2). Divergence is part of a slot's
// contract: a `[Divergent]` abstract method is an `stt_div` slot, and everything that
// dispatches through it is divergent. An override of a divergent slot may be total -- it
// is lifted into the slot -- but an override of a total slot may not be divergent
// (PALCS0598, in the diagnostics suite).
using System;
using PalLang;

public abstract class Counter
{
    [Refine("Result >= 0")]
    [Model]
    protected abstract SpecInt Count { get; }

    [Spec]
    public SpecInt TheCount => Count;

    /// <summary>A divergent slot, read-only.</summary>
    [Divergent]
    [Frac("p")]
    [Requires("@this.TheCount <= 1000")]
    [Ensures("Result == @this.TheCount")]
    public abstract int Settle();

    /// <summary>A divergent slot that moves the model.</summary>
    [Divergent]
    [Requires("@this.TheCount < 1000")]
    [Ensures("@this.TheCount == Old(@this.TheCount) + 1")]
    public abstract void Bump();

    /// <summary>A divergent slot that may throw.</summary>
    [Divergent]
    [Frac("p")]
    [Throws(typeof(ArgumentOutOfRangeException), "k < 0")]
    [Requires("@this.TheCount <= 1000")]
    [Ensures("Result == @this.TheCount")]
    public abstract int SettleChecked(int k);

    /// <summary>A total slot, alongside: its dispatch stays total.</summary>
    [Frac("p")]
    [Ensures("Result == @this.TheCount")]
    public abstract int Peek();
}

/// <summary>An intermediate class: the inherited slots are re-dispatched (R9.18).</summary>
public abstract class Tally : Counter
{
    [Refine("Result >= 0")]
    [Model]
    protected abstract SpecInt Total { get; }

    protected override SpecInt Count => Total;
}

/// <summary>Divergent overrides: counting up to the model without a measure.</summary>
[Invariant("n >= 0")]
public sealed class Slow : Tally
{
    private int n;

    [Refine("Result >= 0")]
    [Model]
    private SpecInt N => n;

    protected override SpecInt Total => N;

    [Spec]
    public SpecInt TheN => N;

    [Requires("k >= 0")]
    [Ensures("@this.TheN == k")]
    public Slow(int k)
    {
        n = k;
    }

    [Divergent]
    public override int Settle()
    {
        int i = 0;
        while (i != n)
        {
            Pal.Invariant(0 <= i && i <= n && n <= 1000);
            i = i + 1;
        }
        return i;
    }

    [Divergent]
    public override void Bump()
    {
        int i = 0;
        while (i != n)
        {
            Pal.Invariant(0 <= i && i <= n && n < 1000);
            i = i + 1;
        }
        n = i + 1;
    }

    [Divergent]
    public override int SettleChecked(int k)
    {
        if (k < 0) throw new ArgumentOutOfRangeException(nameof(k));
        int i = 0;
        while (i != n)
        {
            Pal.Invariant(0 <= i && i <= n && n <= 1000);
            i = i + 1;
        }
        return i;
    }

    public override int Peek()
    {
        return n;
    }
}

/// <summary>Total overrides of the same divergent slots, lifted into them.</summary>
[Invariant("n >= 0")]
public sealed class Fast : Counter
{
    private int n;

    [Refine("Result >= 0")]
    [Model]
    private SpecInt N => n;

    protected override SpecInt Count => N;

    [Spec]
    public SpecInt TheN => N;

    [Requires("k >= 0")]
    [Ensures("@this.TheN == k")]
    public Fast(int k)
    {
        n = k;
    }

    public override int Settle()
    {
        return n;
    }

    public override void Bump()
    {
        n = n + 1;
    }

    public override int SettleChecked(int k)
    {
        if (k < 0) throw new ArgumentOutOfRangeException(nameof(k));
        return n;
    }

    public override int Peek()
    {
        return n;
    }
}

public static class SlotClients
{
    /// <summary>Dispatch through a divergent slot is divergent.</summary>
    [Divergent]
    [Requires("c.TheCount < 1000")]
    [Ensures("c.TheCount == Old(c.TheCount) + 1")]
    [Ensures("Result == Old(c.TheCount) + 1")]
    public static int BumpAndSettle(Counter c)
    {
        c.Bump();
        return c.Settle();
    }

    /// <summary>Dispatch through a total slot stays total.</summary>
    [Ensures("Result == c.TheCount")]
    public static int PeekTotal(Counter c)
    {
        return c.Peek();
    }

    /// <summary>
    /// A divergent slot that may throw, inside a `try`. There is no postcondition because
    /// a `try` does not yet carry facts about `r` out (as with `Divergent.Caller`).
    /// </summary>
    [Divergent]
    [Requires("c.TheCount <= 1000")]
    public static int Guarded(Counter c)
    {
        int r = 0;
        try
        {
            r = c.SettleChecked(1);
        }
        catch (ArgumentOutOfRangeException)
        {
            r = c.Peek();
        }
        return r;
    }

    [Divergent]
    [Ensures("Result == 5")]
    public static int Both()
    {
        Counter s = new Slow(1);
        Counter f = new Fast(2);
        int a = BumpAndSettle(s);
        int b = BumpAndSettle(f);
        Guarded(f);
        return a + b;
    }

    /// <summary>A total method may still call a total override directly.</summary>
    [Ensures("Result == 4")]
    public static int Direct()
    {
        Fast f = new Fast(4);
        return f.Settle();
    }
}
