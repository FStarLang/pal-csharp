// `[Divergent]` (doc/divergence-plan.md D1). A divergent method's contract is partial
// correctness: if it returns, its postcondition holds. It is emitted as a Pulse
// `divergent fn`, so its loops and its recursion need no measure, and it may call total
// code freely. A total method may not call it (PALCS0596, in the diagnostics suite).
using System;
using PalLang;

public static class Divergent
{
    /// <summary>
    /// Euclid by subtraction. It does terminate, but the loop has no counter, so a total
    /// method would need `Pal.Decreases(a + b)`; a divergent one needs nothing.
    /// </summary>
    [Divergent]
    [Requires("0 < a && 0 < b && a <= 1000 && b <= 1000")]
    [Ensures("0 < Result && Result <= 1000")]
    public static int Gcd(int a, int b)
    {
        while (a != b)
        {
            Pal.Invariant(0 < a && 0 < b && a <= 1000 && b <= 1000);
            if (a > b) a -= b;
            else b -= a;
        }
        return a;
    }

    /// <summary>Recursion without `[Decreases]`: a `divergent fn rec`.</summary>
    [Divergent]
    [Requires("0 <= n")]
    [Ensures("Result == 0")]
    public static int Down(int n)
    {
        if (n == 0) return 0;
        return Down(n - 1);
    }

    /// <summary>
    /// A server loop. It never returns, and partial correctness lets it say so: the
    /// postcondition `false` holds of every return, because there is none.
    /// </summary>
    [Divergent]
    [Ensures("false")]
    public static void Serve()
    {
        while (true)
        {
        }
    }

    [Requires("0 < x && x < int.MaxValue")]
    [Ensures("Result == x + 1")]
    public static int Succ(int x) => x + 1;

    /// <summary>Divergent code composes with total code and with divergent code.</summary>
    [Divergent]
    [Requires("0 < a && 0 < b && a <= 1000 && b <= 1000")]
    [Ensures("1 < Result")]
    public static int Both(int a, int b)
    {
        int g = Gcd(a, b);
        int z = Down(g);
        return Succ(g) + z;
    }

    /// <summary>
    /// A divergent method that may throw: its outcome and no-throw wrappers call it, so
    /// they are divergent too.
    /// </summary>
    [Divergent]
    [Throws(typeof(ArgumentOutOfRangeException), "n < 0")]
    [Ensures("Result == 0")]
    public static int Checked(int n)
    {
        if (n < 0) throw new ArgumentOutOfRangeException(nameof(n));
        return Down(n);
    }

    /// <summary>A divergent call inside a `try`: the catch helper is divergent too.</summary>
    [Divergent]
    public static int Caller(int n)
    {
        int r = 0;
        try
        {
            r = Checked(n);
        }
        catch (ArgumentOutOfRangeException)
        {
            r = 0;
        }
        return r;
    }

    /// <summary>A precondition that rules the exception out.</summary>
    [Divergent]
    [Requires("0 <= n")]
    [Ensures("Result == 0")]
    public static int NoThrow(int n) => Checked(n);
}
