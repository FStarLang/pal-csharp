using System;
using System.Diagnostics;
using PalLang;

[assembly: IncludePulseFile("SpatialCells.fst")]

namespace PalCSharp.Tests;

// S2b. A lender whose ownership of its cell is a spatial invariant, as SortedSet's of its
// tree is, rather than a `[Region]`. The window inherits the field but not the invariant
// over it (R9.27d): the lender owns the cell, and the window reaches it through the lender.
[Plain]
public sealed class SCell
{
    public int value;

    [Ensures("SpatialSpec.Fresh(Result, initial)")]
    public SCell(int initial) { value = initial; }
}

[SpecType("SpatialCells.state")]
public readonly struct SState { }

public static class SpatialSpec
{
    [SpecOp("SpatialCells.make")]
    public static SState Make(int value) => throw new InvalidOperationException();
    [SpecOp("SpatialCells.value")]
    public static SpecInt Value(SState state) => throw new InvalidOperationException();
    [SpecOp("SpatialCells.holds")]
    public static SlProp Holds(SCell? cell, SpecInt value, Perm permission) => throw new InvalidOperationException();
    [SpecOp("SpatialCells.opened")]
    public static SlProp Opened(SCell cell, SpecInt value, Perm permission) => throw new InvalidOperationException();
    [SpecOp("SpatialCells.fresh")]
    public static SlProp Fresh(SCell cell, int value) => throw new InvalidOperationException();
}

public static class SpatialProof
{
    [Lemma, Conditional("PAL")]
    [PulseBody("SpatialCells.empty $(permission)")]
    [Ensures("SpatialSpec.Holds(null, 0, permission)")]
    public static void Empty(Ghost<Perm> permission) { }

    [Lemma, Conditional("PAL")]
    [PulseBody("SpatialCells.close_fresh $(cell) $(value)")]
    [Requires("SpatialSpec.Fresh(cell, value)")]
    [Ensures("SpatialSpec.Holds(cell, value, Perm.Full)")]
    public static void Close(SCell cell, int value) { }

    [Lemma, Conditional("PAL")]
    [PulseBody("SpatialCells.null_value $(cell) $(value) $(permission)")]
    [Requires("cell == null")]
    [Preserves("SpatialSpec.Holds(cell, value, permission)")]
    [Ensures("value == 0")]
    public static void NullValue(SCell? cell, SpecInt value, Ghost<Perm> permission) { }

    [Lemma, Conditional("PAL")]
    [PulseBody("SpatialCells.open_cell $(cell) $(value) $(permission)")]
    [Requires("SpatialSpec.Holds(cell, value, permission)")]
    [Ensures("SpatialSpec.Opened(cell, value, permission)")]
    public static void Open(SCell cell, SpecInt value, Ghost<Perm> permission) { }

    [Lemma, Conditional("PAL")]
    [PulseBody("SpatialCells.close_cell $(cell) $(value) $(permission)")]
    [Requires("SpatialSpec.Opened(cell, value, permission)")]
    [Ensures("SpatialSpec.Holds(cell, value, permission)")]
    public static void CloseOpened(SCell cell, SpecInt value, Ghost<Perm> permission) { }

    [Lemma, Conditional("PAL")]
    [PulseBody("SpatialCells.release $(cell) $(value)")]
    [Requires("SpatialSpec.Holds(cell, value, Perm.Full)")]
    public static void Release(SCell? cell, SpecInt value) { }
}

[Invariant("SpatialSpec.Holds(cell, SpatialSpec.Value(state), Pal.Permission())")]
public class SSet
{
    protected SCell? cell;
#if PAL
    protected SState state;

    [Model]
    protected virtual SpecInt Model => SpatialSpec.Value(state);

    [Spec] public SpecInt Value => Model;
#endif

    [Ensures("@this.Value == 0")]
    public SSet()
    {
        cell = null;
#if PAL
        state = SpatialSpec.Make(0);
        SpatialProof.Empty(Perm.Full);
#endif
    }

    [Ensures("Result == @this.Value")]
    [Ensures("@this.Value == Pal.Old(@this.Value)")]
    public virtual int Get()
    {
        if (cell == null)
        {
#if PAL
            SpatialProof.NullValue(cell, SpatialSpec.Value(state), Pal.Permission());
#endif
            return 0;
        }
#if PAL
        SpatialProof.Open(cell, SpatialSpec.Value(state), Pal.Permission());
#endif
        int result = cell.value;
#if PAL
        SpatialProof.CloseOpened(cell, SpatialSpec.Value(state), Pal.Permission());
#endif
        return result;
    }

    [Ensures("@this.Value == value")]
    public virtual void Put(int value)
    {
#if PAL
        SpatialProof.Release(cell, SpatialSpec.Value(state));
#endif
        var fresh = new SCell(value);
        SpatialProof.Close(fresh, value);
        cell = fresh;
#if PAL
        state = SpatialSpec.Make(value);
#endif
    }

    [Divergent]
    [return: Lends("this")]
    [Restores("@this.Value == Result.Value")]
    [Ensures("Result.Value == Pal.Old(@this.Value)")]
    public virtual SSet View() => new SSub(this);
}

public sealed class SSub : SSet
{
    [Lent] private readonly SSet source;

#if PAL
    [Model]
    private SpecInt Viewed => source.Value;

    protected override SpecInt Model => Viewed;
#endif

    [Ensures("@this.Value == Old(source.Value)")]
    public SSub(SSet source)
    {
        this.source = source;
#if PAL
        // The base constructor's empty cell is the window's, and its ownership is not.
        SpatialProof.Release(cell, 0);
#endif
    }

    public override int Get() => source.Get();

    public override void Put(int value) { source.Put(value); }

    public override SSet View() => new SSub(source);
}

public static class SSetClients
{
    [Divergent]
    [Ensures("Result == 5")]
    public static int Viewed()
    {
        var s = new SSet();
        var w = s.View();
        w.Put(5);
        Pal.Restore(w, s);
        return s.Get();
    }
}
