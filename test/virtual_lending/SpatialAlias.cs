using System;
using System.Diagnostics;
using PalLang;

[assembly: IncludePulseFile("SpatialLease.fst")]

namespace PalCSharp.Tests;

// S2c. A window whose inherited pointer aliases the lender's cell, as a `TreeSubSet`'s
// `root` points into its set's tree. The window ties the pointer to the lent
// owner's model when it reads, and it reads the cell by leasing the owner's invariant.
// The pointer is not an invariant: a re-lent owner may come back with another root, so
// the window re-reads it first, as `TreeSubSet.VersionCheck` does.
[Invariant("SpatialSpec.Holds(cell, SpatialSpec.Value(state), Pal.Permission())")]
public class ASet
{
    protected SCell? cell;
#if PAL
    protected SState state;

    [Model]
    protected virtual (SCell?, SpecInt) Model => (cell, SpatialSpec.Value(state));

    [Spec] public SCell? Root => Model.Item1;
    [Spec] public SpecInt Value => Model.Item2;
#endif

    [Ensures("@this.Value == 0")]
    public ASet()
    {
        cell = null;
#if PAL
        state = SpatialSpec.Make(0);
        SpatialProof.Empty(Perm.Full);
#endif
    }

    [Ensures("Result == @this.Value")]
    [Ensures("@this.Value == Pal.Old(@this.Value) && @this.Root == Pal.Old(@this.Root)")]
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

    [Ensures("Result == @this.Root")]
    [Ensures("@this.Value == Pal.Old(@this.Value) && @this.Root == Pal.Old(@this.Root)")]
    public virtual SCell? RootOf() => cell;

    [Divergent]
    [return: Lends("this")]
    [Restores("@this.Value == Result.Value && @this.Root == Result.Root")]
    [Ensures("Result.Value == Pal.Old(@this.Value) && Result.Root == Pal.Old(@this.Root)")]
    public virtual ASet View() => new ASub(this);
}

public sealed class ASub : ASet
{
    [Lent] private readonly ASet source;

#if PAL
    [Model]
    private (SCell?, SpecInt) Viewed => (source.Root, source.Value);

    protected override (SCell?, SpecInt) Model => Viewed;
#endif

    [Ensures("@this.Value == Old(source.Value) && @this.Root == Old(source.Root)")]
    public ASub(ASet source)
    {
        this.source = source;
#if PAL
        SpatialProof.Release(cell, 0);
#endif
        cell = source.RootOf();
    }

    // The window reads the lender's cell itself, leasing the lender's ownership of it.
    public override int Get()
    {
        SCell? root = source.RootOf();
#if PAL
        Ghost<SpecInt> value = source.Value;
        ASetLeaseProof.Open(root, value.Value, Pal.Permission());
#endif
        if (root == null)
        {
#if PAL
            SpatialProof.NullValue(root, value.Value, Pal.Permission());
            ASetLeaseProof.Close(root, value.Value, Pal.Permission());
#endif
            return 0;
        }
#if PAL
        SpatialProof.Open(root, value.Value, Pal.Permission());
#endif
        int result = root.value;
#if PAL
        SpatialProof.CloseOpened(root, value.Value, Pal.Permission());
        ASetLeaseProof.Close(root, value.Value, Pal.Permission());
#endif
        return result;
    }

    public override SCell? RootOf() => source.RootOf();

    public override ASet View() => new ASub(source);
}

[SpecType("Class_ASet__impl.class_ASet__impl")]
public readonly struct ASetLeaf { }

[SpecType("Class_ASet__impl.class_ASet__impl__model")]
public readonly struct ASetSnapshot { }

public static class ASetLeaseSpec
{
    [SpecOp("SpatialLease.set_inv")]
    public static SlProp SetInv(ASetLeaf owner, ASetSnapshot snapshot, Perm permission) => throw new InvalidOperationException();
    [SpecOp("SpatialLease.rest")]
    public static SlProp Rest(ASetLeaf owner, ASetSnapshot snapshot, Perm permission) => throw new InvalidOperationException();
    [SpecOp("SpatialLease.matches")]
    public static bool Matches(ASetSnapshot snapshot, SCell? root, SpecInt value) => throw new InvalidOperationException();
}

// The lender's ownership of its cell, leased to a window that holds the lender: the cell's
// resource out, the rest of the lender's record kept aside, and both put back together.
public static class ASetLeaseProof
{
    [Lemma, Conditional("PAL")]
    [GhostArg("ASetLeaf owner"), GhostArg("ASetSnapshot snapshot")]
    [PulseBody("SpatialLease.open_set $(owner) $(snapshot) $(root) $(value) $(permission)")]
    [Requires("ASetLeaseSpec.SetInv(owner, snapshot, permission)")]
    [Requires("ASetLeaseSpec.Matches(snapshot, root, value)")]
    [Ensures("SpatialSpec.Holds(root, value, permission)")]
    [Ensures("ASetLeaseSpec.Rest(owner, snapshot, permission)")]
    [Ensures("ASetLeaseSpec.Matches(snapshot, root, value)")]
    public static void Open(SCell? root, SpecInt value, Ghost<Perm> permission) { }

    [Lemma, Conditional("PAL")]
    [GhostArg("ASetLeaf owner"), GhostArg("ASetSnapshot snapshot")]
    [PulseBody("SpatialLease.close_set $(owner) $(snapshot) $(root) $(value) $(permission)")]
    [Requires("SpatialSpec.Holds(root, value, permission)")]
    [Requires("ASetLeaseSpec.Rest(owner, snapshot, permission)")]
    [Requires("ASetLeaseSpec.Matches(snapshot, root, value)")]
    [Ensures("ASetLeaseSpec.SetInv(owner, snapshot, permission)")]
    public static void Close(SCell? root, SpecInt value, Ghost<Perm> permission) { }
}

public static class ASetClients
{
    [Divergent]
    [Ensures("Result == 0")]
    public static int ReadThrough()
    {
        var s = new ASet();
        var w = s.View();
        int result = w.Get();
        Pal.Restore(w, s);
        return result;
    }
}
