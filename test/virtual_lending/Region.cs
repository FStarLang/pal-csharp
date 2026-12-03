using System.Collections.Generic;
using PalLang;

namespace PalCSharp.Tests;

// S2. A lender whose nodes are a region, as SortedSet's are: the window reads the lender's
// tree and gives it back as the lender left it.
public class RSet<T>
{
    protected readonly IComparer<T> comparer;
    protected Node? root;

    [Model]
    protected virtual SpecTree<(T, bool)> Nodes => Pal.Tree<(T, bool)>(root);

    [Spec] public SpecTree<(T, bool)> SpecNodes => Nodes;

    [Ensures("@this.SpecNodes.IsLeaf")]
    public RSet() { comparer = Comparer<T>.Default; }

    [Ensures("Result == @this.SpecNodes.IsLeaf")]
    [Ensures("@this.SpecNodes == Pal.Old(@this.SpecNodes)")]
    public virtual bool IsEmpty() => root == null;

    [Ensures("@this.SpecNodes.IsLeaf")]
    public virtual void Clear() { root = null; }

    [Divergent]
    [return: Lends("this")]
    [Restores("@this.SpecNodes == Result.SpecNodes")]
    [Ensures("Result.SpecNodes == Pal.Old(@this.SpecNodes)")]
    public virtual RSet<T> View() => new RSub<T>(this);

    [Region]
    protected internal sealed class Node
    {
        public T Item;
        public Node? Left;
        public Node? Right;
        public bool IsRed;

        public Node(T item, bool isRed)
        {
            Item = item;
            IsRed = isRed;
            Left = null;
            Right = null;
        }

        [Model]
        private (T, bool) View => (Item, IsRed);
    }
}

public sealed class RSub<T> : RSet<T>
{
    [Lent] private readonly RSet<T> source;

    [Model]
    private SpecTree<(T, bool)> Viewed => source.SpecNodes;

    protected override SpecTree<(T, bool)> Nodes => Viewed;

    [Ensures("@this.SpecNodes == Old(source.SpecNodes)")]
    public RSub(RSet<T> source) { this.source = source; }

    public override bool IsEmpty() => source.IsEmpty();

    public override void Clear() { source.Clear(); }

    public override RSet<T> View() => new RSub<T>(source);
}

public static class RSetClients
{
    [Divergent]
    [Ensures("Result")]
    public static bool Cleared()
    {
        RSet<int> s = new RSet<int>();
        var w = s.View();
        w.Clear();
        Pal.Restore(w, s);
        return s.IsEmpty();
    }
}
