using PalLang;

namespace PalCSharp.Tests;

public abstract class Slot<T, Tag>
{
    [Model]
    protected abstract T Value { get; }

    [Spec]
    public T Item => Value;

    [Frac("p")]
    [Ensures("Pal.Same(Result, @this.Item)")]
    public abstract T Read();

    [Ensures("Pal.Same(@this.Item, value)")]
    [Ensures("Pal.Same(Result, Old(@this.Item))")]
    public abstract T Replace(T value);
}

public sealed class DirectCell<T, Tag> : Slot<T, Tag>
{
    private T stored;

    [Model]
    private T OwnValue => stored;

    protected override T Value => OwnValue;

    [Ensures("Pal.Same(@this.Item, value)")]
    public DirectCell(T value) { stored = value; }

    public override T Read() => stored;

    public override T Replace(T value)
    {
        T previous = stored;
        stored = value;
        return previous;
    }
}

public sealed class SwappedCell<X, Y> : Slot<Y, X>
{
    private Y stored;

    [Model]
    private Y OwnValue => stored;

    protected override Y Value => OwnValue;

    [Ensures("Pal.Same(@this.Item, value)")]
    public SwappedCell(Y value) { stored = value; }

    public override Y Read() => stored;

    public override Y Replace(Y value)
    {
        Y previous = stored;
        stored = value;
        return previous;
    }
}

public sealed class IntegerCell : Slot<int, bool>
{
    private int stored;

    [Model]
    private int OwnValue => stored;

    protected override int Value => OwnValue;

    [Ensures("@this.Item == value")]
    public IntegerCell(int value) { stored = value; }

    public override int Read() => stored;

    public override int Replace(int value)
    {
        int previous = stored;
        stored = value;
        return previous;
    }
}

public abstract class MiddleSlot<A, B> : Slot<B, A>
{
    [Model]
    protected abstract B MiddleValue { get; }

    protected override B Value => MiddleValue;
}

public sealed class DeepCell<P, Q> : MiddleSlot<P, Q>
{
    private Q stored;

    [Model]
    private Q OwnValue => stored;

    protected override Q MiddleValue => OwnValue;

    [Ensures("Pal.Same(@this.Item, value)")]
    public DeepCell(Q value) { stored = value; }

    public override Q Read() => stored;

    public override Q Replace(Q value)
    {
        Q previous = stored;
        stored = value;
        return previous;
    }
}

public static class CellClients
{
    [Ensures("Pal.Same(slot.Item, value)")]
    [Ensures("Pal.Same(Result, Old(slot.Item))")]
    public static T Update<T, Tag>(Slot<T, Tag> slot, T value)
    {
        T previous = slot.Replace(value);
        T current = slot.Read();
        Pal.Assert(Pal.Same(current, value));
        return previous;
    }

    [Ensures("Result == oldValue")]
    public static int Direct(int oldValue, int newValue)
    {
        var cell = new DirectCell<int, bool>(oldValue);
        return Update(cell, newValue);
    }

    [Ensures("Result == oldValue")]
    public static int Swapped(int oldValue, int newValue)
    {
        var cell = new SwappedCell<bool, int>(oldValue);
        return Update(cell, newValue);
    }

    [Ensures("Result == oldValue")]
    public static int Closed(int oldValue, int newValue)
    {
        var cell = new IntegerCell(oldValue);
        return Update(cell, newValue);
    }

    [Ensures("Result == oldValue")]
    public static int Deep(int oldValue, int newValue)
    {
        var cell = new DeepCell<bool, int>(oldValue);
        return Update(cell, newValue);
    }

    [Ensures("Result == oldValue")]
    public static int ThroughMiddle(int oldValue, int newValue)
    {
        MiddleSlot<bool, int> cell = new DeepCell<bool, int>(oldValue);
        return Update(cell, newValue);
    }
}

// R9.22. A type test that may fail is `try_recover`, which is divergent (D3), so these
// methods and their callers are `[Divergent]`: their contracts are partial correctness.
public static class TypeTestClients
{
    [Divergent]
    [Ensures("Pal.Same(slot.Item, value)")]
    public static void SetLeaf<T, Tag>(Slot<T, Tag> slot, T value)
    {
        if (slot is DirectCell<T, Tag> cell)
        {
            cell.Replace(value);
        }
        else
        {
            slot.Replace(value);
        }
    }

    [Divergent]
    [Ensures("Pal.Same(slot.Item, value)")]
    public static void SetMiddle<T, Tag>(Slot<T, Tag> slot, T value)
    {
        if (slot is MiddleSlot<Tag, T> middle)
        {
            middle.Replace(value);
        }
        else
        {
            slot.Replace(value);
        }
    }

    [Divergent]
    [Ensures("Pal.Same(slot.Item, Old(slot.Item))")]
    public static bool IsDeep<T, Tag>([Frac("p")] Slot<T, Tag> slot)
    {
        if (slot is DeepCell<Tag, T> deep)
        {
            T seen = deep.Read();
            Pal.Assert(Pal.Same(seen, deep.Item));
            return true;
        }
        return false;
    }

    [Divergent]
    [Ensures("Result == newValue")]
    public static int Client(int oldValue, int newValue)
    {
        Slot<int, bool> cell = new DirectCell<int, bool>(oldValue);
        SetLeaf(cell, newValue);
        return cell.Read();
    }

    [Divergent]
    [Ensures("Result == newValue")]
    public static int DeepClient(int oldValue, int newValue)
    {
        Slot<int, bool> cell = new DeepCell<bool, int>(oldValue);
        SetMiddle(cell, newValue);
        bool deep = IsDeep(cell);
        return cell.Read();
    }
}
