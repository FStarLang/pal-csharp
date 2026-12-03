using PalLang;
using System;

namespace PalCSharp.Tests;

[Invariant("data.Length == 1")]
public sealed class ArrayCell<Element, Stamp> : Slot<Element, Stamp>
{
    private Element[] data;

    [Model]
    private Element OwnValue => data[0];

    protected override Element Value => OwnValue;

    [Ensures("Pal.Same(@this.Item, value)")]
    public ArrayCell(Element value)
    {
        data = new Element[1];
        data[0] = value;
    }

    public override Element Read() => data[0];

    public override Element Replace(Element value)
    {
        Element previous = data[0];
        data[0] = value;
        return previous;
    }
}

public static class LaterClient
{
    [Ensures("Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], value)")]
    public static T[] Inherit<T, Tag>(T value)
    {
        InheritedCell<T, Tag> cell = new LaterInherited<T, Tag>(value);
        T read = InheritedClients.Read(cell);
        Pal.Assert(Pal.Same(read, value));
        return cell.Snapshot();
    }

    [Ensures("Result.Length == 1 && Pal.Same(Pal.Contents(Result)[0], value)")]
    public static T[] Snapshot<T, Tag>(T value)
    {
        DefaultSlot<T, Tag> cell = new LaterDefaultLeaf<T, Tag>(value);
        return DefaultClients.Snapshot(cell);
    }

    [Invariant("ready")]
    public sealed class LaterInherited<Element, Stamp> : InheritedCell<Element, Stamp>
    {
        private bool ready;

        [Ensures("Pal.Same(@this.Item, value)")]
        public LaterInherited(Element value) : base(value) { ready = true; }

        public override Element Read()
        {
            if (!ready) throw new InvalidOperationException();
            return base.Read();
        }
    }

    // R9.22 across units: this unit's leaf is tested for, and the earlier unit's tests,
    // compiled before ArrayCell existed, are run on it.
    [Divergent]
    [Ensures("Pal.Same(slot.Item, value)")]
    public static void SetArray<T, Tag>(Slot<T, Tag> slot, T value)
    {
        if (slot is ArrayCell<T, Tag> cell)
        {
            cell.Replace(value);
        }
        else
        {
            slot.Replace(value);
        }
    }

    [Divergent]
    [Ensures("Result == third")]
    public static int TypeTests(int first, int second, int third)
    {
        Slot<int, bool> cell = new ArrayCell<int, bool>(first);
        TypeTestClients.SetLeaf(cell, second);
        Pal.Assert(cell.Item == second);
        SetArray(cell, third);
        bool deep = TypeTestClients.IsDeep(cell);
        return cell.Read();
    }

    [Ensures("Result == oldValue")]
    public static int Run(int oldValue, int newValue)
    {
        var cell = new ArrayCell<int, bool>(oldValue);
        return CellClients.Update(cell, newValue);
    }

    public sealed class LaterDefaultLeaf<Element, Stamp> : DefaultSlot<Element, Stamp>
    {
        private Element stored;

        [Model]
        private Element OwnValue => stored;

        protected override Element Value => OwnValue;

        [Ensures("Pal.Same(@this.Item, value)")]
        public LaterDefaultLeaf(Element value) { stored = value; }

        public override Element[] Snapshot()
        {
            Element[] result = new Element[1];
            result[0] = stored;
            return result;
        }
    }
}
