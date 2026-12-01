using PalLang;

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
    [Ensures("Result == oldValue")]
    public static int Run(int oldValue, int newValue)
    {
        var cell = new ArrayCell<int, bool>(oldValue);
        return CellClients.Update(cell, newValue);
    }
}
