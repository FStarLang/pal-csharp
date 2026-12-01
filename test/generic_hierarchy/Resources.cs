using PalLang;
using System;

namespace PalCSharp.Tests;

public abstract class ArraySlot<T>
{
    [Model]
    protected abstract T Value { get; }

    [Spec]
    public T Item => Value;

    [Frac("p")]
    [Requires("source.Length == 1")]
    [Ensures("Pal.Same(Result, Pal.Contents(source)[0])")]
    public abstract T ReadFirst([Frac("q")] T[] source);

    [Requires("buffer.Length == 1")]
    [Ensures("Pal.Same(@this.Item, Old(Pal.Contents(buffer)[0]))")]
    [Ensures("buffer.Length == 1")]
    [Ensures("Pal.Same(Pal.Contents(buffer)[0], Old(@this.Item))")]
    public abstract void Exchange(T[] buffer);

    [Frac("p")]
    [Ensures("Result.Length == 1")]
    [Ensures("Pal.Contents(Result)[0] == 7")]
    public abstract int[] Marker();

    [Frac("p")]
    [Ensures("Result.Length == 1")]
    [Ensures("Pal.Same(Pal.Contents(Result)[0], @this.Item)")]
    public abstract T[] Snapshot();

    [Throws(typeof(InvalidOperationException), "fail")]
    [Ensures("!fail")]
    [Ensures("Pal.Same(@this.Item, value)")]
    public abstract void ReplaceOrThrow(T value, bool fail);

    [Throws(typeof(InvalidOperationException), "fail")]
    [Requires("buffer.Length == 1")]
    [Ensures("!fail && buffer.Length == 1")]
    [Ensures("Pal.Same(@this.Item, Old(Pal.Contents(buffer)[0]))")]
    [Ensures("Pal.Same(Pal.Contents(buffer)[0], Old(@this.Item))")]
    public abstract void ExchangeOrThrow(T[] buffer, bool fail);

    [Frac("p")]
    [Throws(typeof(InvalidOperationException), "fail")]
    [Ensures("!fail && Result.Length == 1 && Pal.Contents(Result)[0] == 8")]
    public abstract int[] MarkerOrThrow(bool fail);

    [Ensures("Pal.Same(@this.Item, Old(value))")]
    [Ensures("Pal.Same(value, Old(@this.Item))")]
    public abstract void SwapRef(ref T value);

    [Frac("p")]
    [Ensures("Pal.Same(value, @this.Item)")]
    public abstract void ReadOut(out T value);

    [Frac("p")]
    [Ensures("Pal.Same(Result.Item, value)")]
    public abstract SlotToken<T> MakeToken(T value);

    [Frac("p")]
    [Ensures("Pal.Same(Result, token.Item)")]
    public abstract T ReadToken([Frac("q")] SlotToken<T> token);

    [Frac("p")]
    [Ensures("Pal.Same(token.Item, value)")]
    public abstract void ReplaceToken(SlotToken<T> token, T value);

    [Frac("p")]
    [Throws(typeof(InvalidOperationException), "fail")]
    [Ensures("!fail && Pal.Same(token.Item, value)")]
    public abstract void ReplaceTokenOrThrow(SlotToken<T> token, T value, bool fail);
}

public sealed class SlotToken<T>
{
    private T stored;

    [Model]
    private T Value => stored;

    [Spec]
    public T Item => Value;

    [Ensures("Pal.Same(@this.Item, value)")]
    public SlotToken(T value) { stored = value; }

    [Frac("p")]
    [Ensures("Pal.Same(Result, @this.Item)")]
    public T Read() => stored;

    [Ensures("Pal.Same(@this.Item, value)")]
    public void Replace(T value) { stored = value; }
}

public abstract class ArrayMiddle<U> : ArraySlot<U>
{
    [Model]
    protected abstract U MiddleValue { get; }

    protected override U Value => MiddleValue;
}

public sealed class ArrayLeaf<V> : ArrayMiddle<V>
{
    private V stored;

    [Model]
    private V OwnValue => stored;

    protected override V MiddleValue => OwnValue;

    [Ensures("Pal.Same(@this.Item, value)")]
    public ArrayLeaf(V value) { stored = value; }

    public override V ReadFirst(V[] source) => source[0];

    public override void Exchange(V[] buffer)
    {
        V old = stored;
        stored = buffer[0];
        buffer[0] = old;
    }

    public override int[] Marker()
    {
        int[] result = new int[1];
        result[0] = 7;
        return result;
    }

    public override V[] Snapshot()
    {
        V[] result = new V[1];
        result[0] = stored;
        return result;
    }

    public override void ReplaceOrThrow(V value, bool fail)
    {
        stored = value;
        if (fail) throw new InvalidOperationException();
    }

    public override void ExchangeOrThrow(V[] buffer, bool fail)
    {
        V old = stored;
        stored = buffer[0];
        buffer[0] = old;
        if (fail) throw new InvalidOperationException();
    }

    public override int[] MarkerOrThrow(bool fail)
    {
        if (fail) throw new InvalidOperationException();
        int[] result = new int[1];
        result[0] = 8;
        return result;
    }

    public override void SwapRef(ref V value)
    {
        V old = stored;
        stored = value;
        value = old;
    }

    public override void ReadOut(out V value) { value = stored; }

    public override SlotToken<V> MakeToken(V value) => new SlotToken<V>(value);

    public override V ReadToken(SlotToken<V> token) => token.Read();

    public override void ReplaceToken(SlotToken<V> token, V value) { token.Replace(value); }

    public override void ReplaceTokenOrThrow(SlotToken<V> token, V value, bool fail)
    {
        token.Replace(value);
        if (fail) throw new InvalidOperationException();
    }
}

public static class ArraySlotClients
{
    [Ensures("Result.Length == 1")]
    [Ensures("Pal.Same(Pal.Contents(Result)[0], cell.Item)")]
    public static T[] Snapshot<T>([Frac("p")] ArraySlot<T> cell) => cell.Snapshot();

    [Ensures("Result.Length == 1")]
    [Ensures("Pal.Same(Pal.Contents(Result)[0], value)")]
    public static T[] InstallSnapshot<T>(T value)
    {
        ArraySlot<T> cell = new ArrayLeaf<T>(value);
        return Snapshot(cell);
    }

    [Ensures("Pal.Same(token.Item, value)")]
    public static void RecoverToken<T>(
        [Frac("p")] ArraySlot<T> cell, SlotToken<T> token, T value, bool fail)
    {
        try { cell.ReplaceTokenOrThrow(token, value, fail); }
        catch (InvalidOperationException) { }
        token.Replace(value);
    }

    [Ensures("Pal.Same(Result.Item, value)")]
    public static SlotToken<T> OwnedResult<T>([Frac("p")] ArraySlot<T> cell, T value)
    {
        SlotToken<T> token = cell.MakeToken(value);
        T read = cell.ReadToken(token);
        Pal.Assert(Pal.Same(read, value));
        cell.ReplaceToken(token, value);
        return token;
    }

    [Ensures("cell.Item == value && Result == Old(cell.Item)")]
    public static int RefAndOut(ArraySlot<int> cell, int value)
    {
        int next = value;
        int read = 0;
        cell.SwapRef(ref next);
        cell.ReadOut(out read);
        Pal.Assert(read == value);
        return next;
    }

    [Throws(typeof(InvalidOperationException), "fail")]
    [Ensures("!fail")]
    [Ensures("Pal.Same(cell.Item, value)")]
    public static void Forward<T>(ArraySlot<T> cell, T value, bool fail)
    {
        cell.ReplaceOrThrow(value, fail);
    }

    [Ensures("Pal.Same(cell.Item, value)")]
    public static void Recover<T>(ArraySlot<T> cell, T value, bool fail)
    {
        try { cell.ReplaceOrThrow(value, fail); }
        catch (InvalidOperationException) { }
        cell.ReplaceOrThrow(value, false);
    }

    [Requires("buffer.Length == 1")]
    [Ensures("buffer.Length == 1")]
    [Ensures("Pal.Same(cell.Item, value)")]
    public static void RecoverArray<T>(ArraySlot<T> cell, T[] buffer, T value, bool fail)
    {
        try
        {
            Pal.Invariant(buffer.Length == 1);
            cell.ExchangeOrThrow(buffer, fail);
        }
        catch (InvalidOperationException) { }
        buffer[0] = value;
        cell.Exchange(buffer);
    }

    [Throws(typeof(InvalidOperationException), "fail")]
    [Ensures("!fail && Result.Length == 1 && Pal.Contents(Result)[0] == 8")]
    public static int[] ForwardResult<T>([Frac("p")] ArraySlot<T> cell, bool fail)
    {
        return cell.MarkerOrThrow(fail);
    }

    [Requires("buffer.Length == 1")]
    [Ensures("buffer.Length == 1")]
    [Ensures("Pal.Same(Pal.Contents(buffer)[0], Old(cell.Item))")]
    [Ensures("Pal.Same(cell.Item, Old(Pal.Contents(buffer)[0]))")]
    [Ensures("Result.Length == 1")]
    [Ensures("Pal.Contents(Result)[0] == 7")]
    public static int[] ExchangeAndMark<T>(ArraySlot<T> cell, T[] buffer)
    {
        T next = cell.ReadFirst(buffer);
        cell.Exchange(buffer);
        Pal.Assert(Pal.Same(cell.Item, next));
        return cell.Marker();
    }

    [Ensures("Result.Length == 1 && Pal.Contents(Result)[0] == 7")]
    public static int[] CreateAndExchange()
    {
        ArraySlot<int> cell = new ArrayLeaf<int>(4);
        int[] buffer = new int[1];
        buffer[0] = 9;
        int[] result = ExchangeAndMark(cell, buffer);
        Pal.Assert(cell.Item == 9);
        Pal.Assert(Pal.Contents(buffer)[0] == 4);
        return result;
    }
}
