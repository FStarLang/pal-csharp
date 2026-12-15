// R24.16. An array subscript at a `long`, `ulong` or `uint` index is the element at that
// value: the bounds check is on that value (issue #58), and the narrowing to `int` inside
// `Pulse.Lib.CSharp.Array` is exact because an array's length is itself below 2^31.
using PalLang;

public static class LongIndex
{
    [Requires("0 <= i && i < Pal.Contents(a).Length")]
    [Ensures("i < Pal.Contents(a).Length && Result == Pal.Contents(a)[i]")]
    public static long ReadL(long[] a, long i) => a[i];

    [Requires("i < (ulong)Pal.Contents(a).Length")]
    public static int ReadUL(int[] a, ulong i) => a[i];

    [Requires("i < (uint)Pal.Contents(a).Length")]
    public static int ReadU(int[] a, uint i) => a[i];

    [Requires("0 <= i && i < Pal.Contents(a).Length")]
    [Ensures("i < Pal.Contents(a).Length && Pal.Contents(a)[i] == 7")]
    public static void WriteL(int[] a, long i) { a[i] = 7; }

    [Requires("0 <= i && i < Pal.Contents(a).Length && Pal.Contents(a)[i] < 100")]
    [Ensures("i < Pal.Contents(a).Length && Pal.Contents(a)[i] == Pal.Old(Pal.Contents(a)[i]) + 1")]
    public static void IncL(int[] a, long i) { a[i] += 1; }

    // A `ref` local's index is held in an `int` slot, so the `long` is narrowed in code by
    // `int64_to_index`. This case checks that an in-range index proves; the refusal case
    // `LongRefIndexTruncated` checks that an out-of-range one does not.
    [Requires("0 <= i && i < 4")]
    public static int ViaRef(long i)
    {
        int[] b = new int[4];
        ref int r = ref b[i];
        r = 3;
        return b[i];
    }
}
