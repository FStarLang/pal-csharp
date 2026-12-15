// EXPECT-PULSE: pow2 31
// R24.8, R24.16. A `ref` local's index is held as an `int`, so binding `ref a[i]` for a
// `long i` narrows the index in code. The narrowing must be exact: `i == 2^32` would
// truncate to 0, which is in bounds, but the CLR throws (issue #58).
using PalLang;

public static class LongRefIndexTruncated
{
    [Requires("i == 4294967296L")]
    public static void Set(long i)
    {
        int[] b = new int[4];
        // MARKER
        ref int r = ref b[i];
        r = 3;
    }
}
