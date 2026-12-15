// EXPECT-PULSE: < FStar.Seq.Base.length
// R24.16. A `long` array index is the value it is, not its low 32 bits. `i == 2^32` would
// truncate to 0, which is in bounds; the CLR throws `IndexOutOfRangeException` instead, so
// the access is in bounds only if the value itself is (issue #58).
using PalLang;

public static class LongIndexTruncated
{
    [Requires("Pal.Contents(a).Length >= 1 && i == 4294967296L")]
    public static long At(long[] a, long i)
    {
        // MARKER
        return a[i];
    }
}
