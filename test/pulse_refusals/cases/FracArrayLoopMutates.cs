// EXPECT-PULSE: A.pts_to
using PalLang;

public static class FracArrayLoopMutates
{
    [Requires("a.Length > 0")]
    public static void SetLoopElement(int[] a)
    {
        a[0] = 1;
    }

    [Requires("a.Length > 0")]
    public static void MutateFractionalArrayInLoop([Frac("p")] int[] a)
    {
        int i = 0;
        while (i < 1)
        {
            Pal.Invariant(0 <= i && i <= 1);
            Pal.Invariant(a.Length > 0);
            Pal.Decreases(1 - i);
            // MARKER
            SetLoopElement(a);
            i++;
        }
    }
}
