// EXPECT: PALCS0001
// A constructor may call a method on `this` once its non-null array fields are assigned on
// that path. Here `items` is assigned on only one branch, so the call after the `if` could
// observe its allocation stand-in in place of CLR null.
using PalLang;

public class Bag
{
    private int[] items;
    private int size;

    [Model] private int Model => size;
    [Spec] public int Size => Model;

    [Ensures("@this.Size == 0")]
    public Bag(bool big)
    {
        if (big)
        {
            items = new int[4];
        }
        Touch();
    }

    [Ensures("@this.Size == 0")]
    public void Touch()
    {
        size = 0;
    }
}
