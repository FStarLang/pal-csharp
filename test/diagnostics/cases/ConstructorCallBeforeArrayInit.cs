// EXPECT: PALCS0001
using PalLang;

public class ConstructorCallBeforeArrayInit
{
    private int[] data;

    [Model]
    private int Value => data.Length;

    [Spec]
    public int Count => Value;

    [Ensures("@this.Count == 1")]
    public ConstructorCallBeforeArrayInit()
    {
        ReadLength();
        data = new int[1];
    }

    [Frac("p")]
    [Ensures("Result == @this.Count")]
    public virtual int ReadLength() => data.Length;
}
