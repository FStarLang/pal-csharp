// EXPECT: PALCS0545
// Class parameters are supported; a slot's own higher-rank parameters are not.
using PalLang;

public abstract class Holder
{
    [Model]
    protected abstract SpecInt Contents { get; }

    [Ensures("Pal.Same(Result, value)")]
    public abstract T Identity<T>(T value);
}
