// EXPECT: PALCS0581
using PalLang;

public class ConcreteBase<T>
{
    [Model]
    protected SpecInt Value => 0;
}

public sealed class GenericChild<U> : ConcreteBase<U>
{
    [Model]
    public SpecInt ChildValue => 0;
}
