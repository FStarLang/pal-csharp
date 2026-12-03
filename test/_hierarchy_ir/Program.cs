using System.Collections.Immutable;
using Pal.Compiler.Diagnostics;
using Pal.Compiler.Emit;
using Pal.Compiler.Ir;

static void Check(bool condition, string message)
{
    if (!condition) throw new Exception(message);
}

static IrClass Class(string name, ImmutableArray<string> parameters, IrClassType? parent = null) =>
    new(IrLoc.None, name, [], "Model", IrPrim.Int, null, [], [], [])
    {
        TypeParameters = parameters,
        BaseType = parent,
    };

static IrClassType At(string name, params IrType[] arguments) =>
    new(name) { TypeArguments = [.. arguments] };

var t = new IrTypeParamType("T");
var u = new IrTypeParamType("U");
var x = new IrTypeParamType("X");
var y = new IrTypeParamType("Y");
var root = Class("Root", ["T", "U"]);
var middle = Class("Middle", ["T", "U"], At("Root", u, new IrArrayType(t)));
var leaf = Class("Leaf", ["X", "Y"], At("Middle", y, x));
var closed = Class("Closed", [], At("Middle", IrPrim.Int, IrPrim.Bool));
var hierarchy = new IrHierarchy([root, middle, leaf, closed]);

Check(hierarchy.View(IrHierarchy.Self(leaf), "Root") is
    { TypeArguments: [IrTypeParamType { Name: "X" }, IrArrayType { Element: IrTypeParamType { Name: "Y" } }] },
    "Ancestry must compose substitutions without capturing a parent's parameter names");
Check(hierarchy.View(IrHierarchy.Self(closed), "Root") is
    { TypeArguments: [IrPrim { Kind: PrimKind.Bool }, IrArrayType { Element: IrPrim { Kind: PrimKind.Int } }] },
    "A nongeneric leaf must retain its closed base arguments through all ancestors");
Check(hierarchy.View(At("Leaf", IrPrim.Bool, IrPrim.Int), "Root") is
    { TypeArguments: [IrPrim { Kind: PrimKind.Bool }, IrArrayType { Element: IrPrim { Kind: PrimKind.Int } }] },
    "A constructed leaf must instantiate its base, not only substitute declaration parameters");
Check(hierarchy.View(At("Leaf", IrPrim.Bool, IrPrim.Int), "Unrelated") is null,
    "Unrelated classes must not gain hierarchy evidence");

var substitution = new Dictionary<string, IrType> { ["T"] = u, ["U"] = IrPrim.Int };
Check(TypeSubstitution.Apply(t, substitution) == u, "Substitution must be simultaneous, not recursive");
var resource = new IrClassType("Storage", Nullable: true)
{
    Plain = true,
    EqualityStorage = true,
    TypeArguments = [new IrGhostType(new IrUserSpecType("Items", "Items.t", [new IrSpecListType(t)]))],
};
Check(TypeSubstitution.Apply(resource, substitution) is IrClassType
    {
        Plain: true, EqualityStorage: true, Nullable: true,
        TypeArguments: [IrGhostType
        { Inner: IrUserSpecType { Args: [IrSpecListType { Element: IrTypeParamType { Name: "U" } }] } }]
    },
    "Nested specification types must be substituted without dropping representation flags");

var scope = new SpecScope();
scope.BindType("T", IrPrim.Int);
var enumerable = new IrEnumerableType(t, true)
{
    CastTarget = At("Root", t, IrPrim.Bool),
    Capability = new("Count", "Items", "Tag", "TagModel", new IrOptionType(t)),
};
Check(scope.Instantiate(enumerable) is IrEnumerableType
    {
        Element: IrPrim { Kind: PrimKind.Int },
        CastTarget.TypeArguments: [IrPrim { Kind: PrimKind.Int }, _],
        Capability.ScalarType: IrOptionType { Inner: IrPrim { Kind: PrimKind.Int } },
    }, "An enumerable's element, cast target and scalar protocol must agree after substitution");
Check(scope.Instantiate(new IrDelegateType("F")
    { Params = [new IrSpanType(t)], Return = new IrSeqType(t) }) is IrDelegateType
    {
        Params: [IrSpanType { Element: IrPrim { Kind: PrimKind.Int } }],
        Return: IrSeqType { Element: IrPrim { Kind: PrimKind.Int } },
    }, "Callback signatures must substitute both inputs and results");

try
{
    hierarchy.Parent(At("Leaf", IrPrim.Int));
    throw new Exception("Malformed generic arity was silently accepted");
}
catch (ArgumentException) { }

var method = new IrMethod(IrLoc.None, "Closed_Update",
    [new(IrLoc.None, Names.This, IrHierarchy.Self(closed), ParamMode.Value)],
    IrPrim.Void, [], [], null, null)
{
    DeclaringClass = "Closed",
    Overrides = "Middle",
};
var diagnostics = new DiagnosticBag();
var plan = new MethodPlan(method, new SpecEmitter(diagnostics), diagnostics, hierarchy: hierarchy);
Check(plan.Binders.Any(b => b.Contains("Class_Middle.class_Middle__model I32.t bool")),
    "An override's model must use the instantiated base arguments even for a nongeneric leaf");
Check(plan.PreScope.TryGet(Names.This, out var receiver) && receiver.Type is IrClassType
    { Name: "Middle", TypeArguments: [IrPrim { Kind: PrimKind.Int }, IrPrim { Kind: PrimKind.Bool }] },
    "Inherited receiver observations must retain their instantiated base type");

Console.WriteLine("Hierarchy ancestry, substitution, and receiver-model checks passed.");
