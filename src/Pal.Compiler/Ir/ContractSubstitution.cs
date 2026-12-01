using System.Collections.Immutable;

namespace Pal.Compiler.Ir;

/// <summary>Instantiate a pure inherited contract without rewriting names or emitted text.</summary>
public sealed class ContractSubstitution(IReadOnlyDictionary<string, IrType> arguments)
{
    private IrType Type(IrType type) => TypeSubstitution.Apply(type, arguments);
    private IrType? OptionalType(IrType? type) => type is null ? null : Type(type);
    private IrExpr? Optional(IrExpr? expression) => expression is null ? null : Expression(expression);
    private ImmutableArray<IrExpr> Expressions(ImmutableArray<IrExpr> expressions) =>
        [.. expressions.Select(Expression)];

    public IrMethod Signature(IrMethod method) => arguments.Count == 0 ? method : method with
    {
        Parameters = [.. method.Parameters.Select(p => p with { Type = Type(p.Type) })],
        ReturnType = Type(method.ReturnType),
        Requires = Expressions(method.Requires),
        Ensures = Expressions(method.Ensures),
        Preserves = Expressions(method.Preserves),
        Throws = [.. method.Throws.Select(t => t with { When = Optional(t.When) })],
    };

    public IrExpr Expression(IrExpr expression)
    {
        var result = expression switch
        {
            IrLiteral or IrNull or IrVar or IrResult or IrRefOf or IrTypeBoundMeasure => expression,
            IrUnary e => e with { Operand = Expression(e.Operand) },
            IrBinary e => e with
            {
                Left = Expression(e.Left),
                Right = Expression(e.Right),
                ValueEquality = e.ValueEquality || e.Op is BinOp.Eq or BinOp.Ne &&
                    (e.Left.Type is IrTypeParamType || e.Right.Type is IrTypeParamType),
            },
            IrConditional e => e with
                { Cond = Expression(e.Cond), Then = Expression(e.Then), Else = Expression(e.Else) },
            IrElement e => e with { Array = Expression(e.Array), Index = Expression(e.Index) },
            IrLength e => e with { Array = Expression(e.Array) },
            IrField e => e with { Receiver = Expression(e.Receiver) },
            IrObserve e => e with { Receiver = Expression(e.Receiver) },
            IrOld e => e with { Operand = Expression(e.Operand) },
            IrLive e => e with { Operand = Expression(e.Operand) },
            IrContents e => e with { Array = Expression(e.Array) },
            IrConvert e => e with { Target = Type(e.Target), Operand = Expression(e.Operand) },
            IrOptionOp e => e with { Operand = Expression(e.Operand) },
            IrSeqOp e => e with { Args = Expressions(e.Args) },
            IrListOp e => e with { Args = Expressions(e.Args) },
            IrQuantifier e => e with
            {
                Binders = [.. e.Binders.Select(b => b with { Type = Type(b.Type) })],
                Body = Expression(e.Body),
            },
            IrSpecOp e => e with
            {
                Args = Expressions(e.Args),
                ParamTypes = [.. e.ParamTypes.Select(OptionalType)],
                TypeArgs = [.. e.TypeArgs.Select(Type)],
                GenericValueArgs = [.. e.GenericValueArgs.Concat(
                    e.ParamTypes.Select((p, i) => (p, i))
                        .Where(pair => pair.p is IrTypeParamType && Type(pair.p) is IrPrim { IsMachineInt: true })
                        .Select(pair => pair.i)).Distinct()],
                MachineValue = e.MachineValue ||
                    e.Type is IrTypeParamType && Type(e.Type) is IrPrim { IsMachineInt: true },
            },
            IrCall e when e.Kind is CalleeKind.Spec or CalleeKind.Lemma => e with
            {
                Args = Expressions(e.Args),
                ParamTypes = [.. e.ParamTypes.Select(OptionalType)],
                TypeArguments = [.. e.TypeArguments.Select(Type)],
                ResultType = OptionalType(e.ResultType),
            },
            IrNew e => e with
            {
                Fields = [.. e.Fields.Select(f => f with
                    { Value = Expression(f.Value), FieldType = OptionalType(f.FieldType) })],
            },
            IrNewException e => e with { Args = Expressions(e.Args) },
            IrCallbackObservation e => e with
            {
                Argument = Expression(e.Argument),
                Snapshot = Expression(e.Snapshot),
                Borrow = e.Borrow with
                {
                    SnapshotType = Type(e.Borrow.SnapshotType),
                    Ownership = Expression(e.Borrow.Ownership),
                    Observation = Expression(e.Borrow.Observation),
                },
            },
            _ => throw new InvalidOperationException($"Not a substitutable pure contract at {expression.Loc}: {expression.GetType().Name}"),
        };
        return result with { Type = OptionalType(expression.Type) };
    }
}
