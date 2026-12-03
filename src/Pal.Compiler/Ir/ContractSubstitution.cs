using System.Collections.Immutable;

namespace Pal.Compiler.Ir;

/// <summary>Instantiate inherited IR without rewriting emitted text.</summary>
public sealed class ContractSubstitution(IReadOnlyDictionary<string, IrType> arguments)
{
    public Func<IrExpr, IrExpr>? Rewrite { get; init; }
    public IReadOnlyDictionary<string, string> Locals { get; init; } = ImmutableDictionary<string, string>.Empty;
    private string Local(string name) => Locals.TryGetValue(name, out var renamed) ? renamed : name;
    private IrType Type(IrType type) => TypeSubstitution.Apply(type, arguments);
    private IrType? OptionalType(IrType? type) => type is null ? null : Type(type);
    private IrExpr? Optional(IrExpr? expression) => expression is null ? null : Expression(expression);
    private ImmutableArray<IrExpr> Expressions(ImmutableArray<IrExpr> expressions) =>
        expressions.IsDefault ? expressions : [.. expressions.Select(Expression)];
    private IrCallbackBorrow Borrow(IrCallbackBorrow borrow) => borrow with
    {
        SnapshotType = Type(borrow.SnapshotType), Ownership = Expression(borrow.Ownership),
        Observation = Expression(borrow.Observation),
    };
    private IrCallback Callback(IrCallback callback) => callback with
    {
        Region = (IrClassType)Type(callback.Region), View = Type(callback.View), Result = Type(callback.Result),
        Borrow = callback.Borrow is null ? null : Borrow(callback.Borrow),
    };
    private IrEnumerationInstallation Installation(IrEnumerationInstallation installation) => installation with
    {
        Enumerable = (IrEnumerableType)Type(installation.Enumerable),
        Owner = (IrClassType)Type(installation.Owner),
        View = installation.View is null ? null : (IrNamedType)Type(installation.View),
        Items = Expression(installation.Items), Scalar = Expression(installation.Scalar),
        LengthTypeArguments = [.. installation.LengthTypeArguments.Select(Type)],
        ScalarTypeArguments = [.. installation.ScalarTypeArguments.Select(Type)],
        Cursor = installation.Cursor is not { } cursor ? null : cursor with
        {
            Type = (IrNamedType)Type(cursor.Type), Ready = Expression(cursor.Ready),
            Pending = Expression(cursor.Pending), Current = Expression(cursor.Current), Valid = Expression(cursor.Valid),
            Factory = (IrCall)Expression(cursor.Factory), Next = (IrCall)Expression(cursor.Next),
            Value = (IrCall)Expression(cursor.Value), Dispose = (IrCall)Expression(cursor.Dispose),
            Owned = [.. cursor.Owned.Select(o => (o.Field, Local(o.Local), (IrClassType)Type(o.Type)))],
            SpecTypes = cursor.SpecTypes.ToImmutableDictionary(p => Local(p.Key), p => Type(p.Value)),
        },
    };

    public IrMethod Implementation(IrMethod method) => Signature(method) with
    {
        Body = method.Body is null ? null : Statement(method.Body),
        Decreases = Optional(method.Decreases),
        DefaultedTypeParameters = [.. method.DefaultedTypeParameters
            .Select(p => Type(new IrTypeParamType(p))).OfType<IrTypeParamType>().Select(p => p.Name).Distinct()],
    };

    public IrStmt Statement(IrStmt statement) => statement switch
    {
        IrBlock s => s with { Statements = [.. s.Statements.Select(Statement)] },
        IrLocalDecl s => s with
        {
            Name = Local(s.Name), Type = Type(s.Type), Init = Optional(s.Init),
            Owned = [.. s.Owned.Select(o => (o.Field, Local(o.Local), (IrClassType)Type(o.Type)))],
            HeldOwner = s.HeldOwner is null ? null : Local(s.HeldOwner),
        },
        IrAssign s => s with { Target = Expression(s.Target), Value = Expression(s.Value) },
        IrReturn s => s with { Value = Optional(s.Value) },
        IrExprStmt s => s with { Expr = Expression(s.Expr) },
        IrIf s => s with
        {
            Cond = Expression(s.Cond), Then = Statement(s.Then),
            Else = s.Else is null ? null : Statement(s.Else), JoinFacts = Expressions(s.JoinFacts),
        },
        IrWhile s => s with
        {
            Cond = Expression(s.Cond), Invariants = Expressions(s.Invariants),
            Decreases = Optional(s.Decreases), Body = Statement(s.Body),
            Step = [.. s.Step.Select(Statement)],
        },
        IrFor s => s with
        {
            Init = [.. s.Init.Select(Statement)], Cond = Optional(s.Cond),
            Step = [.. s.Step.Select(Statement)], Invariants = Expressions(s.Invariants),
            Decreases = Optional(s.Decreases), Body = Statement(s.Body),
        },
        IrSwitch s => s with
        {
            Scrutinee = (IrLocalDecl)Statement(s.Scrutinee),
            Sections = [.. s.Sections.Select(section => section with
            {
                Labels = Expressions(section.Labels), Statements = [.. section.Statements.Select(Statement)],
            })],
        },
        IrThrow s => s with { Value = Optional(s.Value) },
        IrTry s => s with
        {
            Body = (IrBlock)Statement(s.Body), Invariants = Expressions(s.Invariants),
            Catches = [.. s.Catches.Select(c => c with
            {
                When = Optional(c.When), Body = (IrBlock)Statement(c.Body),
            })],
        },
        IrArrayOp s => s with { Args = Expressions(s.Args) },
        IrGhostStmt s => s with { Prop = Optional(s.Prop) },
        IrBreak or IrContinue => statement,
        _ => throw new InvalidOperationException($"Not a substitutable statement at {statement.Loc}: {statement.GetType().Name}"),
    };

    public IrMethod Signature(IrMethod method) => arguments.Count == 0 && Locals.Count == 0 ? method : method with
    {
        Parameters = [.. method.Parameters.Select(p => p with { Name = Local(p.Name), Type = Type(p.Type) })],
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
            IrLiteral or IrNull or IrResult or IrInlinePulse or IrMethodGroup => expression,
            IrVar e => e with { Name = Local(e.Name) },
            IrRefOf e => e with { Parameter = Local(e.Parameter) },
            IrTypeBoundMeasure e => e with { Counter = Local(e.Counter) },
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
                Binders = [.. e.Binders.Select(b => b with { Name = Local(b.Name), Type = Type(b.Type) })],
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
            IrCall e => e with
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
            IrAlloc e => e with { Record = (IrNew)Expression(e.Record) },
            IrNewArray e => e with
                { Element = Type(e.Element), Length = Expression(e.Length), Source = Optional(e.Source) },
            IrSpanCreate e => e with
            {
                Source = Expression(e.Source), Start = Optional(e.Start), Length = Optional(e.Length),
            },
            IrSpanWrap e => e with { Span = (IrSpanCreate)Expression(e.Span), Ctor = (IrCall)Expression(e.Ctor) },
            IrArraySearch e => e with
            {
                Array = Expression(e.Array), Item = Expression(e.Item),
                Start = Expression(e.Start), Count = Expression(e.Count),
            },
            IrArrayBinarySearch e => e with
            {
                Array = Expression(e.Array), Item = Expression(e.Item), Start = Expression(e.Start),
                Count = Expression(e.Count), Comparer = Expression(e.Comparer),
            },
            IrOrderBy e => e with { Source = Expression(e.Source), KeyType = Type(e.KeyType) },
            IrClassTest e => e with { Source = (IrVar)Expression(e.Source), Target = (IrClassType)Type(e.Target) },
            IrEnumOp e => e with
            {
                Source = Expression(e.Source), Args = Expressions(e.Args),
                Installation = e.Installation is null ? null : Installation(e.Installation),
            },
            IrLambdaRef e => e with
            {
                Captures = Expressions(e.Captures), TypeArguments = [.. e.TypeArguments.Select(Type)],
                Callback = Callback(e.Callback),
            },
            IrRefArg e => e with { Operand = Expression(e.Operand) },
            IrRaise e => e with { Exception = Expression(e.Exception) },
            IrStmtExpr e => e with
            {
                Prelude = [.. e.Prelude.Select(Statement)], Value = Expression(e.Value),
            },
            IrCallbackObservation e => e with
            {
                Argument = Expression(e.Argument),
                Snapshot = Expression(e.Snapshot),
                Borrow = Borrow(e.Borrow),
            },
            _ => throw new InvalidOperationException($"Not a substitutable pure contract at {expression.Loc}: {expression.GetType().Name}"),
        };
        result = result with { Type = OptionalType(expression.Type) };
        return Rewrite is null ? result : Rewrite(result);
    }
}
