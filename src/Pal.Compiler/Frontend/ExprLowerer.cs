using System.Collections.Immutable;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Pal.Compiler.Diagnostics;
using Pal.Compiler.Emit;
using Pal.Compiler.Ir;

namespace Pal.Compiler.Frontend;

/// <summary>
/// Lowers bound C# expressions to <see cref="IrExpr"/>.
///
/// <para>
/// The lowering is <em>structure preserving</em> (doc/translation.md §0 rule 2): it
/// neither folds constants, nor reassociates, nor recognises idioms. Every node here
/// maps one C# construct to one IR construct.
/// </para>
/// </summary>
public sealed partial class ExprLowerer(SemanticModel model, WellKnown known, DiagnosticBag diagnostics, bool specPosition)
{
    /// <summary>
    /// True when lowering a specification. In spec position arithmetic is mathematical
    /// (doc/translation.md §6), so no overflow obligations are raised.
    /// </summary>
    public bool SpecPosition { get; } = specPosition;

    internal ImmutableDictionary<string, IrType> GhostArguments { get; set; } =
        ImmutableDictionary<string, IrType>.Empty;

    private static ExpressionSyntax Unbanged(ExpressionSyntax e) => e switch
    {
        PostfixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.SuppressNullableWarningExpression } sn => Unbanged(sn.Operand),
        ParenthesizedExpressionSyntax pe => Unbanged(pe.Expression),
        _ => e,
    };

    private bool ExplicitPlainParameter(ExpressionSyntax expression) =>
        Unbanged(expression) is IdentifierNameSyntax name &&
        model.GetSymbolInfo(name).Symbol is IParameterSymbol parameter &&
        Declarations.Has(parameter, known.PlainAttribute);

    /// <summary>
    /// §3.4. The members of the class being lowered, which a body inside that class names
    /// without a receiver: the fields a <c>[Model]</c> abstraction reads, and the
    /// <c>[Model]</c> member a <c>[Spec]</c> observation reads. Each becomes a simple
    /// binder, which is the same convention R3.4 already uses for a struct's
    /// <c>[Refine]</c>, so the emitter binds them and nothing here needs a receiver.
    /// Empty everywhere else, so an unqualified member reference stays unsupported.
    /// </summary>
    public ImmutableHashSet<string> ClassMembers { get; init; } = [];

    /// <summary>
    /// The instance fields of the class whose method is being lowered (§4.5). Inside that
    /// method — and only there — a field name denotes the field itself rather than a
    /// function of the model, because the method holds the representation between the
    /// opening <c>unfold</c> and the closing <c>fold</c>. Outside, the same name is
    /// PALCS0523: a caller holds the model and nothing else.
    /// </summary>
    public ImmutableHashSet<string> ObjectFields { get; init; } = [];

    /// <summary>
    /// R27.23. The receiver's fields an <c>[Open]</c> method's contract may name as
    /// <c>@this.f</c>: such a method holds the fields, not the model.
    /// </summary>
    public ImmutableHashSet<string> OpenFields { get; init; } = [];

    /// <summary>
    /// R10.2. The type a name was *declared* at, which for a nullable reference is not the
    /// type the expression has: C#'s flow analysis narrows `t` to non-null inside the
    /// `else` of a null test, and rightly so. The encoding cannot follow it there — the
    /// reference is an `option` for its whole life, and what the test bought is the
    /// contents of R10.7's window, not a different type. So a name is typed by its
    /// declaration and nothing else.
    /// </summary>
    /// <summary>
    /// R17.5. Set while lowering the array underneath an implicit borrow, so that the same
    /// syntax — whose converted type is still a span — is not borrowed a second time.
    /// </summary>
    private bool _inImplicitBorrow;

    /// <summary>R27.42. In an iterator method's body, the local holding what it has yielded.</summary>
    public string? IteratorTrace { get; set; }

    /// <summary>R24.8. Makes <paramref name="symbol"/> denote <paramref name="value"/>.</summary>
    public void Alias(ISymbol symbol, IrExpr value) => _patternBindings[symbol] = value;
    public void ReleaseAlias(ISymbol symbol) => _patternBindings.Remove(symbol);

    private readonly Dictionary<ISymbol, Func<IrExpr>> _lazyAliases = new(SymbolEqualityComparer.Default);

    /// <summary>
    /// R33.5. Makes <paramref name="symbol"/> denote what <paramref name="value"/> lowers to
    /// where the name is used: the expression may mention locals declared after the symbol.
    /// </summary>
    public void LazyAlias(ISymbol symbol, Func<IrExpr> value) => _lazyAliases[symbol] = value;

    /// <summary>
    /// R24.9. A call of a <c>ref</c>-returning method of this program whose body is a
    /// sequence of single-variable local declarations followed by <c>return ref e;</c> is
    /// <c>e</c>, with each local and each parameter replaced by what it was bound to. Each
    /// argument must be a name or a constant, or a field of one (R30.8), or an array element
    /// at such an index (R30.15), so substituting it is evaluating it.
    /// </summary>
    private IrExpr? InlineRef(InvocationExpressionSyntax node, IMethodSymbol method,
        IReadOnlyList<ArgumentSyntax> args, IrLoc loc)
    {
        // R33.3. `Debug.Assert` statements among the locals are skipped, and the method may
        // end in `if (c) return ref a[i]; else return ref a[j];` into the one array `a`,
        // which is `a[c ? i : j]`.
        bool IsAssert(StatementSyntax st) =>
            st is ExpressionStatementSyntax { Expression: InvocationExpressionSyntax call } &&
            model.GetSymbolInfo(call).Symbol is IMethodSymbol { Name: "Assert", ContainingType: { } at } &&
            at.ToDisplayString() == "System.Diagnostics.Debug";
        static RefExpressionSyntax? ReturnedRef(StatementSyntax? st) => st switch
        {
            ReturnStatementSyntax { Expression: RefExpressionSyntax r } => r,
            BlockSyntax { Statements: [ReturnStatementSyntax { Expression: RefExpressionSyntax r }] } => r,
            _ => null,
        };
        static bool SameArray(RefExpressionSyntax? x, RefExpressionSyntax? y) =>
            x?.Expression is ElementAccessExpressionSyntax { Expression: IdentifierNameSyntax xa, ArgumentList.Arguments.Count: 1 } &&
            y?.Expression is ElementAccessExpressionSyntax { Expression: IdentifierNameSyntax ya, ArgumentList.Arguments.Count: 1 } &&
            xa.Identifier.ValueText == ya.Identifier.ValueText;
        static bool PureArgument(ExpressionSyntax e) => e is IdentifierNameSyntax or LiteralExpressionSyntax ||
            e is MemberAccessExpressionSyntax { Expression: IdentifierNameSyntax, Name: IdentifierNameSyntax };

        SyntaxList<StatementSyntax> body = default;
        RefExpressionSyntax? result = null;
        IfStatementSyntax? choice = null;
        if (method.DeclaringSyntaxReferences is [var reference] &&
            reference.GetSyntax() is MethodDeclarationSyntax { Body.Statements: var stmts } decl &&
            decl.SyntaxTree == model.SyntaxTree && stmts.Count > 0)
        {
            body = stmts;
            result = ReturnedRef(stmts[^1]);
            if (result is null && stmts[^1] is IfStatementSyntax { Else: { } els } ite &&
                ReturnedRef(ite.Statement) is { } r1 && ReturnedRef(els.Statement) is { } r2 && SameArray(r1, r2))
                (choice, result) = (ite, r1);
        }
        if (result is null ||
            !body.Take(body.Count - 1).All(st => IsAssert(st) || st is LocalDeclarationStatementSyntax
                { IsConst: false, Declaration.Variables: [{ Initializer: { Value: not RefExpressionSyntax } }] }) ||
            (!method.IsStatic && node.Expression is not (IdentifierNameSyntax or
                MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax })) ||
            !args.All(a => a.RefKindKeyword.IsKind(SyntaxKind.None) && (FieldPath(a.Expression) || PureArgument(a.Expression))))
        {
            diagnostics.Unsupported(loc, $"A call to the `ref`-returning `{method.Name}`",
                "Only a method of locals and `return ref e;`, called on `this` with names or " +
                "constants for arguments, is inlined (doc/translation.md R24.9, R33.3).");
            return new IrLiteral(loc, null);
        }
        var bound = new List<ISymbol>();
        for (var k = 0; k < method.Parameters.Length && k < args.Count; k++)
        {
            Alias(method.Parameters[k], Lower(args[k].Expression));
            bound.Add(method.Parameters[k]);
        }
        foreach (var st in body.Take(body.Count - 1).OfType<LocalDeclarationStatementSyntax>())
        {
            var v = st.Declaration.Variables[0];
            if (model.GetDeclaredSymbol(v) is not { } local) return Unsupported(node, loc);
            var value = Lower(v.Initializer!.Value);
            if (known.MapType((local as ILocalSymbol)?.Type) is { } t) value = ToDeclared(value, t);
            Alias(local, value);
            bound.Add(local);
        }
        var inlined = Lower(result.Expression);
        if (choice is not null && inlined is IrElement first &&
            Lower(ReturnedRef(choice.Else!.Statement)!.Expression) is IrElement second)
            inlined = first with
            {
                Index = new IrConditional(loc, Lower(choice.Condition), first.Index, second.Index) { Type = IrPrim.Int },
            };
        foreach (var b in bound) _patternBindings.Remove(b);
        return inlined;
    }

    /// <summary>
    /// R30.9. The image of <c>(C)e</c>'s target when both <c>C</c> and <c>e</c>'s type are
    /// reference types bound by R21.5 and C# converts one to the other by reference.
    /// </summary>
    private IrType? BoundReferenceCast(CastExpressionSyntax c)
    {
        if (model.GetTypeInfo(c.Type).Type is not { IsReferenceType: true } to ||
            model.GetTypeInfo(c.Expression).Type is not { IsReferenceType: true } from ||
            known.Binding(to) is null || known.Binding(from) is null ||
            model.GetConversion(c) is not { IsReference: true } and not { IsIdentity: true })
            return null;
        return known.MapType(to.WithNullableAnnotation(NullableAnnotation.NotAnnotated)) is { } t and not IrOptionType ? t : null;
    }

    /// <summary>
    /// R24.9, R30.8. A name, a constant, or a field of one (<c>entry.HashCode</c>): reading
    /// it has no effect, so substituting it where the parameter was is evaluating it.
    /// R30.15. So is an element of an array named by one, at an index that is one
    /// (<c>entries[i].hashCode</c>): the read is proved in bounds, so it cannot throw either.
    /// </summary>
    private bool FieldPath(ExpressionSyntax e) => e switch
    {
        IdentifierNameSyntax or LiteralExpressionSyntax or ThisExpressionSyntax => true,
        MemberAccessExpressionSyntax { RawKind: (int)SyntaxKind.SimpleMemberAccessExpression } m =>
            model.GetSymbolInfo(m).Symbol is IFieldSymbol && FieldPath(m.Expression),
        ElementAccessExpressionSyntax { ArgumentList.Arguments: [{ RefKindKeyword.RawKind: (int)SyntaxKind.None } index] } el =>
            model.GetTypeInfo(el.Expression).Type is IArrayTypeSymbol && FieldPath(el.Expression) && FieldPath(index.Expression),
        _ => false,
    };

    /// <summary>
    /// R27.46. An argument at an <c>[Exactly(typeof(C))]</c> parameter is an expression whose
    /// static type is <c>C</c> and which is not null: by R27.1 such a value's dynamic type is
    /// <c>C</c>, which is the parameter's precondition.
    /// </summary>
    private bool ExactArgument(ExpressionSyntax node, TypeInfo info, IrLoc loc)
    {
        if (node.Parent is not ArgumentSyntax arg ||
            model.GetOperation(arg) is not Microsoft.CodeAnalysis.Operations.IArgumentOperation { Parameter: { } p } ||
            !Declarations.Has(p, known.ExactlyAttribute) ||
            FrontendPass.ExactParameter(p, model.Compilation, known) is not { } exact)
            return false;
        var flow = info.Nullability.FlowState;
        // An `[Exactly]` parameter of the same class is an object of it, and not null.
        if (model.GetSymbolInfo(node).Symbol is IParameterSymbol forwarded &&
            FrontendPass.ExactParameter(forwarded, model.Compilation, known) is { } forwardedClass &&
            SymbolEqualityComparer.Default.Equals(forwardedClass, exact))
            return true;
        if (info.Type is { } t && SymbolEqualityComparer.Default.Equals(
                t.WithNullableAnnotation(NullableAnnotation.NotAnnotated),
                exact.WithNullableAnnotation(NullableAnnotation.NotAnnotated)) &&
            (flow == NullableFlowState.NotNull || t.NullableAnnotation != NullableAnnotation.Annotated))
            return true;
        if (SpecPosition) return true;
        diagnostics.Error("PALCS0713", loc,
            $"The argument `{node}` at `[Exactly]` parameter `{p.Name}` is not a non-null " +
            $"`{exact}`: its static type is `{info.Type}` (doc/translation.md R27.46).");
        return true;
    }

    private IrType? Declared(ExpressionSyntax node)
    {
        if (node is not IdentifierNameSyntax and not MemberAccessExpressionSyntax) return null;
        if (OwnerViewSource(node) is { } ownerView) return BorrowedOwners.Reference(ownerView);
        var symbol = model.GetSymbolInfo(node).Symbol;
        if (symbol is ILocalSymbol heldLocal && _held.TryGetValue(heldLocal, out var held))
            return held.StructType;
        if (symbol is IParameterSymbol ep &&
            (CastParameters.TryGetValue(ep.Name, out var castType)
                ? castType : EnumerableCasts.ParameterType(ep, known)) is { } enumerableCast)
            return enumerableCast;
        // R21.6. A pattern variable is the value it was bound to, at that value's type:
        // `var` declares it nullable whatever it matched.
        if (symbol is ILocalSymbol or IParameterSymbol or IFieldSymbol && _patternBindings.TryGetValue(symbol, out var bound)) return bound.Type;
        if (symbol is ILocalSymbol && _lazyAliases.TryGetValue(symbol, out var lazy)) return lazy().Type;
        var declared = symbol switch
        {
            ILocalSymbol l => l.Type,
            IParameterSymbol p => FrontendPass.ExactParameter(p, model.Compilation, known) ?? p.Type,
            IFieldSymbol f => f.Type,
            _ => null,
        };
        return declared is null ? null : known.MapType(declared);
    }

    /// <summary>
    /// R32.14. Locals that hold <c>this as V</c> for a view <c>V</c>, in a member of <c>V</c>'s
    /// base verified at its exact type (R27.1): always <c>null</c>.
    /// </summary>
    private readonly HashSet<ISymbol> _absentViews = new(SymbolEqualityComparer.Default);

    /// <summary>
    /// R32.14. Whether <paramref name="local"/>, declared as <c>V? x = this as V;</c> and never
    /// written, is such a local; it is recorded if so. <c>this</c> is a <c>B</c> exactly, never
    /// a view, outside a view's own members and replicas.
    /// </summary>
    public bool AbsentView(ISymbol local, ExpressionSyntax init)
    {
        if (Borrow is not null || Unparenthesized(init) is not BinaryExpressionSyntax { RawKind: (int)SyntaxKind.AsExpression } a ||
            Unparenthesized(a.Left) is not ThisExpressionSyntax ||
            model.GetTypeInfo(a.Right).Type is not INamedTypeSymbol v || Borrowing.ViewBase(v, known) is not { } vb ||
            model.GetTypeInfo(a.Left).Type is not INamedTypeSymbol self ||
            !SymbolEqualityComparer.Default.Equals(self.OriginalDefinition, vb.OriginalDefinition))
            return false;
        _absentViews.Add(local);
        return true;
    }

    /// <summary>R32.14. For <c>x == null</c> or <c>x != null</c> on an absent view local, <c>true</c> (it is null).</summary>
    private bool? AbsentViewTest(BinaryExpressionSyntax b)
    {
        bool Absent(ExpressionSyntax e) => model.GetSymbolInfo(Unparenthesized(e)).Symbol is ILocalSymbol l && _absentViews.Contains(l);
        bool Null(ExpressionSyntax e) => Unparenthesized(e).IsKind(SyntaxKind.NullLiteralExpression);
        return Absent(b.Left) && Null(b.Right) || Null(b.Left) && Absent(b.Right) ? true : null;
    }

    private ITypeSymbol? BorrowedIdentity(ExpressionSyntax node, TypeInfo info)
    {
        ITypeSymbol? Borrowed(ExpressionSyntax e) =>
            model.GetTypeInfo(e).Type is { } t && Borrowing.IsBorrowingClass(t, known) ? t : null;
        return node switch
        {
            BinaryExpressionSyntax b when b.Kind() is SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression
                or SyntaxKind.CoalesceExpression
                => Borrowed(b.Left) ?? Borrowed(b.Right),
            IsPatternExpressionSyntax p => Borrowed(p.Expression),
            ConditionalAccessExpressionSyntax c => Borrowed(c.Expression),
            LiteralExpressionSyntax l when l.IsKind(SyntaxKind.NullLiteralExpression) &&
                info.ConvertedType is { } ct && Borrowing.IsBorrowingClass(ct, known) => ct,
            _ => null,
        };
    }

    internal static ExpressionSyntax Unparenthesized(ExpressionSyntax e)
    {
        while (e is ParenthesizedExpressionSyntax p) e = p.Expression;
        return e;
    }

    /// <summary>R29.4. What C# converted to <c>object</c>, when the conversion is not translated.</summary>
    public static IrExpr Unboxed(IrExpr e) =>
        e is IrSpecOp { Args: [var inner] } op &&
        (op.IsObjectBox || op.Function == WellKnown.BoxFunction) ? inner : e;

    /// <summary>R29.4. <c>Obj.box v</c>, at <c>v</c>'s machine type.</summary>
    private static IrExpr Box(IrLoc loc, IrExpr value)
    {
        var function = value.Type switch
        {
            IrUserSpecType s => s.BoxFunction,
            IrOptionType { Inner: IrUserSpecType s } => s.OptionalBoxFunction,
            _ => null,
        };
        return new IrSpecOp(loc, function ?? WellKnown.BoxFunction, [value])
        { Type = WellKnown.Obj, MachineArgs = true, IsObjectBox = true };
    }

    /// <summary>
    /// R29.4. An <c>object</c> is held, returned and passed on. Comparing one, testing it
    /// for null, or converting it back observes what the model leaves abstract.
    /// </summary>
    private string? ObservedObject(ExpressionSyntax node, TypeInfo info)
    {
        bool IsObj(ExpressionSyntax e) => WellKnown.IsObj(Declared(e) ?? known.MapType(model.GetTypeInfo(e).Type));
        return node switch
        {
            BinaryExpressionSyntax b when b.Kind() is SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression
                    or SyntaxKind.CoalesceExpression && (IsObj(b.Left) || IsObj(b.Right))
                => "compares an `object`",
            // R35.7. `o is T` against a type parameter or a pair is `is_a`.
            BinaryExpressionSyntax b when b.IsKind(SyntaxKind.IsExpression) && IsObj(b.Left) &&
                                          TypeTests.Target(known, model.GetTypeInfo(b.Right).Type) is not null
                => null,
            BinaryExpressionSyntax b when b.Kind() is SyntaxKind.AsExpression or SyntaxKind.IsExpression && IsObj(b.Left)
                => "tests the type of an `object`",
            IsPatternExpressionSyntax p when IsObj(p.Expression) && !ObjectPattern(p.Pattern) => "matches an `object`",
            ConditionalAccessExpressionSyntax c when IsObj(c.Expression) => "tests an `object` for null",
            CastExpressionSyntax c when IsObj(c.Expression) && !WellKnown.IsObj(known.MapType(info.Type)) &&
                                        (SpecPosition || TypeTests.Target(known, info.Type) is null)
                => "converts an `object` back",
            _ => null,
        };
    }

    /// <summary>
    /// R35.7. A pattern an <c>object</c> may be matched against: <c>null</c>, a type
    /// parameter or a pair (with or without a variable), and <c>not</c> of one.
    /// </summary>
    private bool ObjectPattern(PatternSyntax pattern) => pattern switch
    {
        ParenthesizedPatternSyntax pp => ObjectPattern(pp.Pattern),
        UnaryPatternSyntax u when u.OperatorToken.IsKind(SyntaxKind.NotKeyword) => ObjectPattern(u.Pattern),
        ConstantPatternSyntax c when c.Expression.IsKind(SyntaxKind.NullLiteralExpression) => true,
        ConstantPatternSyntax c => model.GetSymbolInfo(c.Expression).Symbol is ITypeSymbol ct &&
                                   TypeTests.Target(known, ct) is not null,
        TypePatternSyntax t => TypeTests.Target(known, model.GetTypeInfo(t.Type).Type) is not null,
        DeclarationPatternSyntax { Designation: SingleVariableDesignationSyntax or DiscardDesignationSyntax } d =>
            TypeTests.Target(known, model.GetTypeInfo(d.Type).Type) is not null,
        _ => false,
    };

    /// <summary>
    /// R35.7. <c>(T)o</c> on an <c>object</c>, at a type parameter or a pair: the value
    /// <c>o</c> boxes when <c>o is T</c>. A null <c>o</c> is <c>default(T)</c> when that is
    /// null (a reference or nullable <c>T</c>) and throws <c>NullReferenceException</c>
    /// otherwise; any other <c>o</c> throws <c>InvalidCastException</c>.
    /// </summary>
    private IrExpr Unboxing(CastExpressionSyntax c, IrType target, IrLoc loc)
    {
        var type = model.GetTypeInfo(c.Type).Type!;
        IrStmt Throw(string exn) => new IrThrow(loc, LibraryException(loc, exn));
        if (DefaultValue(type, loc) is not { } dflt || !type.IsValueType && type is not ITypeParameterSymbol)
            return Unsupported(c, loc);
        var prelude = ImmutableArray.CreateBuilder<IrStmt>();
        var o = PatternSubject(c.Expression, prelude).Value!;
        // R35.12. The cast's failures are a guard before it, and its value a pure
        // conditional, so what a caller knows of the value survives the `let` that binds it.
        IrStmt onNull = type.IsValueType
            ? Throw("System.NullReferenceException")
            : new IrIf(loc, new IrUnary(loc, UnOp.Not, Sorted.IsNull(loc, dflt)) { Type = IrPrim.Bool },
                Throw("System.NullReferenceException"), null);
        prelude.Add(new IrIf(loc, new IrUnary(loc, UnOp.Not, TypeTests.IsA(loc, target, o)) { Type = IrPrim.Bool },
            new IrIf(loc, Sorted.IsNull(loc, o), onNull, Throw("System.InvalidCastException")), null));
        var result = TypeTests.UnboxOr(loc, target, o, dflt);
        return WithPrelude(loc, prelude, result);
    }

    /// <summary>
    /// R29.4. C# types the operands of the predefined reference <c>==</c> as <c>object</c>;
    /// that is the operator's signature, not a conversion of the operand.
    /// The same is true of a whole specification, which the binding shim (SpecBinder)
    /// returns as an <c>object</c>.
    /// </summary>
    private bool ReferenceEqualityOperand(ExpressionSyntax node)
    {
        SyntaxNode? parent = node.Parent;
        while (parent is ParenthesizedExpressionSyntax) parent = parent.Parent;
        return parent is BinaryExpressionSyntax b && b.Kind() is SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression ||
               SpecPosition && parent is ReturnStatementSyntax ||
               RegionIntrinsicOperand(parent);
    }

    /// <summary>
    /// R27.7. The region intrinsics (`Pal.Tree`, `Pal.Unshared`, ...) take any reference as
    /// <c>object</c> so that one signature serves every <c>[Region]</c> class; the argument is
    /// the region pointer itself, never a boxing, in a contract and in a ghost statement alike.
    /// </summary>
    private bool RegionIntrinsicOperand(SyntaxNode? parent) =>
        parent is ArgumentSyntax { Parent.Parent: InvocationExpressionSyntax inv } &&
        model.GetSymbolInfo(inv).Symbol is IMethodSymbol { ContainingType.Name: "Pal" } m &&
        m.ContainingType.ContainingNamespace?.Name == "PalLang" &&
        m.Name is nameof(PalLang.Pal.Tree) or nameof(PalLang.Pal.WellFormed) or nameof(PalLang.Pal.InRegion)
            or nameof(PalLang.Pal.Unshared) or nameof(PalLang.Pal.Reshaped);

    private IrExpr Refused(string id, IrLoc loc, string message)
    {
        diagnostics.Error(id, loc, message);
        return new IrLiteral(loc, null);
    }

    public IrExpr Lower(ExpressionSyntax node)
    {
        var loc = Locations.From(node);
        var info = model.GetTypeInfo(node);
        var atExact = ExactArgument(node, info, loc);
        // R10.2. `null` has no type of its own; what it denotes is fixed by the context,
        // and that is the only thing that says *which* class's `None` this is.
        var type = (MemberResult(node, info) ? WellKnown.Obj : Declared(node) ?? known.MapType(info.Type))
            ?? (node.IsKind(SyntaxKind.NullLiteralExpression) ? known.MapType(info.ConvertedType) : null);

        // R20.3. A method group converted to a delegate is a value of an opaque type. The
        // method is not called and nothing about it is translated.
        if (info.ConvertedType is { TypeKind: TypeKind.Delegate } &&
            node is IdentifierNameSyntax or MemberAccessExpressionSyntax &&
            model.GetSymbolInfo(node).Symbol is IMethodSymbol group)
        {
            // R26.1. A callable delegate is a function the model can apply, and a method
            // group is not translated as one.
            if (known.MapType(info.ConvertedType) is IrDelegateType { Callable: true })
            {
                diagnostics.Error("PALCS0685", loc,
                    $"The method group `{node}` is converted to `{info.ConvertedType}`, a delegate " +
                    "verified code calls. Such a delegate is a parameter of the code being " +
                    "verified, never created by it (doc/translation.md R26.1).");
                return new IrLiteral(loc, null);
            }
            return new IrMethodGroup(loc, $"{group.ContainingType.Name}.{group.Name}")
            { Type = known.MapType(info.ConvertedType) };
        }

        // R26.7. A `null` comparer, which every BCL sort and search replaces by the default.
        if (node.IsKind(SyntaxKind.NullLiteralExpression) &&
            type is IrUserSpecType { FStar: Sorted.ComparerType } nullCmp)
            return new IrSpecOp(loc, "Pulse.Lib.CSharp.Comparer.null_comparer", [])
                { TypeArgs = nullCmp.Args, Type = nullCmp };

        // R32.14. `x == null` / `x != null` on a local holding `this as V` in a member of
        // `V`'s base: decided, as the `as` was.
        if (node is BinaryExpressionSyntax { RawKind: (int)SyntaxKind.EqualsExpression or (int)SyntaxKind.NotEqualsExpression } absentTest &&
            AbsentViewTest(absentTest) is { } absentIsNull)
            return absentTest.IsKind(SyntaxKind.EqualsExpression) == absentIsNull ? True(loc) : False(loc);

        // R29.3. A borrowing class is its record: whether a reference to one is null, or
        // is the same as another, is not in the model.
        if (BorrowedIdentity(node, info) is { } observed)
            return Refused("PALCS0736", loc,
                $"`{node}` observes the identity or nullness of a `{observed.Name}`, a class that " +
                "borrows and is translated as the record of its fields; neither is in that model " +
                "(doc/translation.md R29.3).");

        if (ObservedObject(node, info) is { } what)
            return Refused("PALCS0737", loc,
                $"`{node}` {what}. An `object` (or enumerator interface) value is translated as " +
                "an abstract box: it may be returned and passed on, and nothing else (doc/translation.md R29.4).");

        // R35.7. The null `object`.
        if (node is LiteralExpressionSyntax nl && nl.IsKind(SyntaxKind.NullLiteralExpression) && !ReferenceEqualityOperand(nl) &&
            known.MapType(info.ConvertedType) is { } nullObj && WellKnown.IsObj(nullObj))
            return TypeTests.Null(loc, nullObj);

        IrExpr result = node switch
        {
            // R17.5. The implicit `T[]` -> `Span<T>` conversion is a *borrow*, so it is
            // matched before anything else: what follows would otherwise lower the array
            // as an array and leave the conversion to disappear silently.
            _ when !_inImplicitBorrow && info.Type is IArrayTypeSymbol { Rank: 1 } &&
                   known.IsAnySpan(info.ConvertedType)
                => LowerImplicitBorrow(node, loc),
            ParenthesizedExpressionSyntax p => Lower(p.Expression),
            // R29.3b. `cache ??= new View(this)` is the view it would return.
            AssignmentExpressionSyntax fill when Borrowing.IsViewCacheFill(fill, model, known)
                => Lower(fill.Right),
            AssignmentExpressionSyntax cache when cache.IsKind(SyntaxKind.CoalesceAssignmentExpression) &&
                model.GetSymbolInfo(cache.Left).Symbol is IFieldSymbol { Type: var ct } &&
                Borrowing.IsBorrowingClass(ct, known)
                => Refused("PALCS0735", loc,
                    $"`{cache}` fills a cache of the view `{ct.Name}`, which is in no representation " +
                    "(doc/translation.md R29.3b). Such a fill is translated as the view it yields only " +
                    "when it is `f ??= new V(this)` and every write of `f` is a fill of that form."),
            // R24.15. `typeof(T)` is the opaque handle of R24.13's `type_of`, when `System.Type`
            // has a binding (the hashing harness's) to ask it questions with.
            TypeOfExpressionSyntax typeOf when known.MapType(model.GetTypeInfo(typeOf.Type).Type) is { } denoted &&
                                          known.MapType(info.Type) is { } typeHandle
                => new IrSpecOp(loc, "Pulse.Lib.CSharp.Equality.type_of", [])
                    { TypeArgs = [denoted], ImplicitArguments = 1, Type = typeHandle is IrOptionType { Inner: var h } ? h : typeHandle, MachineArgs = true },
            // R10.5. `e!` is C#'s null-forgiving operator: it changes what the *C#*
            // compiler's flow analysis believes and nothing else. It is how a model
            // expression says that reading through a nullable reference is deliberate —
            // a null one denotes the empty structure — so it is transparent here, exactly
            // as parentheses are.
            PostfixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.SuppressNullableWarningExpression } sn
                => SuppressNull(sn, info),
            // R13.3. An increment in expression position both produces a value and
            // performs a write. Postfix yields the value from *before* the write, prefix
            // from after; that one-word difference is the whole of the distinction.
            PostfixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.PostIncrementExpression } pi
                => Step(pi.Operand, BinOp.Add, before: true, loc),
            PostfixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.PostDecrementExpression } pd
                => Step(pd.Operand, BinOp.Sub, before: true, loc),
            // `default` and `default(T)` are the same expression; both must be matched
            // before the general literal case, which would otherwise see a token with
            // no value and produce a nonsense constant.
            DefaultExpressionSyntax => Default(node, loc),
            LiteralExpressionSyntax l when l.IsKind(SyntaxKind.DefaultLiteralExpression) =>
                Default(node, loc),
            LiteralExpressionSyntax l => LowerLiteral(l, loc),
            // R26.8. A pair is built by F*'s constructor; its components keep their types.
            TupleExpressionSyntax t when t.Arguments.Count == 2 &&
                known.MapType(info.ConvertedType ?? info.Type) is IrUserSpecType { FStar: WellKnown.TupleType } pair =>
                Pair(loc, pair, t.Arguments[0].Expression, t.Arguments[1].Expression),
            ThisExpressionSyntax when model.GetEnclosingSymbol(node.SpanStart)?.ContainingType is { } rself &&
                                      known.IsPlainLike(rself) => RegionThis(loc, rself),
            ThisExpressionSyntax => Borrow is not null ? SelfExpr(loc) : new IrVar(loc, Names.This),
            BaseExpressionSyntax when model.GetEnclosingSymbol(node.SpanStart)?.ContainingType is { } baseSelf &&
                                      known.HasModel(baseSelf) =>
                new IrVar(loc, Names.This),
            // R23.13. The empty collection expression at a one-dimensional array type is
            // `Array.Empty<T>()` (R23.1).
            CollectionExpressionSyntax { Elements.Count: 0 } ce when !SpecPosition &&
                model.GetTypeInfo(ce).ConvertedType is IArrayTypeSymbol { Rank: 1 } emptyArray &&
                known.MapType(emptyArray) is IrArrayType emptyType =>
                new IrNewArray(loc, emptyType.Element, new IrLiteral(loc, 0) { Type = IrPrim.Int }) { Type = emptyType },
            IdentifierNameSyntax id => LowerIdentifier(id, loc),
            // R27.43. `out var x`: the local, declared ahead of the statement.
            DeclarationExpressionSyntax { Designation: SingleVariableDesignationSyntax dv }
                when node.Parent is ArgumentSyntax { RefKindKeyword.RawKind: (int)SyntaxKind.OutKeyword } &&
                     model.GetDeclaredSymbol(dv) is ILocalSymbol dl =>
                new IrVar(loc, dv.Identifier.ValueText) { Type = known.MapType(dl.Type) },
            MemberAccessExpressionSyntax m => LowerMemberAccess(m, loc),
            ElementAccessExpressionSyntax e => LowerElementAccess(e, loc),
            // R24.8. `ref e` denotes the location `e`; where it is accepted at all, the
            // location is the lvalue `e` itself.
            RefExpressionSyntax r => Lower(r.Expression),
            BinaryExpressionSyntax b when b.IsKind(SyntaxKind.AsExpression) => LowerAs(b, loc),
            BinaryExpressionSyntax b when b.IsKind(SyntaxKind.IsExpression) => LowerIsType(b, loc),
            BinaryExpressionSyntax b => LowerBinary(b, loc),
            PrefixUnaryExpressionSyntax u => LowerPrefixUnary(u, loc),
            AssignmentExpressionSyntax a when !SpecPosition && a.IsKind(SyntaxKind.SimpleAssignmentExpression) &&
                                              a.Left is IdentifierNameSyntax &&
                                              model.GetSymbolInfo(a.Left).Symbol is ILocalSymbol =>
                LowerAssignmentValue(a, loc),
            ConditionalExpressionSyntax c => LowerChoice(c, loc),
            ConditionalAccessExpressionSyntax ca => LowerConditionalAccess(ca, loc),
            // R30.14. `a?.Length` at an array: the bound array's length.
            MemberBindingExpressionSyntax mb when _bound is { } abound && mb.Name.Identifier.ValueText == "Length" &&
                                                  model.GetTypeInfo(BoundSyntax!).Type is IArrayTypeSymbol =>
                new IrLength(loc, abound),
            MemberBindingExpressionSyntax mb when _bound is { } bound &&
                                                  known.SpecTypeName(model.GetTypeInfo(BoundSyntax!).Type) is not null =>
                SpecMember(model.GetSymbolInfo(mb).Symbol, [bound], mb, loc),
            // R27.29. `x?.F` on a region pointer, in statement position: `F` of the bound pointer.
            MemberBindingExpressionSyntax mb when _bound is { } rbound &&
                                                  known.IsRegionClass(model.GetTypeInfo(BoundSyntax!).Type) &&
                                                  model.GetSymbolInfo(mb).Symbol is IFieldSymbol or IPropertySymbol =>
                new IrField(loc, rbound, mb.Name.Identifier.ValueText),
            // R20.9. `(int)E.Member` is the number C# folds it to: an enum is not a type
            // the translation models, but each of its constants is an integer literal.
            CastExpressionSyntax c when model.GetTypeInfo(c.Expression).Type is { TypeKind: TypeKind.Enum } &&
                                        model.GetConstantValue(c) is { HasValue: true, Value: { } folded } =>
                new IrLiteral(loc, folded),
            CastExpressionSyntax c when ScaledInt(c) is { } scaled =>
                new IrSpecOp(loc, "Pulse.Lib.CSharp.Scale.scale_unit",
                    [Lower(scaled.Value), new IrLiteral(loc, BitConverter.DoubleToInt64Bits(scaled.Factor))
                        { Type = new IrPrim(PrimKind.Long) }]) { Type = IrPrim.Int },
            // R26.7. `(IComparer<T>?)null` is the null comparer, as the uncast literal is.
            CastExpressionSyntax c when c.Expression.IsKind(SyntaxKind.NullLiteralExpression) &&
                                        known.MapType(model.GetTypeInfo(c.Type).Type) is IrUserSpecType { FStar: Sorted.ComparerType } castCmp =>
                new IrSpecOp(loc, "Pulse.Lib.CSharp.Comparer.null_comparer", []) { TypeArgs = castCmp.Args, Type = castCmp },
            // R30.19. `(IEqualityComparer<T>?)null`, a null cast to a nullable type, is that
            // type's `None`, as the uncast literal at it is.
            CastExpressionSyntax c when c.Expression.IsKind(SyntaxKind.NullLiteralExpression) &&
                                        known.MapType(model.GetTypeInfo(c.Type).Type) is IrOptionType castOption =>
                new IrNull(loc) { Type = castOption },
            // R30.9. A reference conversion between two library types bound by R21.5
            // (`(IEqualityComparer<T>)c`) is the bound value itself, not null.
            CastExpressionSyntax c when BoundReferenceCast(c) is { } bt =>
                Lower(c.Expression) is var castee && castee.Type is IrOptionType
                    ? new IrOptionOp(loc, OptionOpKind.Value, castee) { Type = bt }
                    : castee with { Type = bt },
            CastExpressionSyntax c when
                model.GetOperation(c) is Microsoft.CodeAnalysis.Operations.IConversionOperation { IsChecked: true } &&
                known.MapType(model.GetTypeInfo(c.Expression).Type) is IrPrim { IsMachineInt: true } castFrom &&
                known.MapType(model.GetTypeInfo(c.Type).Type) is IrPrim { IsMachineInt: true } castTo &&
                !Types.RangeFits(castFrom.Kind, castTo.Kind) =>
                Refused("PALCS0001", loc,
                    "A checked numeric conversion that can overflow is not translated. " +
                    "Its OverflowException must not be replaced by an unchecked truncation."),
            CastExpressionSyntax c when !SpecPosition &&
                                        WellKnown.IsObj(Declared(c.Expression) ?? known.MapType(model.GetTypeInfo(c.Expression).Type)) &&
                                        TypeTests.Target(known, model.GetTypeInfo(c.Type).Type) is { } unboxTo =>
                Unboxing(c, unboxTo, loc),
            CastExpressionSyntax c when known.MapType(model.GetTypeInfo(c.Type).Type) is { } t =>
                new IrConvert(loc, t, Lower(c.Expression)),
            InvocationExpressionSyntax i => LowerInvocation(i, loc),
            // R22.27. `checked(e)` throws on overflow where `e` would wrap. Without
            // `[Wrapping]` no arithmetic wraps: each operation must be shown not to
            // overflow, which shows the `OverflowException` is never thrown.
            CheckedExpressionSyntax ce when ce.IsKind(SyntaxKind.CheckedExpression) => Lower(ce.Expression),
            ArrayCreationExpressionSyntax a => LowerArrayCreation(a, loc),
            // R17.7. `stackalloc` allocates, and every other allocation in the subset is
            // `new T[n]`, whose translation (R6.9) rests on the CLR's garbage collector.
            // A `stackalloc` span is a stack allocation with a lifetime, which is the one
            // thing `Pulse.Lib.CSharp.Array.alloc` was allowed to assume away.
            // R17.9. Except as the whole initializer of a span local: the span owns the
            // memory, which is dropped with it.
            StackAllocArrayCreationExpressionSyntax sa when !SpecPosition &&
                node.Parent is EqualsValueClauseSyntax { Parent: VariableDeclaratorSyntax { Parent.Parent: LocalDeclarationStatementSyntax } } &&
                sa.Type is ArrayTypeSyntax { RankSpecifiers: [{ Sizes: [var size] }] } &&
                size is not OmittedArraySizeExpressionSyntax && sa.Initializer is null &&
                known.MapType(info.ConvertedType) is IrSpanType { Element: var stackElem }
                => new IrSpanCreate(loc, SpanOrigin.Stackalloc, new IrNewArray(loc, stackElem, Lower(size)), null, null),
            StackAllocArrayCreationExpressionSyntax => SpanUnsupported("stackalloc", loc),
            ImplicitStackAllocArrayCreationExpressionSyntax =>
                SpanUnsupported("stackalloc", loc),
            ObjectCreationExpressionSyntax o => LowerObjectCreation(o, loc),
            ImplicitObjectCreationExpressionSyntax o => LowerObjectCreation(o, loc),
            IsPatternExpressionSyntax ip => LowerIsPattern(ip, loc),
            SwitchExpressionSyntax sw => LowerSwitchExpression(sw, loc),
            ThrowExpressionSyntax th => new IrRaise(loc, Lower(th.Expression)) { Type = known.MapType(info.ConvertedType) },
            _ => Unsupported(node, loc),
        };

        // R17.5. A borrow's type is the span it produces, not the array it came from,
        // which is what `info.Type` reports for the syntax the conversion was applied to.
        if (result is IrSpanCreate) type = known.MapType(info.ConvertedType) ?? type;

        // R24.15: `typeof(T)` is never null, whatever the nullable context says of `Type`.
        // R24.20: so is a bound static property the library declares non-nullable
        // (`EqualityComparer<T>.Default`), read in a nullable-oblivious specification.
        if (type is IrOptionType { Inner: var nonNull } && result is IrSpecOp &&
            model.GetSymbolInfo(node).Symbol is IPropertySymbol { IsStatic: true, NullableAnnotation: NullableAnnotation.NotAnnotated })
            type = nonNull;
        if ((result is IrCall callWithType ? callWithType.ResultType : result.Type) is IrNamedType specialized &&
            type is IrNamedType ordinary && specialized.Name != ordinary.Name &&
            specialized.Name.StartsWith(ordinary.Name + "_owner_", StringComparison.Ordinal))
            type = specialized;
        if (type is not null && node is not TypeOfExpressionSyntax) result = result with { Type = type };

        // R21.9. A nullable variable C#'s flow analysis knows is not null, used where a
        // non-nullable value is expected, is its value: `Some?.v`, whose refinement F*
        // proves from the same tests C# drew the conclusion from.
        if (type is IrOptionType declaredOption && info.ConvertedType is { } narrowedTo &&
            known.MapType(narrowedTo) is { } narrowed and not IrOptionType &&
            narrowed.Equals(declaredOption.Inner))
            result = NonNull(result);

        // R20.9. A constant at an `option` type -- an oblivious `string` constant -- is a
        // value that is there: `Some` of it.
        if (type is IrOptionType constOption && result is IrLiteral { Value: not null } constant)
            result = new IrOptionOp(loc, OptionOpKind.Some, constant with { Type = constOption.Inner })
                { Type = constOption };

        // R20.7. An implicit user-defined conversion that is a `[SpecOp]` is an
        // application of its function, wherever C# inserts it.
        if (model.GetConversion(node) is { IsUserDefined: true, IsImplicit: true, MethodSymbol: { } conv } &&
            known.SpecOpName(conv) is { } convOp)
            return new IrSpecOp(loc, convOp, [result])
            {
                Type = known.MapType(info.ConvertedType),
                ParamTypes = Declarations.ParamTypes(conv, known, receiver: false),
            };

        // R20.3. C# converts `T` to `T?` silently; the conversion is `Some`.
        if (type is not null and not IrOptionType && result is not IrNull &&
            known.MapType(info.ConvertedType) is IrOptionType wrapped)
            result = new IrOptionOp(loc, OptionOpKind.Some, result) { Type = wrapped };

        // R29.4. A conversion to `object` or to an enumerator interface -- a boxing, or a
        // reference seen at an interface type -- is `box`, at exactly the positions C#
        // inserts it.
        // `(x)` and `x!` are transparent, and C# reports the conversion on the operand too.
        // R35.6. An `[Exactly]` operand seen at a collection interface is the object itself (R27.46).
        // A sequence -- an array or a collection interface -- seen at one is not an object the
        // model boxes: `lines.OrderBy(...)` on an `IList<T>` stays a LINQ operand (R20.6).
        if (type is not null && !WellKnown.IsObj(type) && !ReferenceEqualityOperand(node) && !atExact && !ExactOperand(node) &&
            !(WellKnown.IsBoxedCollectionInterface(info.ConvertedType) && info.Type is { TypeKind: TypeKind.Array or TypeKind.Interface }) &&
            node.Parent is not (ParenthesizedExpressionSyntax or PostfixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.SuppressNullableWarningExpression }) &&
            (WellKnown.IsObj(known.MapType(info.ConvertedType)) ||
             // R35.6. An object seen at a collection interface is boxed except at an argument,
             // where R34.1 lends it (R34.26) and the interface is the parameter's enumerable.
             WellKnown.IsBoxedCollectionInterface(info.ConvertedType) && !AtArgument(node)))
            result = Box(loc, result);

        // R9.15. C# inserts a reference conversion silently wherever a derived reference
        // meets a base-typed context — an argument, a `return`, an assignment. The scheme's
        // image of one is a ghost step with a runtime value, so it cannot stay invisible:
        // it is recorded here, at exactly the positions the C# compiler itself inserts it,
        // and the emitter then has a single rule for it wherever it appears.
        if (type is IrClassType && known.MapType(info.ConvertedType) is IrClassType converted &&
            converted.Name != ((IrClassType)type).Name)
        {
            result = new IrConvert(loc, converted, result) { Type = converted };
        }

        // R13.4. The same is true of C#'s implicit numeric promotions, and for the same
        // reason. `b & 0xff` on a `byte` is not a `byte` operation: C# promotes both
        // operands to `int` and applies `int`'s operator. Until R13.1 the promotion could
        // be ignored because no conversion was translated at all, so the operation was
        // silently attributed to the operand's own width — which is a different function.
        //
        // A constant is re-typed rather than converted. `byte b = 5;` converts the
        // literal at compile time, and emitting a cast around it would name a runtime
        // operation the program does not perform.
        if (type is IrPrim { IsMachineInt: true } from &&
            known.MapType(info.ConvertedType) is IrPrim { IsMachineInt: true } to &&
            from.Kind != to.Kind)
        {
            result = result is IrLiteral lit
                ? lit with { Type = to }
                : new IrConvert(loc, to, result) { Type = to };
        }

        return result;
    }

    /// <summary>
    /// R6.9. <c>new T[n]</c>. The CLR zero-fills, so the initial contents are known and
    /// the allocation needs no separate initialisation loop; an explicit initialiser list
    /// would be one, and is refused rather than silently unrolled.
    /// </summary>
    private IrExpr LowerArrayCreation(ArrayCreationExpressionSyntax node, IrLoc loc)
    {
        if (node.Initializer is not null)
        {
            diagnostics.Unsupported(loc, "An array initializer",
                "Allocate with `new T[n]` and assign the elements, so that each write is a " +
                "statement the translation can put a specification between.");
            return new IrLiteral(loc, null);
        }

        if (known.MapType(model.GetTypeInfo(node).Type) is not IrArrayType array ||
            node.Type.RankSpecifiers is not [{ Sizes: [var size] }])
        {
            return Unsupported(node, loc);
        }

        var length = Lower(size);
        // R22.10. `new T[n]` fills with `default(T)`, so at a type parameter it needs the
        // caller's default exactly as R14.2a's `default(T)` does -- unless the length is
        // the literal zero, which fills nothing.
        // R24.11: so does an array of a struct whose default mentions a type parameter.
        if (length is not IrLiteral { Value: 0 or 0L } &&
            model.GetTypeInfo(node).Type is IArrayTypeSymbol { ElementType: var element })
        {
            foreach (var tp in TypeParametersIn(element))
                DefaultedTypeParameters.Add(tp.Name);
        }
        return new IrNewArray(loc, array.Element, length) { Type = array };
    }

    /// <summary>R24.11. The type parameters a type's default value depends on.</summary>
    public static IEnumerable<ITypeParameterSymbol> TypeParametersIn(ITypeSymbol t) => t switch
    {
        ITypeParameterSymbol tp => [tp],
        INamedTypeSymbol n => n.TypeArguments.Concat(n.ContainingType?.TypeArguments ?? [])
            .SelectMany(TypeParametersIn),
        _ => [],
    };

    /// <summary>
    /// R3.5. <c>new S { f = e, … }</c>. Only object-initializer syntax is translated:
    /// a user-written constructor has a body, and running that body at every
    /// construction site is method translation, not expression translation.
    /// </summary>
    /// <summary>
    /// R4.12c. `C(...) : this(args)` is the call `ctor_C_sig(args)`, exactly as `new
    /// C(args)` is: the chained constructor is the one that builds the object, and the
    /// chaining one is a function returning what it returned.
    /// </summary>
    public IrExpr LowerConstructorInitializer(ConstructorInitializerSyntax node)
    {
        if (!ArgumentsInOrder(node.ArgumentList)) return new IrLiteral(Locations.From(node), null);
        var loc = Locations.From(node);
        if (model.GetSymbolInfo(node).Symbol is not IMethodSymbol ctor ||
            ctor.ContainingType is not { } klass || !known.HasModel(klass))
        {
            diagnostics.Unsupported(loc, $"The constructor initializer `{node.ThisOrBaseKeyword}(…)`");
            return new IrLiteral(loc, null);
        }

        return new IrCall(loc, Naming.Of(ctor),
            [.. node.ArgumentList.Arguments.Select(LowerArgument)])
        {
            ConstructorChain = true,
            Kind = CalleeKind.Method,
            ResultType = known.MapType(klass) ?? new IrClassType(klass.Name),
            ParamTypes = [.. ctor.Parameters.Select(p => known.MapType(p.Type))],
            TypeArguments = known.TypeArguments(ctor),
        };
    }

    /// <summary>
    /// The implicit `: base()` of a translated subclass. An implicit constructor on a
    /// fieldless abstract contract base has no executable initialization to reproduce.
    /// </summary>
    public IrExpr? ImplicitBaseConstructor(ConstructorDeclarationSyntax node)
    {
        if (model.GetDeclaredSymbol(node) is not IMethodSymbol { IsStatic: false } self ||
            self.ContainingType.BaseType is not { } baseType || !known.HasModel(baseType))
            return null;
        var loc = Locations.From(node);
        var ctor = baseType.InstanceConstructors.FirstOrDefault(k => k.Parameters.Length == 0);
        if (ctor?.IsImplicitlyDeclared == true && baseType.IsAbstract) return null;
        if (ctor is null)
        {
            diagnostics.Unsupported(loc, $"A constructor of `{self.ContainingType.Name}` without a parameterless base constructor");
            return new IrLiteral(loc, null);
        }
        return new IrCall(loc, Naming.Of(ctor), [])
        {
            ConstructorChain = true,
            Kind = CalleeKind.Method,
            ResultType = known.MapType(baseType) ?? new IrClassType(baseType.Name),
            TypeArguments = known.TypeArguments(ctor),
        };
    }

    /// <summary>
    /// R25.9. An argument of a BCL exception's constructor that only builds its message: a
    /// constant, a `nameof`, a parameter or local read, a resource string `SR.X`, and
    /// `SR.Format` or `ToString()` over such, and a `typeof` (R35.8). Messages are not modelled (R21.7), so these
    /// are not evaluated; that evaluating one has no effect and does not throw is trusted.
    /// </summary>
    private bool IsMessageArgument(ExpressionSyntax e)
    {
        if (model.GetConstantValue(e).HasValue) return true;
        switch (e)
        {
            case ParenthesizedExpressionSyntax p: return IsMessageArgument(p.Expression);
            case CastExpressionSyntax c: return IsMessageArgument(c.Expression);
            // R35.8. A type named in a message (`SR.Format(SR.Arg_WrongType, key, typeof(TKey))`).
            case TypeOfExpressionSyntax: return true;
            // R34.23. An element of an array local, at a local: read, then discarded.
            case ElementAccessExpressionSyntax { ArgumentList.Arguments: [var index] } ea:
                return model.GetTypeInfo(ea.Expression).Type is IArrayTypeSymbol { Rank: 1 } &&
                       ea.Expression is IdentifierNameSyntax && index.Expression is IdentifierNameSyntax &&
                       IsMessageArgument(ea.Expression) && IsMessageArgument(index.Expression);
            case IdentifierNameSyntax:
                return model.GetSymbolInfo(e).Symbol is IParameterSymbol or ILocalSymbol;
            case MemberAccessExpressionSyntax ma:
                // Bound ignoring accessibility (R24.3), `SR` may name the program's and a
                // framework assembly's internal class at once, and then binds to neither:
                // a member of every candidate class `SR` is a resource string.
                if (model.GetSymbolInfo(ma.Expression) is { Symbol: null, CandidateReason: CandidateReason.Ambiguous } amb &&
                    amb.CandidateSymbols.All(x => x is INamedTypeSymbol { Name: "SR" }))
                    return true;
                return model.GetSymbolInfo(e).Symbol is IPropertySymbol { IsStatic: true } sr &&
                       sr.ContainingType.Name == "SR";
            case InvocationExpressionSyntax inv when model.GetSymbolInfo(inv).Symbol is IMethodSymbol m:
                if (m is { IsStatic: true, Name: "Format" } && m.ContainingType.Name == "SR")
                    return inv.ArgumentList.Arguments.All(a => IsMessageArgument(a.Expression));
                if (m is { IsStatic: false, Name: "ToString", Parameters.Length: 0 } &&
                    inv.Expression is MemberAccessExpressionSyntax ts)
                    return IsMessageArgument(ts.Expression);
                return false;
            default:
                return false;
        }
    }

    private IrExpr LowerObjectCreation(BaseObjectCreationExpressionSyntax node, IrLoc loc)
    {
        if (node.ArgumentList is { } arguments && !ArgumentsInOrder(arguments))
            return new IrLiteral(loc, null);
        // R29.1. `new KeyValuePair<K, V>(k, v)` is the pair `(k, v)`.
        // R29.4. So is `new DictionaryEntry(k, v)`, a pair of boxes.
        if (model.GetTypeInfo(node).Type is { } kvpType &&
            (WellKnown.IsKeyValuePair(kvpType) || WellKnown.IsDictionaryEntry(kvpType)) &&
            node is { Initializer: null, ArgumentList.Arguments.Count: 2 } &&
            known.MapType(kvpType) is IrUserSpecType kvpPair)
            return Pair(loc, kvpPair, node.ArgumentList.Arguments[0].Expression, node.ArgumentList.Arguments[1].Expression);

        // R21.1. A case record is built by its F* constructor.
        if (model.GetTypeInfo(node).Type is INamedTypeSymbol caseType &&
            known.CaseConstructor(caseType) is { } caseCtor)
        {
            if (node.Initializer is not null || known.CaseComponents(caseType).IsDefault)
                return Unsupported(node, loc);
            var caseArgs = (node.ArgumentList?.Arguments ?? default).Select(a => Lower(a.Expression)).ToImmutableArray();
            return new IrSpecOp(loc, caseCtor, caseArgs)
            {
                ParamTypes = model.GetSymbolInfo(node).Symbol is IMethodSymbol cm
                    ? Declarations.ParamTypes(cm, known, receiver: false)
                    : [],
            };
        }

        // R21.7. An exception the BCL declares, built from constants.
        if (model.GetTypeInfo(node).Type is INamedTypeSymbol libExn && known.IsLibraryException(libExn))
        {
            var args = node.ArgumentList?.Arguments ?? default;
            if (node.Initializer is not null ||
                args.Any(a => !IsMessageArgument(a.Expression)))
            {
                diagnostics.Error("PALCS0628", loc,
                    $"`{Trim(node)}`. An exception the BCL declares translates when it is built " +
                    "from constants: its message is not modelled (doc/translation.md R21.7).");
                return new IrLiteral(loc, null);
            }
            // R34.23. An array element the message shows is still read, so an index out of
            // range raises as it does in the CLR.
            var reads = args.SelectMany(a => a.Expression.DescendantNodesAndSelf().OfType<ElementAccessExpressionSyntax>())
                .Select(ea => (IrStmt)new IrExprStmt(Locations.From(ea), Lower(ea))).ToImmutableArray();
            var thrown = LibraryException(loc, libExn.ToDisplayString());
            return reads.IsEmpty ? thrown : new IrStmtExpr(loc, reads, thrown) { Type = thrown.Type };
        }

        // R20.7. A `[SpecOp]` constructor of a specification type is an application of its
        // function to the arguments.
        if (model.GetSymbolInfo(node).Symbol is IMethodSymbol { MethodKind: MethodKind.Constructor } specCtor &&
            known.SpecOpName(specCtor) is not null)
        {
            if (node.Initializer is not null)
                return Unsupported(node, loc);
            return SpecMember(specCtor,
                [.. (node.ArgumentList?.Arguments ?? default).Select(a => Lower(a.Expression))], node, loc);
        }

        // R20.10. A BCL value built from constants, or a set from its elements.
        if (model.GetTypeInfo(node).Type is INamedTypeSymbol bclType &&
            Bcl.MapType(bclType, known.MapType) is not null)
        {
            var collection = node.Initializer is { } init &&
                             init.IsKind(SyntaxKind.CollectionInitializerExpression);
            var ctorArgs = node.ArgumentList?.Arguments ?? default;
            var constants = ctorArgs.Select(a => model.GetConstantValue(a.Expression) is { HasValue: true } cv
                ? cv.Value : null).ToImmutableArray();
            var elements = collection
                ? node.Initializer!.Expressions.Select(Lower).ToImmutableArray()
                : [];
            if ((collection ? ctorArgs.Count == 0 : node.Initializer is null) &&
                Bcl.Construct(bclType, constants, elements, collection, loc) is { } built)
                return built;
            diagnostics.Error("PALCS0625", loc,
                $"`{Trim(node)}`. A `{bclType.Name}` translates when it is built from constants, " +
                "or a `HashSet` from a collection initializer (doc/translation.md R20.10).");
            return new IrLiteral(loc, null);
        }

        // R19.1. `new E(args)` of an exception class builds its payload: a pure value, so
        // it may appear anywhere an expression may, and is most often thrown at once.
        if (model.GetTypeInfo(node).Type is INamedTypeSymbol exn && known.IsExceptionClass(exn))
        {
            if (node.Initializer is not null)
            {
                diagnostics.Error("PALCS0613", loc,
                    $"An object initializer on the exception `{exn.Name}`. Its fields are set " +
                    "by its constructor alone (doc/translation.md R19.1).");
                return new IrLiteral(loc, null);
            }
            return new IrNewException(loc, exn.Name,
                [.. (node.ArgumentList?.Arguments ?? default).Select(a => Lower(a.Expression))]);
        }

        // R27.16. `new N(args)` on a `[Region]` class whose constructor only stores its
        // parameters in fields is the record those stores build, allocated in the region.
        if (model.GetTypeInfo(node).Type is INamedTypeSymbol { TypeKind: TypeKind.Class } region &&
            known.IsRegionClass(region))
        {
            if (model.GetSymbolInfo(node).Symbol is not IMethodSymbol rctor ||
                RegionConstructorStores(rctor) is not { } stores)
            {
                diagnostics.Error("PALCS0705", loc,
                    $"`new {region.Name}(...)` on a `[Region]` class needs a constructor that only " +
                    "assigns its parameters to fields (doc/translation.md R27.16).");
                return new IrLiteral(loc, null);
            }
            var args = node.ArgumentList?.Arguments ?? default;
            var inits = new List<IrFieldInit>();
            foreach (var (field, param) in stores)
                inits.Add(new IrFieldInit(field, Lower(args[param].Expression)));
            if (Construct(loc, region.Name, region.OriginalDefinition, inits) is not IrNew record)
                return new IrLiteral(loc, null);
            return new IrAlloc(loc, region.Name, record) { Type = known.MapType(region) ?? new IrClassType(region.Name) };
        }

        // R17.10. `new W(s, args)` on a span wrapper creates the span and runs the
        // constructor over it. The span is a borrow (R17.5) or `new T[n]` (R17.9).
        if (model.GetTypeInfo(node).Type is INamedTypeSymbol wrapperType &&
            known.SpanWrapperField(wrapperType) is { } wrapperField &&
            model.GetSymbolInfo(node).Symbol is IMethodSymbol wrapperCtor &&
            node.ArgumentList?.Arguments is { } wrapperArgs &&
            wrapperCtor.Parameters.Length == wrapperArgs.Count &&
            wrapperArgs.Select((a, i) => a.NameColon is null || a.NameColon.Name.Identifier.ValueText == wrapperCtor.Parameters[i].Name).All(ok => ok) &&
            wrapperCtor.Parameters.Count(p => known.IsAnySpan(p.Type)) == 1)
        {
            var spanAt = wrapperCtor.Parameters.IndexOf(wrapperCtor.Parameters.First(p => known.IsAnySpan(p.Type)));
            var spanArg = Unparenthesized(wrapperArgs[spanAt].Expression);
            IrExpr span;
            if (spanArg is ArrayCreationExpressionSyntax)
            {
                _inImplicitBorrow = true;
                try { span = Lower(spanArg); }
                finally { _inImplicitBorrow = false; }
                span = span is IrNewArray { Source: null } fresh
                    ? new IrSpanCreate(loc, SpanOrigin.NewArray, fresh, null, null)
                    : span;
            }
            else span = Lower(spanArg);
            if (span is not IrSpanCreate create)
                return SpanUnsupported($"`{Trim(node)}`, whose span is neither a borrow nor `new T[n]`,", loc);
            var rest = wrapperArgs.Select((a, i) => (a, i)).Where(x => x.i != spanAt)
                .Select(x => LowerCallArgument(x.a, x.i, wrapperCtor)).ToImmutableArray();
            return new IrSpanWrap(loc, create with { Type = known.MapType(wrapperField.Type) },
                new IrCall(loc, Naming.Of(wrapperCtor), rest)
                {
                    Kind = CalleeKind.Method,
                    ResultType = known.MapReturnType(wrapperCtor.ReturnType),
                    KeepsArguments = true,
                    MutatesReceiver = true,
                    ParamTypes = Declarations.ParamTypes(wrapperCtor, known, receiver: false),
                }, spanAt) { Type = known.MapType(wrapperType) };
        }

        // R4.12. `new C(args)` is a call to the constructor's own emitted function. Unlike
        // a struct, a class has a constructor *body* — it allocates — so there is a
        // function to call rather than a record to build.
        if (model.GetTypeInfo(node).Type is INamedTypeSymbol { TypeKind: TypeKind.Class } klass &&
            (known.HasModel(klass) || known.IsPlainLike(klass) &&
                model.GetSymbolInfo(node).Symbol is IMethodSymbol { IsImplicitlyDeclared: false }) &&
            !Borrowing.IsView(klass, known))
        {
            if (model.GetSymbolInfo(node).Symbol is not IMethodSymbol ctor)
                return Unsupported(node, loc);
            if (node.Initializer is not null && known.IsPlainLike(klass))
                return Unsupported(node, loc);

            return new IrCall(loc, Naming.Of(ctor),
                [.. (node.ArgumentList?.Arguments ?? default).Select(LowerArgument)])
            {
                Kind = CalleeKind.Method,
                ResultType = known.MapType(klass) ?? new IrClassType(klass.Name),
                ParamTypes = [.. ctor.Parameters.Select(p => known.MapType(p.Type))],
                // R15.1. A constructor of a generic class is a function of the class's
                // type arguments exactly as any other of its methods is.
                TypeArguments = known.TypeArguments(ctor),
            };
        }

        // R12.4. `new C { f = e, … }` on a `[Plain]` class. Object-initializer syntax and
        // not a constructor call: a constructor has a *body*, and reading a body to learn
        // which parameter lands in which field is exactly the deriving §12 does not do.
        // The initializer says it outright, so the record is built the way R3.5 builds a
        // struct's and then boxed.
        if (model.GetTypeInfo(node).Type is INamedTypeSymbol { TypeKind: TypeKind.Class } plain
            && known.IsPlainLike(plain.OriginalDefinition))
        {
            if (node.ArgumentList is { Arguments.Count: > 0 })
            {
                diagnostics.Unsupported(loc, $"A constructor call on the `[Plain]` class `{plain.Name}`",
                    "Use object-initializer syntax: `new " + plain.Name + " { Field = value, … }`. " +
                    "A `[Plain]` class has no emitted constructor, because pal-csharp derives " +
                    "nothing about it (doc/translation.md R12.4).");
                return new IrLiteral(loc, null);
            }

            var inits = new List<IrFieldInit>();
            foreach (var expr in node.Initializer?.Expressions ?? default)
            {
                if (expr is not AssignmentExpressionSyntax { Left: IdentifierNameSyntax pn } pa)
                {
                    diagnostics.Unsupported(Locations.From(expr), $"The initializer `{Trim(expr)}`");
                    continue;
                }
                inits.Add(new IrFieldInit(pn.Identifier.ValueText, Lower(pa.Right)));
            }

            if (Construct(loc, plain.Name, plain, inits) is not IrNew record)
                return new IrLiteral(loc, null);
            return new IrAlloc(loc, plain.Name, record) { Type = known.MapType(plain) ?? new IrClassType(plain.Name) };
        }

        // R28.4. `new Enumerator(this)`: the constructor of a borrowing struct is a method
        // of the borrowed object's class, which returns the struct. R29.3: so is a
        // borrowing class's, which returns the record of the new object's fields.
        if (model.GetTypeInfo(node).Type is INamedTypeSymbol bnamed &&
            model.GetSymbolInfo(node).Symbol is IMethodSymbol bctor && Borrowing.IsMember(bctor, known))
        {
            if (Borrowing.IsWrapping(bnamed, known) && !Borrowing.CreatableWrapping(bnamed, known))
                return WrappingRefused(node, bnamed, loc);
            return BorrowingConstruction(node, bctor, bnamed, loc);
        }

        if (model.GetTypeInfo(node).Type is not INamedTypeSymbol { TypeKind: TypeKind.Struct } named)
            return Unsupported(node, loc);

        if (node.ArgumentList is { Arguments.Count: > 0 })
        {
            diagnostics.Unsupported(loc, $"A constructor call on `{named.Name}`",
                "Use object-initializer syntax: `new " + named.Name + " { Field = value, … }`.");
            return new IrLiteral(loc, null);
        }

        var given = new List<IrFieldInit>();
        foreach (var expr in node.Initializer?.Expressions ?? default)
        {
            if (expr is not AssignmentExpressionSyntax { Left: IdentifierNameSyntax name } assign)
            {
                diagnostics.Unsupported(Locations.From(expr), $"The initializer `{Trim(expr)}`");
                continue;
            }
            given.Add(new IrFieldInit(name.Identifier.ValueText, Lower(assign.Right)));
        }

        return Construct(loc, named.Name, named, given);
    }

    /// <summary>
    /// R27.16. The stores of a <c>[Region]</c> constructor whose body is nothing but
    /// <c>Field = parameter;</c> statements: each field with the index of its parameter.
    /// </summary>
    private static List<(string Field, int Param)>? RegionConstructorStores(IMethodSymbol ctor)
    {
        if (ctor.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is not ConstructorDeclarationSyntax decl ||
            decl.Initializer is not null)
            return null;
        IEnumerable<ExpressionSyntax> exprs = decl.ExpressionBody is { } eb ? [eb.Expression]
            : decl.Body is { } body && body.Statements.All(st => st is ExpressionStatementSyntax)
                ? body.Statements.Cast<ExpressionStatementSyntax>().Select(st => st.Expression)
                : [];
        if (decl.ExpressionBody is null && decl.Body is null) return null;
        if (decl.Body is { } b2 && !b2.Statements.All(st => st is ExpressionStatementSyntax)) return null;
        var stores = new List<(string, int)>();
        foreach (var e in exprs)
        {
            if (e is not AssignmentExpressionSyntax { RawKind: (int)SyntaxKind.SimpleAssignmentExpression } a)
                return null;
            var target = a.Left switch
            {
                IdentifierNameSyntax id => id.Identifier.ValueText,
                MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax, Name: IdentifierNameSyntax n } => n.Identifier.ValueText,
                _ => null,
            };
            if (target is null || a.Right is not IdentifierNameSyntax src) return null;
            var index = ctor.Parameters.IndexOf(ctor.Parameters.FirstOrDefault(p => p.Name == src.Identifier.ValueText)!);
            if (index < 0) return null;
            stores.Add((target, index));
        }
        return stores;
    }

    /// <summary>
    /// R3.5. Builds the complete field list: C# guarantees a value type is fully
    /// initialized, so a field the source did not mention takes its type's zero.
    /// </summary>
    private IrExpr Construct(
        IrLoc loc, string name, INamedTypeSymbol? symbol,
        IReadOnlyList<IrFieldInit> given)
    {
        if (symbol is null)
        {
            diagnostics.Unsupported(loc, $"A value of type `{name}`");
            return new IrLiteral(loc, null);
        }

        var fields = ImmutableArray.CreateBuilder<IrFieldInit>();
        foreach (var (field, type) in StructFields(symbol))
        {
            var declared = known.MapType(type);
            var supplied = given.FirstOrDefault(g => g.Field == field);
            if (supplied is not null)
            {
                fields.Add(supplied with { FieldType = declared });
                continue;
            }
            // R28.5. A borrowing struct's constructor leaves a field of type `T` at the
            // caller's default (R14.2a).
            if ((Borrow is not null ? DefaultValue(type, loc) : Zero(loc, type)) is not { } zero)
            {
                diagnostics.Unsupported(loc, $"The default value of `{name}.{field}`");
                return new IrLiteral(loc, null);
            }
            fields.Add(new IrFieldInit(field, zero) { FieldType = declared });
        }

        foreach (var g in given)
            if (!fields.Any(f => f.Field == g.Field))
                diagnostics.Unsupported(loc, $"The initializer for `{name}.{g.Field}`");

        return new IrNew(loc, name, fields.ToImmutable());
    }

    /// <summary>The fields of a struct, in declaration order; see R3.4.</summary>
    private IEnumerable<(string Name, ITypeSymbol Type)> StructFields(INamedTypeSymbol symbol)
    {
        // R32.13. A view's record holds the state it inherits, after its own.
        foreach (var x in OwnFields(symbol)) yield return x;
        foreach (var f in Borrowing.InheritedState(symbol, known)) yield return (f.Name, f.Type);
        foreach (var p in Borrowing.InheritedGhostState(symbol, known)) yield return (p.Name, p.Type);
    }

    private static IEnumerable<(string Name, ITypeSymbol Type)> OwnFields(INamedTypeSymbol symbol)
    {
        foreach (var member in symbol.GetMembers())
        {
            switch (member)
            {
                case IFieldSymbol { IsStatic: false, IsConst: false, AssociatedSymbol: null } f:
                    yield return (f.Name, f.Type); break;
                case IPropertySymbol { IsStatic: false, IsIndexer: false } p
                    when symbol.GetMembers().OfType<IFieldSymbol>().Any(
                        f => SymbolEqualityComparer.Default.Equals(f.AssociatedSymbol, p)):
                    yield return (p.Name, p.Type); break;
            }
        }
    }

    /// <summary>
    /// R26.2. <c>default(type)</c>, for a cell the translation declares itself: a zero, or
    /// the caller's default at a type parameter (R14.2a); null when there is none.
    /// </summary>
    public IrExpr? DefaultValue(ITypeSymbol type, IrLoc loc)
    {
        if (Zero(loc, type) is { } zero) return zero;
        if ((type is ITypeParameterSymbol || WellKnown.IsPairType(type)) &&
            known.MapType(type) is { } tpType)
        {
            foreach (var tp in WellKnown.DefaultedIn(type)) DefaultedTypeParameters.Add(tp.Name);
            return new IrSpecOp(loc, "Pulse.Lib.CSharp.Inhabited.default_of", [])
                { TypeArgs = [tpType], Type = tpType };
        }
        return null;
    }

    private IrExpr? Zero(IrLoc loc, ITypeSymbol type)
    {
        var mapped = known.MapType(type);
        return mapped switch
        {
            IrPrim { Kind: PrimKind.Bool } => new IrLiteral(loc, false) { Type = mapped },
            IrPrim p when p.IsMachineInt || p.Kind is PrimKind.SpecInt or PrimKind.SpecNat =>
                new IrLiteral(loc, 0) { Type = mapped },
            IrNamedType n when type is INamedTypeSymbol named =>
                Construct(loc, n.Name, named, []) is IrNew nested ? nested with { Type = mapped } : null,
            // A raw pointer is a value; its default is null, without pointee ownership.
            IrClassType k when type is INamedTypeSymbol rn && known.IsPlainLike(rn.OriginalDefinition) =>
                new IrNull(loc) { Type = k with { Nullable = true } },
            _ => null,
        };
    }

    private IrExpr Unsupported(ExpressionSyntax node, IrLoc loc)
    {
        diagnostics.Unsupported(loc, $"The expression `{Trim(node)}`");
        return new IrLiteral(loc, null);
    }

    /// <summary>
    /// R17.5. The implicit <c>T[]</c> to <c>Span&lt;T&gt;</c> conversion, admitted only where
    /// the resulting span gets a name.
    /// </summary>
    /// <remarks>
    /// The conversion borrows, so it produces a receipt, and a receipt has to be redeemed by
    /// a <c>Pal.Restore</c> that names the span. In <c>Span&lt;int&gt; s = a;</c> there is a
    /// name. In <c>Clear(a)</c> there is not: the span exists only for the duration of the
    /// argument list, and the array would be unrecoverable afterwards — not unsoundly, but
    /// with a failure some distance from its cause. Refusing here puts the message where the
    /// mistake is, and the fix is one line: name the borrow, pass the name, restore it.
    /// </remarks>
    private IrExpr LowerImplicitBorrow(ExpressionSyntax node, IrLoc loc)
    {
        if (node.Parent is not EqualsValueClauseSyntax { Parent: VariableDeclaratorSyntax })
        {
            diagnostics.SpanWindow(loc,
                $"the implicit `T[]` to `Span<T>` conversion of `{Trim(node)}` here");
            return new IrLiteral(loc, null);
        }

        _inImplicitBorrow = true;
        try { return new IrSpanCreate(loc, SpanOrigin.Array, Lower(node), null, null); }
        finally { _inImplicitBorrow = false; }
    }

    /// <summary>R17.5. A construct that makes a span which is not the whole of an array.</summary>
    private IrExpr SpanUnsupported(string construct, IrLoc loc)
    {
        diagnostics.SpanWindow(loc, $"`{construct}`");
        return new IrLiteral(loc, null);
    }

    /// <summary>
    /// R17.5. <c>a.AsSpan()</c>, <c>a.AsSpan(i)</c>, <c>a.AsSpan(i, n)</c>,
    /// <c>s.Slice(i)</c> and <c>s.Slice(i, n)</c> — the five ways to name a borrow.
    /// Returns null when the call is not one of them, so that the caller can fall through
    /// to R17.7's refusal with a message naming the method that was actually written.
    /// </summary>
    /// <remarks>
    /// The one-argument forms borrow to the end, which is a length the *source* knows and
    /// the call site does not write. Rather than invent a second library operation for it,
    /// the missing length is filled in as <c>source.Length - start</c>: an expression the
    /// user could have written, built from the same receiver they did write. That keeps one
    /// creation rule per origin rather than two, and makes `s.Slice(i)` and
    /// `s.Slice(i, s.Length - i)` translate identically, which they should.
    /// </remarks>
    private IrExpr? LowerBorrow(
        IMethodSymbol method,
        MemberAccessExpressionSyntax access,
        SeparatedSyntaxList<ArgumentSyntax> args,
        IrLoc loc)
    {
        var sourceType = model.GetTypeInfo(access.Expression).Type;
        var fromSpan = known.IsAnySpan(sourceType);
        var fromArray = sourceType is IArrayTypeSymbol { Rank: 1 };

        var expected = fromSpan ? "Slice" : "AsSpan";
        if (!known.IsSpanBorrow(method) || method.Name != expected ||
            (!fromSpan && !fromArray) || method.Parameters.Length != args.Count ||
            args.Where((a, i) => a.NameColon is { } name &&
                name.Name.Identifier.ValueText != method.Parameters[i].Name).Any())
            return null;

        var source = Lower(access.Expression);
        var origin = fromSpan ? SpanOrigin.SpanRange : SpanOrigin.ArrayRange;

        if (args.Count == 0)
        {
            // `a.AsSpan()` borrows the whole array, which has its own receipt and its own
            // `Pal.Restore` — the one that gives the array back unspliced.
            if (fromArray) return new IrSpanCreate(loc, SpanOrigin.Array, source, null, null);
            // `s.Slice()` does not exist; a zero-argument `Slice` is not ours.
            return null;
        }

        var start = Lower(args[0].Expression);
        var length = args.Count == 2
            ? Lower(args[1].Expression)
            : new IrBinary(loc, BinOp.Sub, new IrLength(loc, source), start);

        return new IrSpanCreate(loc, origin, source, start, length);
    }

    /// <summary>
    /// R17.5. <c>s[i..j]</c>. C#'s range syntax admits an omitted endpoint and an
    /// end-relative <c>^k</c>; the first is ordinary sugar and is filled in the way
    /// <see cref="LowerBorrow"/> fills in an omitted length, and the second is refused,
    /// because <c>^k</c> denotes <c>Length - k</c> only after an <c>Index</c> value has been
    /// constructed, and that value is a struct the subset does not translate.
    /// </summary>
    private IrExpr LowerRangeWindow(ExpressionSyntax receiver, RangeExpressionSyntax range, IrLoc loc)
    {
        if (range.LeftOperand is PrefixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.IndexExpression } ||
            range.RightOperand is PrefixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.IndexExpression })
        {
            return SpanUnsupported("an end-relative index `^k` in a range", loc);
        }

        var source = Lower(receiver);
        var start = range.LeftOperand is { } lo ? Lower(lo) : new IrLiteral(loc, 0);
        var end = range.RightOperand is { } hi ? Lower(hi) : new IrLength(loc, source);
        return new IrSpanCreate(loc, SpanOrigin.SpanRange, source, start,
                                new IrBinary(loc, BinOp.Sub, end, start));
    }

    /// <summary>
    /// R11.2/R11.3. Lowers a member of a user-declared specification type to the F* term
    /// it declares. There are exactly two ways for a member to have a meaning — it carries
    /// <c>[SpecOp]</c>, or it carries <c>[SpecCtor]</c> — and a third case would be the
    /// translator guessing an F* name from a C# one, which §0 rule 3 forbids. So the
    /// remaining case is a refusal, and that is what makes the mechanism total.
    /// </summary>
    /// <summary>
    /// R20.7. Whether each type parameter of a generic <c>[SpecOp]</c> occurs in one of its
    /// parameter types, so that F* infers it from the arguments (an implicit <c>#a</c>, as
    /// in <c>Tree.khas</c>). When one does not (<c>GetAttributeValue&lt;T&gt;(string)</c>),
    /// nothing determines it but the type argument, and the operation takes the type
    /// arguments explicitly, ahead of its value arguments.
    /// </summary>
    private static bool InferableTypeParameters(IMethodSymbol method) =>
        method.OriginalDefinition.TypeParameters.All(tp =>
            method.OriginalDefinition.Parameters.Any(p => Mentions(p.Type, tp)));

    private static bool Mentions(ITypeSymbol type, ITypeParameterSymbol tp) => type switch
    {
        ITypeParameterSymbol t => SymbolEqualityComparer.Default.Equals(t, tp),
        IArrayTypeSymbol a => Mentions(a.ElementType, tp),
        INamedTypeSymbol n => n.TypeArguments.Any(a => Mentions(a, tp)),
        _ => false,
    };

    private IrExpr SpecMember(ISymbol? symbol, ImmutableArray<IrExpr> args,
                              ExpressionSyntax node, IrLoc loc)
    {
        if (known.SpecOpName(symbol) is { } op)
            return new IrSpecOp(loc, op, args)
            {
                ImplicitArguments = known.BindingImplicitArguments(symbol),
                ParamTypes = SpecParamTypes(symbol, args),
                GenericValueArgs = SpecValueArgs(symbol, args),
                MachineValue = symbol is IMethodSymbol { OriginalDefinition.ReturnType: ITypeParameterSymbol } m &&
                    known.MapType(m.ReturnType) is IrPrim { IsMachineInt: true },
                TypeArgs = symbol is IMethodSymbol { IsGenericMethod: true } generic &&
                           !InferableTypeParameters(generic)
                    ? known.TypeArguments(generic) : [],
            };

        // R21.2. A component of a case record.
        if (symbol is IPropertySymbol prop && args.Length == 1 && Projection(prop, args[0], loc) is { } projected)
            return projected;

        if (symbol is not null &&
            Declarations.Find(symbol, known.SpecCtorAttribute) is { } data &&
            Declarations.StringArgument(data) is { } ctor)
            return new IrSpecOp(loc, ctor, args)
            {
                SiblingEmpty = EmptyCtor(symbol, data),
                ParamTypes = SpecParamTypes(symbol, args),
                GenericValueArgs = SpecValueArgs(symbol, args),
            };

        diagnostics.Error("PALCS0573", loc,
            $"`{Trim(node)}` names a member of a specification type that does not say what " +
            "it means in F*. Mark it `[SpecOp(\"...\")]`, or `[SpecCtor(\"...\")]` if it is a " +
            "constructor (doc/translation.md R11.2). The translator will not guess an F* name " +
            "from a C# one.");
        return new IrLiteral(loc, null);
    }

    /// <summary>
    /// The declared parameter types of a specification operation, when it is a method
    /// whose arity matches the arguments lowered for it. An instance member puts the
    /// receiver first, and the receiver has no declared parameter, so the two only line up
    /// for a static call; anything else contributes no types and no coercion.
    /// </summary>
    private ImmutableArray<IrType?> SpecParamTypes(ISymbol? symbol, ImmutableArray<IrExpr> args) =>
        symbol is IMethodSymbol m && m.Parameters.Length == args.Length
            ? Declarations.ParamTypes(m, known, receiver: false)
            : [];

    private ImmutableArray<int> SpecValueArgs(ISymbol? symbol, ImmutableArray<IrExpr> args)
    {
        if (symbol is not IMethodSymbol m) return [];
        // Instance SpecOps prepend their receiver; constructors do not.
        var offset = args.Length - m.Parameters.Length;
        if (offset is < 0 or > 1) return [];
        return [.. m.Parameters.Where(p =>
                m.OriginalDefinition.Parameters[p.Ordinal].Type is ITypeParameterSymbol &&
                known.MapType(p.Type) is IrPrim { IsMachineInt: true })
            .Select(p => p.Ordinal + offset)];
    }

    /// <summary>
    /// R11.3. The empty constructor of this constructor's type — the sibling declared
    /// alongside it with <c>Empty = true</c>. A use of one constructor is where the other
    /// becomes findable, which is why §10 can invert a `[Model]` without a registry of
    /// specification types.
    /// </summary>
    private string? EmptyCtor(ISymbol ctor, AttributeData self)
    {
        if (Declarations.NamedFlag(self, "Empty")) return Declarations.StringArgument(self);
        if (ctor.ContainingType is not { } owner) return null;
        foreach (var sibling in owner.GetMembers())
        {
            if (Declarations.Find(sibling, known.SpecCtorAttribute) is { } data &&
                Declarations.NamedFlag(data, "Empty"))
                return Declarations.StringArgument(data);
        }
        return null;
    }

    /// <summary>
    /// R20.10. A <c>static readonly</c> field whose initializer is a pure value -- a BCL
    /// model built from constants -- denotes that value. The field is assigned once, before
    /// any method runs, and never again, so naming it and writing its initializer out are
    /// the same expression. An initializer that is not pure is refused here. It is program
    /// text, so it is lowered as code -- at machine integers -- even when a contract names
    /// the field (R20.12): `{ 0, 1 }` is a set of `I32.t` wherever it is read.
    /// </summary>
    private IrExpr? StaticInitializer(IFieldSymbol field, IrLoc loc)
    {
        if (field.DeclaringSyntaxReferences is not [var reference] ||
            reference.GetSyntax() is not VariableDeclaratorSyntax { Initializer.Value: { } init } ||
            !model.Compilation.Owns(init.SyntaxTree))
            return null;

        var lowered = new ExprLowerer(
            model.Compilation.Model(init.SyntaxTree), known, diagnostics, specPosition: false)
            .Lower(init);
        if (IsPureValue(lowered)) return lowered with { Loc = loc };
        // R22.8. A shared empty array is read as a fresh one. It has no cells, so no write
        // through either can be observed through the other, and reference identity, the
        // one thing that tells them apart, has no translation (R18.1).
        if (!SpecPosition && lowered is IrNewArray { Length: IrLiteral { Value: 0 } })
            return lowered with { Loc = loc };

        diagnostics.Error("PALCS0626", loc,
            $"`{field.Name}` is a `static readonly` field whose initializer is not a value the " +
            "translation models. A shared field denotes its initializer only when that is a BCL " +
            "model built from constants (doc/translation.md R20.10).");
        return new IrLiteral(loc, null);
    }

    /// <summary>
    /// R21.7, R23.3. An argument of a BCL exception's constructor is not modelled, so it is
    /// not evaluated: a constant, or a read of a local or parameter, which has no effect to lose.
    /// </summary>
    private bool UnevaluatedExceptionArgument(ExpressionSyntax e) =>
        model.GetConstantValue(e).HasValue ||
        (e is IdentifierNameSyntax && model.GetSymbolInfo(e).Symbol is ILocalSymbol or IParameterSymbol);

    private static bool IsPureValue(IrExpr e) => e switch
    {
        IrLiteral { Value: not null } or IrNull => true,
        IrOptionOp o => IsPureValue(o.Operand),
        IrSpecOp s => s.Args.All(IsPureValue),
        _ => false,
    };

    private static string Trim(SyntaxNode node)
    {
        var text = node.ToString();
        return text.Length <= 60 ? text : text[..57] + "...";
    }

    private static IrExpr LowerLiteral(LiteralExpressionSyntax node, IrLoc loc) =>
        // R10.2. `null` is `None`, and it is a node of its own: an `IrLiteral` at a null
        // value is what a failed lowering produces, and the two must never be confused.
        node.IsKind(SyntaxKind.NullLiteralExpression)
            ? new IrNull(loc)
            : new IrLiteral(loc, node.Token.Value);

    /// <summary>R3.5. <c>default</c> at any translatable type.</summary>
    /// <summary>
    /// R20.12. In a contract, the shim parameters that stand for the receiver's context
    /// fields, by field name.
    /// </summary>
    public ImmutableDictionary<string, ISymbol> ContextNames { get; init; } =
        ImmutableDictionary<string, ISymbol>.Empty;

    /// <summary>R20.12. A read of a receiver-free method's context field.</summary>
    private IrExpr ContextRead(ISymbol field) =>
        new IrVar(Locations.From(field.Locations.FirstOrDefault() ?? Location.None),
                  Declarations.ContextName(field)) { Type = known.MapType(Declarations.ContextType(field)) };

    /// <summary>R14.2a. The method type parameters a <c>default</c> was taken at.</summary>
    public HashSet<string> DefaultedTypeParameters { get; } = [];

    private IrExpr Default(ExpressionSyntax node, IrLoc loc)
    {
        if (model.GetTypeInfo(node).Type is not { } type) return Unsupported(node, loc);
        // R33.19. A struct with a field at a type parameter is its `has_default` instance's
        // value, each field at its own default, the caller's at a type parameter (R14.2a).
        if (type is INamedTypeSymbol { TypeKind: TypeKind.Struct } st && !WellKnown.IsPairType(st) &&
            TypeParametersIn(st).Any() && known.MapType(st) is IrNamedType sty &&
            StructFields(st).Any(f => f.Type is ITypeParameterSymbol))
        {
            foreach (var tp in WellKnown.DefaultedIn(st)) DefaultedTypeParameters.Add(tp.Name);
            return new IrSpecOp(loc, "Pulse.Lib.CSharp.Inhabited.default_of", []) { TypeArgs = [sty], Type = sty };
        }
        if (Zero(loc, type) is { } zero) return zero;

        // R14.2a. `default(T)` at an unconstrained `T` is whatever `T`'s default is, which
        // only the caller knows: it is the `has_default` dictionary the caller passes.
        // R26.8. A tuple's default is the pair of its components' defaults.
        if (DefaultValue(type, loc) is { } value) return value;
        // R27.2. A comparer is a reference: its default is the null comparer.
        if (known.MapType(type) is { } ct && Sorted.IsComparer(ct))
            return new IrSpecOp(loc, Sorted.NullComparer, []) { Type = ct, MachineArgs = true };
        diagnostics.Unsupported(loc, $"`default` at type `{type}`");
        return new IrLiteral(loc, null);
    }

    private IrExpr LowerIdentifier(IdentifierNameSyntax node, IrLoc loc)
    {
        var symbol = model.GetSymbolInfo(node).Symbol;
        if (NominalCaptures.TryGetValue(node.Identifier.ValueText, out var nominal))
        {
            if (_nominalArgumentLowering) return nominal;
            diagnostics.Error("PALCS0866", loc,
                "A retained nominal value cannot escape as an ordinary class pointer; use installed observations or a checked helper ABI.");
            return new IrLiteral(loc, null);
        }
        if (SpecPosition &&
            symbol is IParameterSymbol { Name: SpecBinder.ResultParameter, Type: INamedTypeSymbol { TypeKind: TypeKind.Struct } resultRecord } resultParameter &&
            IsShim(resultParameter.ContainingSymbol) &&
            Borrow is { ViewBase: not null } sourceView && Borrowing.IsBorrowing(resultRecord, known))
            return new IrResult(loc) { Type = BorrowedOwners.Type(resultRecord, sourceView.Struct, known) };
        if (GhostStorage.Is(symbol, known))
        {
            if (!SpecPosition)
            {
                diagnostics.Error("PALCS0771", loc, "A [GhostField] can only be read in erased proof/specification contexts.");
                return new IrLiteral(loc, null);
            }
            if (BorrowedIdentifier(symbol, node, loc) is { } borrowedGhost) return borrowedGhost;
            if (ClassMembers.Contains(symbol!.Name)) return new IrVar(loc, symbol.Name);
            return new IrField(loc, known.IsPlainLike(symbol!.ContainingType)
                ? RegionThis(loc, symbol.ContainingType) : new IrVar(loc, Names.This), symbol.Name);
        }

        // A postcondition's `Result` is a parameter of the generated shim, not a name in
        // the user's program; it denotes the value the method returns.
        if (symbol is IParameterSymbol { Name: SpecBinder.ResultParameter } p &&
            p.ContainingSymbol.Name.StartsWith(SpecBinder.ShimMethodPrefix, StringComparison.Ordinal))
            // R30.29. A snapshot method's `Result` is what the reference it returns refers to.
            return SnapshotResult is { } snapshotResult
                ? Deref(new IrResult(loc) { Type = snapshotResult })
                : new IrResult(loc);

        // R17.10. Inside a span wrapper's member, its span is the receiver.
        if (known.IsWrappedSpan(symbol) || known.IsWrappedSpanGetter(symbol)) return new IrVar(loc, Names.This);

        // R28.2. Inside a borrowing struct's member.
        if (BorrowedIdentifier(symbol, node, loc) is { } borrowed) return borrowed;

        // R21.3. A pattern variable is the expression it was bound to.
        // R24.8/R24.9. So is a `ref` local, and a parameter of an inlined `ref` method.
        if (symbol is ILocalSymbol or IParameterSymbol or IFieldSymbol && _patternBindings.TryGetValue(symbol, out var bound)) return bound;
        if (symbol is ILocalSymbol && _lazyAliases.TryGetValue(symbol, out var lazy)) return lazy();
        if (symbol is IFieldSymbol ef && known.CaseConstructor(ef) is { } enumCtor)
            return new IrSpecOp(loc, enumCtor, []) { EnumCase = true };

        return symbol switch
        {
            IParameterSymbol cp when ContextNames.TryGetValue(cp.Name, out var cf) &&
                cp.ContainingSymbol.Name.StartsWith(SpecBinder.ShimMethodPrefix, StringComparison.Ordinal) =>
                cf is IFieldSymbol { IsStatic: true } sf
                    ? StaticInitializer(sf, loc) ?? Unsupported(node, loc)
                    : new IrVar(loc, Declarations.ContextName(cf)),
            // R20.12a. A captured primary-constructor parameter, read by a method.
            IParameterSymbol { ContainingSymbol: IMethodSymbol { MethodKind: MethodKind.Constructor, ContainingType: { } powner } } pp
                when known.AnnotatedOnly && !known.HasModel(powner) &&
                     model.GetEnclosingSymbol(node.SpanStart) is IMethodSymbol { MethodKind: not MethodKind.Constructor } &&
                     Declarations.ContextFields(powner, model.Compilation, known)
                         .Contains(pp, SymbolEqualityComparer.Default) => ContextRead(pp),
            // R34.13. A `const` local is its value, as a `const` field is: read through a cell,
            // an arm reading it would leave Pulse's join generalising the cell afresh.
            ILocalSymbol { IsConst: true, HasConstantValue: true } lc => new IrLiteral(loc, lc.ConstantValue),
            IParameterSymbol or ILocalSymbol or IRangeVariableSymbol => new IrVar(loc, node.Identifier.ValueText),
            IFieldSymbol f when f.HasConstantValue => new IrLiteral(loc, f.ConstantValue),
            IFieldSymbol { IsStatic: true, IsReadOnly: true } shared
                when StaticInitializer(shared, loc) is { } inlined => inlined,
            IFieldSymbol or IPropertySymbol when ClassMembers.Contains(node.Identifier.ValueText) =>
                new IrVar(loc, node.Identifier.ValueText),
            IFieldSymbol { IsStatic: false, IsReadOnly: true, ContainingType: { } owner } f
                when known.AnnotatedOnly && !known.HasModel(owner) &&
                     Declarations.ContextFields(owner, model.Compilation, known)
                         .Contains(f, SymbolEqualityComparer.Default) => ContextRead(f),
            IFieldSymbol { IsStatic: false } ownField when ObjectFields.Contains(node.Identifier.ValueText) =>
                new IrField(loc, known.IsPlainLike(ownField.ContainingType)
                    ? RegionThis(loc, ownField.ContainingType) : new IrVar(loc, Names.This), node.Identifier.ValueText),
            // R27.16. A region object's auto-property, read on the implicit receiver.
            IPropertySymbol { IsStatic: false } rp when known.IsPlainLike(rp.ContainingType) &&
                                                         ObjectFields.Contains(node.Identifier.ValueText) =>
                new IrField(loc, RegionThis(loc, rp.ContainingType), node.Identifier.ValueText),
            // R9.20a. `Span` and `this.Span` are the same reference, so they lower to the
            // same node -- writing the receiver out is a style choice, and §7.2 requires
            // that style choices do not reach the emitter.
            IPropertySymbol rcp when known.IsPlainLike(rcp.ContainingType) &&
                                     ComputedRead(rcp, loc, RegionThis(loc, rcp.ContainingType)) is { } rcall => rcall,
            IPropertySymbol { GetMethod: { } selfGetter } when BorrowingSelfCall(selfGetter, [], loc) is { } selfRead
                => selfRead,
            // R34.24. In a constructor, a getter that returns a field is that field's read.
            IPropertySymbol fp when !SpecPosition && FieldGetter(fp, node) is { } gotten
                => new IrField(loc, new IrVar(loc, Names.This), gotten),
            IPropertySymbol prop when ComputedRead(prop, loc, new IrVar(loc, Names.This)) is { } call
                => call,
            _ => Unsupported(node, loc),
        };
    }

    /// <summary>
    /// R34.24. The field a property of the constructor's own class reads, when its getter is
    /// exactly <c>return f;</c> or <c>=&gt; f</c> for an instance field <c>f</c> of the
    /// representation, and the property is neither virtual nor a specification member.
    /// </summary>
    private string? FieldGetter(IPropertySymbol prop, SyntaxNode at)
    {
        if (prop is not { IsStatic: false, IsVirtual: false, IsOverride: false, IsAbstract: false, GetMethod: { } getter } ||
            model.GetEnclosingSymbol(at.SpanStart) is not IMethodSymbol { MethodKind: MethodKind.Constructor } ctor ||
            !SymbolEqualityComparer.Default.Equals(prop.ContainingType, ctor.ContainingType) ||
            Declarations.Has(prop, known.SpecAttribute) || Declarations.Has(prop, known.ModelAttribute))
            return null;
        if (getter.DeclaringSyntaxReferences is not [var reference]) return null;
        var returned = reference.GetSyntax() switch
        {
            AccessorDeclarationSyntax { ExpressionBody.Expression: var e } => e,
            AccessorDeclarationSyntax { Body.Statements: [ReturnStatementSyntax { Expression: { } e }] } => e,
            ArrowExpressionClauseSyntax { Expression: var e } => e,
            _ => null,
        };
        if (returned is MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax } thisAccess)
            returned = thisAccess.Name;
        if (returned is not IdentifierNameSyntax id) return null;
        var getterModel = model.Compilation.Model(returned.SyntaxTree);
        return getterModel.GetSymbolInfo(id).Symbol is IFieldSymbol { IsStatic: false } f &&
               SymbolEqualityComparer.Default.Equals(f.ContainingType, prop.ContainingType) &&
               ObjectFields.Contains(f.Name)
            ? f.Name
            : null;
    }

    /// <summary>
    /// R9.20a. A read of a computed property, in an executable position, is the call its
    /// getter is: <c>g.Span</c> and <c>g.Span()</c> produce identical Pulse. In a
    /// specification this returns <c>null</c>, because a contract reads the model and a
    /// computed property is code over the representation, exactly as a method is.
    /// </summary>
    private IrCall? ComputedRead(IPropertySymbol prop, IrLoc loc, IrExpr receiver)
    {
        if (SpecPosition) return null;
        if (prop.GetMethod is not { } getter) return null;
        if (Declarations.Has(prop, known.SpecAttribute)) return null;
        if (Declarations.Has(prop, known.ModelAttribute)) return null;
        if (Declarations.KindOf(getter, known) is null) return null;
        // R28.6. A borrowing member is called only as R29.4's self-call.
        if (Borrowing.IsMember(getter, known)) return null;

        return new IrCall(loc, Naming.Of(getter), [receiver])
        {
            Kind = CalleeKind.Method,
            ResultType = known.MapReturnType(prop.Type),
            HasReceiver = true,
            ParamTypes = Declarations.ParamTypes(getter, known, true),
            TypeArguments = known.TypeArguments(getter),
            MutatesReceiver = false,
        };
    }

    /// <summary>
    /// R22.21. <c>P = v</c>, for a property with a translated setter, is the call the
    /// setter is, as R9.20a's read is the getter's.
    /// </summary>
    public IrCall? ComputedWrite(AssignmentExpressionSyntax node, IrLoc loc)
    {
        if (SpecPosition || !node.IsKind(SyntaxKind.SimpleAssignmentExpression)) return null;
        // R35.10. `x[k] = v` through a translated class indexer is the call its setter is,
        // as R27.40's read is the getter's.
        if (node.Left is ElementAccessExpressionSyntax { ArgumentList.Arguments: [var ixArg] } ea &&
            model.GetTypeInfo(ea.Expression).Type is { TypeKind: TypeKind.Class } &&
            model.GetSymbolInfo(ea).Symbol is IPropertySymbol { IsIndexer: true, SetMethod: { } itemSetter } &&
            known.SpecOpName((IPropertySymbol)model.GetSymbolInfo(ea).Symbol!) is null &&
            !Declarations.Has(model.GetSymbolInfo(ea).Symbol!, known.SpecAttribute) &&
            !Declarations.Has(model.GetSymbolInfo(ea).Symbol!, known.ModelAttribute) &&
            Declarations.KindOf(itemSetter, known) is not null && !Borrowing.IsMember(itemSetter, known))
        {
            IrExpr ixReceiver = ea.Expression is ThisExpressionSyntax
                ? new IrVar(loc, Names.This) { Type = Enclosing(node) }
                : Lower(ea.Expression);
            return new IrCall(loc, Naming.Of(itemSetter),
                [ixReceiver, ToDeclared(Lower(ixArg.Expression), known.MapType(itemSetter.Parameters[0].Type)),
                 ToDeclared(Lower(node.Right), known.MapType(itemSetter.Parameters[1].Type))])
            {
                Kind = CalleeKind.Method,
                ResultType = known.MapReturnType(itemSetter.ReturnType),
                HasReceiver = true,
                ParamTypes = Declarations.ParamTypes(itemSetter, known, true),
                TypeArguments = known.TypeArguments(itemSetter),
                MutatesReceiver = !Declarations.IsReadOnly(itemSetter, model.Compilation, known),
            };
        }
        if (model.GetSymbolInfo(node.Left).Symbol is not IPropertySymbol { IsIndexer: false } prop) return null;
        if (prop.SetMethod is not { } setter) return null;
        // An auto-property's setter has no body to translate: R3.4 reads the property as
        // the field it is backed by, so the write is a field write.
        if (setter.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is
            AccessorDeclarationSyntax { Body: null, ExpressionBody: null }) return null;
        if (Declarations.Has(prop, known.SpecAttribute) || Declarations.Has(prop, known.ModelAttribute)) return null;
        if (Declarations.KindOf(setter, known) is null) return null;
        IrExpr receiver = node.Left switch
        {
            IdentifierNameSyntax => new IrVar(loc, Names.This) { Type = Enclosing(node) },
            MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax } =>
                new IrVar(loc, Names.This) { Type = Enclosing(node) },
            MemberAccessExpressionSyntax m => Lower(m.Expression),
            _ => new IrLiteral(loc, null),
        };
        if (receiver is IrLiteral) return null;
        return new IrCall(loc, Naming.Of(setter), [receiver, ToDeclared(Lower(node.Right), known.MapType(setter.Parameters[0].Type))])
        {
            Kind = CalleeKind.Method,
            ResultType = known.MapReturnType(setter.ReturnType),
            HasReceiver = true,
            ParamTypes = Declarations.ParamTypes(setter, known, true),
            TypeArguments = known.TypeArguments(setter),
            MutatesReceiver = !Declarations.IsReadOnly(setter, model.Compilation, known),
        };
    }

    private IrExpr LowerMemberAccess(MemberAccessExpressionSyntax node, IrLoc loc)
    {
        var symbol = model.GetSymbolInfo(node).Symbol;
        var receiverType = model.GetTypeInfo(node.Expression).Type;
        if (GhostStorage.Is(symbol, known))
        {
            if (!SpecPosition)
            {
                diagnostics.Error("PALCS0771", loc, "A [GhostField] can only be read in erased proof/specification contexts.");
                return new IrLiteral(loc, null);
            }
            if (BorrowedMember(node, symbol, loc) is { } borrowedGhost) return borrowedGhost;
            if (node.Expression is ThisExpressionSyntax)
            {
                if (ClassMembers.Contains(symbol!.Name)) return new IrVar(loc, symbol.Name);
                return new IrField(loc, known.IsPlainLike(symbol!.ContainingType)
                    ? RegionThis(loc, symbol.ContainingType) : new IrVar(loc, Names.This), symbol.Name);
            }
            return new IrField(loc, Lower(node.Expression), symbol!.Name);
        }
        // R27.51. An interface's property read off an object of a class translated at its
        // exact type is the class's implementation of it.
        if (symbol is IPropertySymbol { IsStatic: false, ContainingType.TypeKind: TypeKind.Interface } ip &&
            ExactClassOf(node.Expression) is { } exactClass &&
            exactClass.FindImplementationForInterfaceMember(ip) is IPropertySymbol { ExplicitInterfaceImplementations.IsEmpty: true } impl)
        {
            symbol = impl;
            receiverType = exactClass;
        }

        // R17.10. A span wrapper's span, read off a wrapper, is the wrapper.
        if (known.IsWrappedSpan(symbol) || known.IsWrappedSpanGetter(symbol)) return Lower(node.Expression);
        if (NominalIteratorMember(node, symbol, loc) is { } nominalIteratorMember) return nominalIteratorMember;
        if (NominalMember(node, symbol, loc) is { } nominalMember) return nominalMember;
        if (Bcl.Member(symbol, loc) is { } bclMember) return bclMember;
        if (EnumerableMember(node, symbol, loc) is { } enumerableMember) return enumerableMember;
        // R28.2. The borrowed object, and its fields, inside a borrowing struct's member.
        if (HeldMember(node, symbol, loc) is { } heldMember) return heldMember;
        if (BorrowedMember(node, symbol, loc) is { } borrowedMember) return borrowedMember;
        // R25.1. `Comparer<T>.Default` is the default comparer at `T`.
        if (symbol is IPropertySymbol { IsStatic: true, Name: "Default" } dp &&
            Sorted.IsComparerSymbol(dp.ContainingType) &&
            known.TypeArguments(dp.ContainingType) is { Length: 1 } comparerArgs)
            return new IrSpecOp(loc, Sorted.Order + ".default_comparer", [])
                { TypeArgs = comparerArgs, Type = known.MapType(dp.Type) };
        // R26.8. A component of a pair, by name or as `Item1`/`Item2`, is a projection.
        if (symbol is IFieldSymbol { ContainingType.IsTupleType: true } component &&
            (component.CorrespondingTupleField ?? component).Name is "Item1" or "Item2" &&
            known.MapType(component.Type) is { } componentType)
            return new IrSpecOp(loc, (component.CorrespondingTupleField ?? component).Name == "Item1" ? "fst" : "snd",
                [Lower(node.Expression)]) { MachineArgs = true, Type = componentType };
        // R29.1. `kvp.Key` and `kvp.Value` are the pair's projections.
        if (symbol is IPropertySymbol { IsStatic: false, Name: "Key" or "Value" } kvpMember &&
            (WellKnown.IsKeyValuePair(kvpMember.ContainingType) || WellKnown.IsDictionaryEntry(kvpMember.ContainingType)) &&
            known.MapType(kvpMember.Type) is { } kvpComponent)
            return new IrSpecOp(loc, kvpMember.Name == "Key" ? "fst" : "snd",
                [Lower(node.Expression)]) { MachineArgs = true, Type = kvpComponent };
        // R21.8. A constant of a `[SpecType]` enum is its constructor.
        if (symbol is IFieldSymbol ef && known.CaseConstructor(ef) is { } enumCtor)
            return new IrSpecOp(loc, enumCtor, []) { EnumCase = true };
        // R21.5. A static member bound to an F* term is that term.
        if (symbol is IPropertySymbol { IsStatic: true } or IFieldSymbol { IsStatic: true } &&
            known.SpecOpName(symbol) is { } staticOp)
            // R24.20. A static member of a generic type (`EqualityComparer<T>.Default`)
            // depends on the type's arguments, which are the term's leading arguments.
            return new IrSpecOp(loc, staticOp, [])
            {
                ImplicitArguments = known.BindingImplicitArguments(symbol),
                TypeArgs = symbol.ContainingType is { IsGenericType: true } boundOwner
                    ? known.TypeArguments(boundOwner) : [],
                // R33.4. A bound member of a machine-integer type (`IntPtr.Size`) is a
                // machine integer, which a specification reads through `.v`.
                Type = known.MapType(symbol is IPropertySymbol bp ? bp.Type : ((IFieldSymbol)symbol).Type) is IrPrim { IsMachineInt: true } bt
                    ? bt : null,
                MachineValue = known.MapType(symbol is IPropertySymbol mp ? mp.Type : ((IFieldSymbol)symbol).Type) is IrPrim { IsMachineInt: true },
            };
        if (symbol is IFieldSymbol { IsStatic: true, IsReadOnly: true } shared &&
            StaticInitializer(shared, loc) is { } inlined)
            return inlined;

        // R14.1b. `g.Value` on a `Ghost<T>` is the ghost value, and is transparent — exactly
        // as `Ghost<T>` is transparent in a type (R14.1) and as a spec string, which is
        // bound against parameters already unwrapped, never has to write it at all. A
        // statement-position specification is an ordinary C# expression, so there `Ghost<T>`
        // is a real type and C# demands the projection; nothing about the *meaning* changes
        // when it is written, so nothing here does either.
        if (known.IsGhost(receiverType) && node.Name.Identifier.ValueText == "Value")
            return Lower(node.Expression);

        // R20.3. `x.HasValue` and `x.Value` on a `T?`. Reading `Value` obliges the
        // prover to show `HasValue`, which is what C#'s exception on a null makes it.
        if (receiverType is INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Nullable_T })
        {
            var op = node.Name.Identifier.ValueText switch
            {
                "HasValue" => OptionOpKind.HasValue,
                "Value" => OptionOpKind.Value,
                _ => (OptionOpKind?)null,
            };
            if (op is null) return Unsupported(node, loc);
            return new IrOptionOp(loc, op.Value, Lower(node.Expression));
        }

        // R20.4. A list's `Count` is an array's `Length`.
        if (WellKnown.IsListLike(receiverType) && node.Name.Identifier.ValueText == "Count")
            return new IrLength(loc, Lower(node.Expression));

        // R10.5. The ghost inductive types' observations. They are recognised by symbol,
        // before any class rule, because `SpecList<T>` is a struct and would otherwise
        // fall through to the struct-field rule.
        if (known.IsSpecList(receiverType))
        {
            var op = node.Name.Identifier.ValueText switch
            {
                "Length" => ListOpKind.Length,
                "IsEmpty" => ListOpKind.IsEmpty,
                "Head" => ListOpKind.Head,
                "Tail" => ListOpKind.Tail,
                _ => (ListOpKind?)null,
            };
            if (op is null) return Unsupported(node, loc);
            return new IrListOp(loc, op.Value, [Lower(node.Expression)]);
        }

        // R11.2. A member of a user-declared specification type. The receiver becomes the
        // first argument, which is the same rule for a property and for an instance
        // method, and the same rule a discriminator needs (F44).
        if (known.SpecTypeName(receiverType) is not null)
            return SpecMember(symbol, [NonNull(Lower(node.Expression))], node, loc);

        // `a.Length` on a real array is a pure function of the array (doc §3, R3.3).
        // R17.3. A span's `Length` is `Slice.len`, which is likewise pure and non-ghost, so
        // a counted loop over a span has an ordinary pure guard just as one over an array
        // does. `IrLength` covers both; the emitter picks the library by the operand's type.
        if (node.Name.Identifier.ValueText == "Length" &&
            (receiverType is IArrayTypeSymbol || known.IsAnySpan(receiverType)))
            return new IrLength(loc, Lower(node.Expression));

        // R17.7. Every *other* member of a span is refused here rather than left to fall
        // through to the struct-field rule below, which would project a field out of a
        // slot kind that has no fields. `Length`, the indexer, `Slice` and `AsSpan` are the
        // whole of §17's surface.
        if (known.IsAnySpan(receiverType))
            return SpanUnsupported($"Span<T>.{node.Name.Identifier.ValueText}", loc);

        // `s.Length` on a ghost sequence is `Seq.length`.
        if (node.Name.Identifier.ValueText == "Length" && known.IsSeq(receiverType))
            return new IrSeqOp(loc, SeqOpKind.Length, [Lower(node.Expression)]);

        if (symbol is IFieldSymbol { HasConstantValue: true } konst)
            return new IrLiteral(loc, konst.ConstantValue);

        // R22.18. `Array.MaxLength` is a property only so that the runtime may change it;
        // the value is documented, 0x7FFFFFC7, and it is that literal.
        if (symbol is IPropertySymbol { Name: "MaxLength", IsStatic: true } ml &&
            ml.ContainingType.SpecialType == SpecialType.System_Array)
            return new IrLiteral(loc, 0x7FFFFFC7);

        // R19.1. A field of an exception is a projection out of its payload.
        if (symbol is IFieldSymbol or IPropertySymbol && receiverType is INamedTypeSymbol rt &&
            (known.IsExceptionClass(rt) || known.IsSystemException(rt)))
        {
            if (!known.IsExceptionClass(symbol.ContainingType))
            {
                diagnostics.Error("PALCS0611", loc,
                    $"`{node}` reads a member of `System.Exception`. Only the fields an exception " +
                    "class of the program declares are modelled (doc/translation.md R19.1).");
                return new IrLiteral(loc, null);
            }
            return new IrField(loc, Lower(node.Expression), node.Name.Identifier.ValueText);
        }

        if (symbol is IFieldSymbol or IPropertySymbol &&
            (receiverType?.TypeKind == TypeKind.Struct || Borrowing.IsBorrowingClass(receiverType, known)))
            return new IrField(loc, Lower(node.Expression), node.Name.Identifier.ValueText);

        // `this.f` and a bare `f` are the same reference, so they must lower to the same
        // node: writing the receiver out is a style choice, and §7.2 requires that style
        // choices do not reach the emitter. Which node that is depends on where we are —
        // a class-level clause binds fields directly, a method body reaches them through
        // the box — and both cases are decided exactly as they are for the bare name.
        if (node.Expression is ThisExpressionSyntax && symbol is IFieldSymbol or IPropertySymbol)
        {
            var member = node.Name.Identifier.ValueText;
            if (ClassMembers.Contains(member)) return new IrVar(loc, member);
            if (symbol is IFieldSymbol { IsStatic: false } ownField && ObjectFields.Contains(member))
                return new IrField(loc, known.IsPlainLike(ownField.ContainingType)
                    ? RegionThis(loc, ownField.ContainingType) : new IrVar(loc, Names.This), member);
        }

        // R12.3. A field of a `[Plain]` class. There is no model to read instead and no
        // `[Spec]` member to prefer, because §12 derived nothing: the representation is all
        // there is, so a field read is the only thing this can mean. Whether the read is
        // *owned* is settled by the user's predicate when the emitter checks the window,
        // not here.
        // R27.3. A `[Region]` class's auto-property is a field like any other (R12.1).
        if (receiverType is INamedTypeSymbol { TypeKind: TypeKind.Class } plain
            && known.IsPlainLike(plain.OriginalDefinition)
            && (symbol is IFieldSymbol { IsStatic: false } ||
                symbol is IPropertySymbol { IsStatic: false } autoProp &&
                autoProp.ContainingType.OriginalDefinition.GetMembers().OfType<IFieldSymbol>()
                    .Any(f => SymbolEqualityComparer.Default.Equals(f.AssociatedSymbol, autoProp.OriginalDefinition))))
            return new IrField(loc, Lower(node.Expression), node.Name.Identifier.ValueText);

        // R27.16. A region object's computed property is a call, as R9.20a's is.
        if (receiverType is INamedTypeSymbol { TypeKind: TypeKind.Class } regionOwner &&
            known.IsPlainLike(regionOwner) && symbol is IPropertySymbol rprop &&
            ComputedRead(rprop, loc, Lower(node.Expression)) is { } rcall)
            return rcall;

        // R27.44. In a method body of the class, a field of *another* object of the same
        // class (a parameter or local) is read through that object's own invariant, which
        // the emitter opens around the read.
        if (!SpecPosition && symbol is IFieldSymbol { IsStatic: false } peerField &&
            ObjectFields.Contains(peerField.Name) &&
            (node.Expression is IdentifierNameSyntax ||
             ExplicitPlainParameter(node.Expression)) &&
            receiverType is INamedTypeSymbol peerType &&
            (SymbolEqualityComparer.Default.Equals(peerType.OriginalDefinition, peerField.ContainingType.OriginalDefinition) ||
             ExplicitPlainParameter(node.Expression) &&
             Subclasses.AliasBase(peerType, known) is { } representation &&
             SymbolEqualityComparer.Default.Equals(representation, peerField.ContainingType)))
            return new IrField(loc, Lower(node.Expression), peerField.Name) { Peer = true };

        if (symbol is IFieldSymbol { IsStatic: false } openField && OpenFields.Contains(openField.Name) &&
            node.Expression is IdentifierNameSyntax { Identifier.ValueText: Names.This })
            return new IrField(loc, new IrVar(loc, Names.This), openField.Name);

        // R31.11. In a ring node's member, a field of the owner its back pointer names
        // (`list!.head`, `@this.list!.head` in a contract): the member is given the owner's
        // box, and the emitter reads the field through the pointer, or off the
        // representation the owner is held at.
        if (symbol is IFieldSymbol { IsStatic: false } ownerField &&
            Unbanged(node.Expression) is var back &&
            back is IdentifierNameSyntax or MemberAccessExpressionSyntax
            {
                Expression: ThisExpressionSyntax or IdentifierNameSyntax { Identifier.ValueText: Names.This },
            } &&
            model.GetSymbolInfo(back).Symbol is IFieldSymbol { IsStatic: false, ContainingType: { } backOwner } &&
            known.IsRegionClass(backOwner) && receiverType is INamedTypeSymbol { TypeKind: TypeKind.Class } ownerClass &&
            !known.IsRegionClass(ownerClass))
            return new IrField(loc, Lower(node.Expression), ownerField.Name);

        // R3.9c: reading a member off an object. Only a [Spec] member is readable, because
        // a caller holds the model and nothing else; a field read here would be a fact
        // about the representation, which no caller can see.
        if (receiverType is INamedTypeSymbol { TypeKind: TypeKind.Class } owner && known.HasModel(owner))
        {
            // R9.19. The *declaring* class, which at depth three need not be the receiver's
            // static type: `q.TheArea` reads a `Shape` member off a `Quadrilateral`. The
            // observation belongs to the class that declares it, and getting from the
            // receiver's model to that class's is R9.6's forgetting, which the spec emitter
            // composes. Recording the static type here instead would name a spec function
            // that does not exist.
            // R10.5. Reading the `[Model]` member off a reference *is* the model — that
            // is what the model member means. It is how a recursive class's abstraction
            // names its sub-model (`next.Items`), and it is sound anywhere: the model is
            // exactly what a caller holds.
            if (symbol is not null && Declarations.Has(symbol, known.ModelAttribute))
                return Lower(node.Expression);

            if (symbol is not null && Declarations.Has(symbol, known.SpecAttribute))
            {
                if (ReceiverObservations.IsIdentity(symbol, known))
                {
                    // Held/view dispatch has already selected an override above.
                    // Never treat the model binder as a reference.
                    var receiver = Lower(node.Expression);
                    if (SpecPosition && ClassMembers.IsEmpty)
                    {
                        if (receiver is IrVar { Type: IrClassType { Nullable: false } } identity)
                            return new IrRefOf(loc, identity.Name) { Type = identity.Type };
                        if (receiver is IrRefOf ||
                            receiver is IrField { Type: IrClassType { Nullable: false }, Receiver.Type: IrNamedType })
                            return receiver;
                    }
                    diagnostics.Unsupported(loc,
                        "A receiver-identity observation without a concrete non-null object reference");
                    return new IrLiteral(loc, null);
                }
                return new IrObserve(
                    loc, symbol.ContainingType?.Name ?? owner.Name,
                    node.Name.Identifier.ValueText, Lower(node.Expression));
            }

            // R10.8. A recursive class's fields *are* reachable from outside it, because
            // the window R10.7 opens is one the client's own null test opened: `elim_cons`
            // hands back the head cell, so between the test and the end of the branch the
            // representation is as available to a client as it is to a method of the class.
            // This is the C# a linked list is actually written in — the traversal is not a
            // method of the node, and the node's fields are `internal` for exactly this
            // reason. Outside a window the emitter refuses (PALCS0567); it does not have to
            // be refused here, because the reference is still an `option` there and there
            // is nothing to project.
            if (symbol is IFieldSymbol { IsStatic: false } && WellKnown.IsRecursive(owner))
                return new IrField(loc, Lower(node.Expression), node.Name.Identifier.ValueText);

            // R9.20a. In an executable position a computed property read *is* a call:
            // `r.Doubled` and `r.Doubled()` produce the same Pulse, which is what §7.2
            // requires of a style choice. In a specification it is not, and falls through
            // to PALCS0523 below: a contract reads the model, and a computed property is
            // code over the representation, exactly as an ordinary method is.
            if (symbol is IPropertySymbol { GetMethod: { } selfGetter } && node.Expression is ThisExpressionSyntax &&
                BorrowingSelfCall(selfGetter, [], loc) is { } selfRead)
                return selfRead;
            if (symbol is IPropertySymbol prop
                && ComputedRead(prop, loc, Lower(node.Expression)) is { } call)
                return call;

            diagnostics.Error("PALCS0523", loc,
                $"`{node.Name.Identifier.ValueText}` is not a `[Spec]` member of `{owner.Name}`, so a " +
                "contract cannot read it. A caller holds the object's model, not its fields — widen the " +
                "model and expose the quantity as a `[Spec]` member.");
            return new IrLiteral(loc, null);
        }

        return Unsupported(node, loc);
    }

    private IrExpr LowerElementAccess(ElementAccessExpressionSyntax node, IrLoc loc)
    {
        if (node.ArgumentList.Arguments.Count != 1)
        {
            diagnostics.Unsupported(loc, "Multi-dimensional indexing");
            return new IrLiteral(loc, null);
        }

        var receiverType = model.GetTypeInfo(node.Expression).Type;

        // R17.5. `s[i..j]` is a window, and it reaches here as an element access whose one
        // argument is a range. It borrows exactly as `s.Slice(i, j - i)` does.
        //
        // The same syntax on an *array* is a different operation: `a[i..j]` calls
        // `RuntimeHelpers.GetSubArray`, which allocates and *copies*. It borrows nothing,
        // shares nothing, and must not be lowered to a window; R17.7 refuses it, and the
        // fall-through below reaches `Unsupported` for it.
        if (node.ArgumentList.Arguments[0].Expression is RangeExpressionSyntax range)
        {
            if (!known.IsAnySpan(receiverType)) return SpanUnsupported("a[i..j]", loc);
            return LowerRangeWindow(node.Expression, range, loc);
        }

        // R20.7. A `[SpecOp]` indexer read is an application of its function, receiver
        // first, as a `[SpecOp]` method's is.
        if (model.GetSymbolInfo(node).Symbol is IPropertySymbol { IsIndexer: true } indexer &&
            known.SpecOpName(indexer) is not null)
            return SpecMember(indexer,
                [NonNull(Lower(node.Expression)), Lower(node.ArgumentList.Arguments[0].Expression)],
                node, loc);

        var receiver = Lower(node.Expression);
        var index = Lower(node.ArgumentList.Arguments[0].Expression);


        if (known.IsSpecList(receiverType))
            return new IrListOp(loc, ListOpKind.Index, [receiver, index]);

        if (known.IsSeq(receiverType)) return new IrSeqOp(loc, SeqOpKind.Index, [receiver, index]);
        // R27.40. A read through a translated class indexer, in code, is the call its getter
        // is (as R9.20a's computed property read is): `list[i]` is `List.get_Item(list, i)`.
        if (!SpecPosition && receiverType is { TypeKind: TypeKind.Class } &&
            model.GetSymbolInfo(node).Symbol is IPropertySymbol { IsIndexer: true, GetMethod: { } itemGetter } &&
            Declarations.KindOf(itemGetter, known) is not null && !Borrowing.IsMember(itemGetter, known))
            return new IrCall(loc, Naming.Of(itemGetter), [receiver, index])
            {
                Kind = CalleeKind.Method,
                ResultType = known.MapReturnType(itemGetter.ReturnType),
                HasReceiver = true,
                ParamTypes = Declarations.ParamTypes(itemGetter, known, true),
                TypeArguments = known.TypeArguments(itemGetter),
                MutatesReceiver = false,
            };
        // R24.16. C# indexes an array by any integer type; the element is the one at that
        // value, so a `uint` index is the `int` it equals, which the bounds check shows.
        if (receiverType is IArrayTypeSymbol &&
            model.GetTypeInfo(node.ArgumentList.Arguments[0].Expression).Type?.SpecialType is
                SpecialType.System_UInt32 or SpecialType.System_Int64 or SpecialType.System_UInt64 or SpecialType.System_IntPtr or SpecialType.System_UIntPtr)
            index = new IrConvert(loc, IrPrim.Int, index) { Type = IrPrim.Int };
        return new IrElement(loc, receiver, index);
    }

    private IrExpr LowerBinary(BinaryExpressionSyntax node, IrLoc loc)
    {
        if (EnumerableEquality(node, loc) is { } enumerableEquality) return enumerableEquality;
        // R34.16. `c == null` / `c != null` on a `Comparison<T>`, which C# compares by the
        // delegate operator (its `null` converted to the comparer, R26.7), is R25.4's `is_null`.
        if (node.Kind() is SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression &&
            (node.Right.IsKind(SyntaxKind.NullLiteralExpression) ? node.Left
             : node.Left.IsKind(SyntaxKind.NullLiteralExpression) ? node.Right : null) is { } cmpTested &&
            Sorted.IsComparisonSymbol(model.GetTypeInfo(cmpTested).Type))
        {
            var test = Sorted.IsNull(loc, Lower(cmpTested));
            return node.IsKind(SyntaxKind.EqualsExpression) ? test : new IrUnary(loc, UnOp.Not, test) { Type = IrPrim.Bool };
        }
        // R26.1. `d == null` / `d != null` on a callable delegate asks the model whether the
        // reference is null.
        if (node.Kind() is SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression &&
            (node.Right.IsKind(SyntaxKind.NullLiteralExpression) ? node.Left
             : node.Left.IsKind(SyntaxKind.NullLiteralExpression) ? node.Right : null) is { } tested &&
            known.MapType(model.GetTypeInfo(tested).Type) is IrDelegateType { Callable: true } dt)
        {
            IrExpr isNull = new IrSpecOp(loc, $"Pulse.Lib.CSharp.Delegate.is_null{dt.Params.Length}", [Lower(tested)])
                { Type = IrPrim.Bool, MachineArgs = true };
            return node.IsKind(SyntaxKind.EqualsExpression)
                ? isNull
                : new IrUnary(loc, UnOp.Not, isNull) { Type = IrPrim.Bool };
        }

        var op = node.Kind() switch
        {
            SyntaxKind.AddExpression => BinOp.Add,
            SyntaxKind.SubtractExpression => BinOp.Sub,
            SyntaxKind.MultiplyExpression => BinOp.Mul,
            SyntaxKind.DivideExpression => BinOp.Div,
            SyntaxKind.ModuloExpression => BinOp.Rem,
            SyntaxKind.LogicalAndExpression => BinOp.And,
            SyntaxKind.LogicalOrExpression => BinOp.Or,
            SyntaxKind.BitwiseAndExpression => BinOp.BitAnd,
            SyntaxKind.BitwiseOrExpression => BinOp.BitOr,
            SyntaxKind.ExclusiveOrExpression => BinOp.BitXor,
            SyntaxKind.LeftShiftExpression => BinOp.Shl,
            SyntaxKind.RightShiftExpression => BinOp.Shr,
            SyntaxKind.EqualsExpression => BinOp.Eq,
            SyntaxKind.NotEqualsExpression => BinOp.Ne,
            SyntaxKind.LessThanExpression => BinOp.Lt,
            SyntaxKind.LessThanOrEqualExpression => BinOp.Le,
            SyntaxKind.GreaterThanExpression => BinOp.Gt,
            SyntaxKind.GreaterThanOrEqualExpression => BinOp.Ge,
            _ => (BinOp?)null,
        };

        if (node.IsKind(SyntaxKind.CoalesceExpression)) return LowerCoalesce(node, loc);
        // R21.5. A user-defined operator bound to an F* function is an application of it.
        if (model.GetSymbolInfo(node).Symbol is IMethodSymbol { MethodKind: MethodKind.UserDefinedOperator } uop &&
            known.SpecOpName(uop) is { } opName)
            return new IrSpecOp(loc, opName, [NonNull(Lower(node.Left)), NonNull(Lower(node.Right))])
            {
                ParamTypes = Declarations.ParamTypes(uop, known, receiver: false),
            };
        if (op is BinOp.Eq or BinOp.Ne &&
            model.GetSymbolInfo(node).Symbol is IMethodSymbol { MethodKind: MethodKind.UserDefinedOperator } equality &&
            Declarations.Has(equality.ContainingType.OriginalDefinition, known.PlainAttribute))
            return Unsupported(node, loc);
        if (op is null) return Unsupported(node, loc);
        var left = Lower(node.Left);
        var right = Lower(node.Right);
        // R20.11. `x == null` compares with the `None` of `x`'s own option type: C# types
        // the `null` of a reference comparison as `object`, which has no translation.
        if (op is BinOp.Eq or BinOp.Ne)
        {
            // R25.4. A type parameter or a comparer is null when `is_null` says so.
            if ((right is IrNull && Sorted.HasOpaqueNull(left.Type)) ||
                (left is IrNull && Sorted.HasOpaqueNull(right.Type)))
            {
                var test = Sorted.IsNull(loc, right is IrNull ? left : right);
                return op is BinOp.Eq ? test : new IrUnary(loc, UnOp.Not, test) { Type = IrPrim.Bool };
            }
            // R27.46. An `[Exactly]` parameter (or a local naming it) is not null.
            if ((right is IrNull && ExactOperand(node.Left)) || (left is IrNull && ExactOperand(node.Right)))
                return new IrLiteral(loc, op is BinOp.Ne) { Type = IrPrim.Bool };
            // R27.53. A reference at a non-nullable type of a class translated with no null
            // value (neither recursive, R10.8, nor a region's, R27.3) is an object of it.
            if ((right is IrNull && NeverNull(node.Left, left)) || (left is IrNull && NeverNull(node.Right, right)))
                return new IrLiteral(loc, op is BinOp.Ne) { Type = IrPrim.Bool };
            // R27.50. A reference R27.46 decided to be `null`, compared with `null`.
            if (left is IrNull && right is IrNull &&
                (left.Type is IrClassType { Nullable: true } || right.Type is IrClassType { Nullable: true }))
                return new IrLiteral(loc, op is BinOp.Eq) { Type = IrPrim.Bool };
            // R27.47. Two comparers are the same object when their values are equal.
            if (!SpecPosition && left is not IrNull && right is not IrNull &&
                Sorted.IsComparerSymbol(model.GetTypeInfo(node.Left).Type) &&
                Sorted.IsComparerSymbol(model.GetTypeInfo(node.Right).Type))
            {
                var same = new IrSpecOp(loc, Sorted.Identity + ".same", [left, right]) { Type = IrPrim.Bool, MachineArgs = true };
                return op is BinOp.Eq ? same : new IrUnary(loc, UnOp.Not, same) { Type = IrPrim.Bool };
            }
            if (right is IrNull && right.Type is not IrOptionType && left.Type is IrOptionType lt)
                right = right with { Type = lt };
            else if (left is IrNull && left.Type is not IrOptionType && right.Type is IrOptionType rt)
                left = left with { Type = rt };
            // R30.21. A nullable reference compared with a non-null one of its type
            // (`comparer != EqualityComparer<T>.Default`): the non-null one is `Some`. Two
            // types bound to one F* type (`IEqualityComparer<T>`, `EqualityComparer<T>`) agree.
            // An oblivious type (in a specification string, say) is an `option` only by R20.9's
            // default, which F* may see through; only a declared `?` makes it one here.
            else if (left is not IrNull && right is not IrNull && DeclaredNullable(node.Left) &&
                     left.Type is IrOptionType lo && right.Type is { } rty && rty is not IrOptionType && BoundAlike(lo.Inner, rty))
                right = new IrOptionOp(loc, OptionOpKind.Some, right) { Type = lo };
            else if (left is not IrNull && right is not IrNull && DeclaredNullable(node.Right) &&
                     right.Type is IrOptionType ro && left.Type is { } lty && lty is not IrOptionType && BoundAlike(ro.Inner, lty))
                left = new IrOptionOp(loc, OptionOpKind.Some, left) { Type = ro };
        }
        return new IrBinary(loc, op.Value, left, right)
        {
            Wraps = op is BinOp.Add or BinOp.Sub or BinOp.Mul or BinOp.Shl && InWrappingMethod(node),
        };
    }

    /// <summary>
    /// R27.51. The class an <c>[Exactly]</c> parameter is an object of, for the parameter
    /// or a pattern variable bound to it.
    /// </summary>
    private INamedTypeSymbol? ExactClassOf(ExpressionSyntax e)
    {
        e = Unparenthesized(e);
        var p = model.GetSymbolInfo(e).Symbol switch
        {
            IParameterSymbol q => q,
            ILocalSymbol l when _patternBindings.TryGetValue(l, out var v) && v is IrVar iv &&
                                model.GetEnclosingSymbol(e.SpanStart) is IMethodSymbol m =>
                m.Parameters.FirstOrDefault(q => q.Name == iv.Name),
            _ => null,
        };
        return p is null ? null : FrontendPass.ExactParameter(p, model.Compilation, known);
    }

    /// <summary>
    /// R27.53. The expression's translation has no null: a non-nullable reference to a
    /// translated class whose representation has no null pointer.
    /// </summary>
    private bool NeverNull(ExpressionSyntax e, IrExpr lowered) =>
        lowered.Type is IrClassType { Nullable: false } &&
        model.GetTypeInfo(e).Type is INamedTypeSymbol { TypeKind: TypeKind.Class, NullableAnnotation: not NullableAnnotation.Annotated } t &&
        !WellKnown.IsRecursive(t.OriginalDefinition) && !known.IsPlainLike(t) &&
        // R31.13. A spec function declared to return `O?` may return null, whatever
        // nullable context the attribute string was bound in.
        !(model.GetSymbolInfo(e).Symbol is IMethodSymbol { OriginalDefinition.ReturnType.NullableAnnotation: NullableAnnotation.Annotated });

    /// <summary>R27.46. The expression is an <c>[Exactly]</c> parameter, or a local aliasing one.</summary>
    private bool ExactOperand(ExpressionSyntax e)
    {
        while (e is ParenthesizedExpressionSyntax pe) e = pe.Expression;
        switch (model.GetSymbolInfo(e).Symbol)
        {
            case IParameterSymbol p:
                return Declarations.Has(p, known.ExactlyAttribute);
            case ILocalSymbol l when _patternBindings.TryGetValue(l, out var v) && v is IrVar iv &&
                                     model.GetEnclosingSymbol(e.SpanStart) is IMethodSymbol m:
                return m.Parameters.Any(q => q.Name == iv.Name && Declarations.Has(q, known.ExactlyAttribute));
            default:
                return false;
        }
    }

    /// <summary>R22.14. The node sits in a method marked <c>[Wrapping]</c>.</summary>
    private bool InWrappingMethod(SyntaxNode node) =>
        model.GetEnclosingSymbol(node.SpanStart) is IMethodSymbol m &&
        Declarations.Has(m, known.WrappingAttribute) &&
        !node.Ancestors().Any(a => a.IsKind(SyntaxKind.CheckedExpression));

    /// <summary>
    /// R20.11. <c>a ?? b</c> evaluates <c>a</c> once, and <c>b</c> only when <c>a</c> is
    /// null: <c>let t = a in if Some? t then Some?.v t else b</c>, or <c>t</c> in the then
    /// branch when <c>b</c> is itself nullable.
    /// </summary>
    private IrExpr LowerCoalesce(BinaryExpressionSyntax node, IrLoc loc)
    {
        // R34.22. `e?.Count ?? b` on an enumerable argument, which is never null (R34.2):
        // `e.Count`, and `b` is not evaluated.
        if (node.Left is ConditionalAccessExpressionSyntax
            {
                WhenNotNull: MemberBindingExpressionSyntax { Name.Identifier.ValueText: "Count" }
            } countAccess &&
            IsEnumerableArgument(countAccess.Expression) &&
            known.MapType(model.GetTypeInfo(countAccess.Expression).Type) is IrEnumerableType { Collection: true })
            return new IrEnumOp(loc, EnumOpKind.Count, Lower(countAccess.Expression), []) { Type = IrPrim.Int };
        // R30.14 (subsumes R33.8). `a?.M ?? d` at a nullable array `a` with no effect is `a != null ? a.M : d`:
        // the array's null is a property of the reference (R24.7), not an option.
        if (Unparenthesized(node.Left) is ConditionalAccessExpressionSyntax { Expression: var arraySyntax } access &&
            model.GetTypeInfo(arraySyntax).Type is IArrayTypeSymbol)
        {
            var array = Lower(arraySyntax);
            if (!HasEffect(array))
            {
                var member = WithBound(array, arraySyntax, () => Lower(access.WhenNotNull));
                var otherwise = Lower(node.Right);
                var notNull = new IrBinary(loc, BinOp.Ne, array, new IrNull(loc) { Type = array.Type }) { Type = IrPrim.Bool };
                return new IrConditional(loc, notNull, member, otherwise) { Type = member.Type };
            }
        }
        var tested = Lower(node.Left);
        var fallback = Lower(node.Right);
        // R25.4. A comparer that may be null, with a fallback: `if is_null c then d else c`.
        if (Sorted.IsComparer(tested.Type) && !HasEffect(tested))
            return new IrConditional(loc, Sorted.IsNull(loc, tested), fallback, tested) { Type = tested.Type };
        if (tested.Type is not IrOptionType inner) return Unsupported(node, loc);

        var prelude = ImmutableArray.CreateBuilder<IrStmt>();
        var subject = tested;
        if (HasEffect(tested))
        {
            var name = Fresh("coalesce");
            prelude.Add(new IrLocalDecl(loc, name, inner, tested) { Immutable = true });
            subject = new IrVar(loc, name) { Type = inner };
        }

        // R33.25. C# types `a ?? b` as `a`'s underlying type when `b` converts to it:
        // `comparer ?? EqualityComparer<T>.Default` is an `IEqualityComparer<T>`.
        var resultType = fallback.Type is IrOptionType ? inner : inner.Inner ?? fallback.Type;
        IrExpr present = fallback.Type is IrOptionType
            ? subject
            : new IrOptionOp(loc, OptionOpKind.Value, subject) { Type = inner.Inner };
        var conditional = new IrConditional(loc,
            new IrOptionOp(loc, OptionOpKind.HasValue, subject) { Type = new IrPrim(PrimKind.Bool) },
            present, fallback) { Type = resultType };
        return prelude.Count == 0
            ? conditional
            : new IrStmtExpr(loc, prelude.ToImmutable(), conditional) { Type = resultType };
    }

    private IrExpr LowerPrefixUnary(PrefixUnaryExpressionSyntax node, IrLoc loc)
    {
        var op = node.Kind() switch
        {
            SyntaxKind.UnaryMinusExpression => UnOp.Neg,
            SyntaxKind.LogicalNotExpression => UnOp.Not,
            SyntaxKind.BitwiseNotExpression => UnOp.BitNot,
            SyntaxKind.UnaryPlusExpression => (UnOp?)null,
            _ => null,
        };

        if (node.IsKind(SyntaxKind.UnaryPlusExpression)) return Lower(node.Operand);
        if (node.IsKind(SyntaxKind.PreIncrementExpression))
            return Step(node.Operand, BinOp.Add, before: false, loc);
        if (node.IsKind(SyntaxKind.PreDecrementExpression))
            return Step(node.Operand, BinOp.Sub, before: false, loc);
        if (op is null) return Unsupported(node, loc);
        return new IrUnary(loc, op.Value, Lower(node.Operand));
    }

    /// <summary>
    /// R13.3. Lowers <c>x++</c>, <c>++x</c>, <c>x--</c> and <c>--x</c> in expression
    /// position to the write they perform paired with the value they produce.
    ///
    /// A specification is a description of a state, not a thing that runs, so an
    /// increment inside one is meaningless rather than merely unsupported.
    /// </summary>
    private IrExpr Step(ExpressionSyntax operand, BinOp op, bool before, IrLoc loc)
    {
        if (SpecPosition)
        {
            diagnostics.Error("PALCS0576", loc,
                "An increment or decrement cannot appear in a specification, which " +
                "describes a state rather than changing one.");
            return Lower(operand);
        }

        var target = LinearizeLValue(Lower(operand), out var hoisted);
        var stepped = new IrBinary(loc, op, target, new IrLiteral(loc, 1))
            { Type = target.Type, Wraps = Wraps(operand) };
        var write = new IrAssign(loc, target, stepped);
        var name = Fresh("step");
        var snapshot = new IrLocalDecl(loc, name, target.Type ?? stepped.Type!, target)
            { Immutable = true };
        var result = new IrVar(loc, name) { Type = target.Type };

        // Postfix reads before writing; prefix writes before reading. Both take a
        // snapshot, because the operand is a mutable cell whose contents the write
        // changes underneath any later mention of it. The hoisted parts of the L-value
        // come first: they are what the three copies below share.
        var prelude = before
            ? ImmutableArray.CreateRange<IrStmt>([.. hoisted, snapshot, write])
            : ImmutableArray.CreateRange<IrStmt>([.. hoisted, write, snapshot]);
        return new IrStmtExpr(loc, prelude, result) { Type = target.Type };
    }

    /// <summary>
    /// R26.11. <c>(x = e)</c> in expression position, for a local <c>x</c>: the write,
    /// then the value written, which is <c>x</c>'s new contents. This is the form a loop
    /// guard such as <c>while ((i = f(n)) &lt; size)</c> takes.
    /// </summary>
    private IrExpr LowerAssignmentValue(AssignmentExpressionSyntax node, IrLoc loc)
    {
        var target = Lower(node.Left);
        var write = new IrAssign(loc, target, Lower(node.Right));
        var name = Fresh("assigned");
        var snapshot = new IrLocalDecl(loc, name, target.Type!, target) { Immutable = true };
        return new IrStmtExpr(loc, [write, snapshot], new IrVar(loc, name) { Type = target.Type })
            { Type = target.Type };
    }

    /// <summary>R22.14. Whether an assignment target is a <c>[Wrapping]</c> field.</summary>
    public bool Wraps(ExpressionSyntax target) =>
        (model.GetSymbolInfo(target).Symbol is IFieldSymbol f &&
         Declarations.Has(f, known.WrappingAttribute)) || InWrappingMethod(target);

    /// <summary>
    /// <see cref="LinearizeLValue(IrExpr, ImmutableArray{IrStmt}.Builder)"/>, with the
    /// prelude returned rather than appended.
    /// </summary>
    public IrExpr LinearizeLValue(IrExpr lvalue, out ImmutableArray<IrStmt> prelude)
    {
        var builder = ImmutableArray.CreateBuilder<IrStmt>();
        var linear = LinearizeLValue(lvalue, builder);
        prelude = builder.ToImmutable();
        return linear;
    }

    /// <summary>
    /// R21.10. A non-null reference written to a nullable reference variable or
    /// returned at one: C# reports no conversion, nullability being an annotation on
    /// reference types, but the images differ, <c>T</c> and <c>option T</c>; the
    /// conversion is <c>Some</c>.
    /// </summary>
    /// <summary>
    /// R33.25. Two types are the same F* type: a spec type is its binding, so
    /// `EqualityComparer&lt;T&gt;` is `IEqualityComparer&lt;T&gt;` when both are bound to
    /// `Equality.comparer`, and its arguments compare element-wise.
    /// </summary>
    internal static bool SameType(IrType a, IrType b) =>
        a.Equals(b) ||
        a is IrUserSpecType x && b is IrUserSpecType y && x.FStar == y.FStar &&
        x.Args.Length == y.Args.Length && x.Args.Zip(y.Args, SameType).All(same => same) ||
        a is IrClassType c && b is IrClassType d &&
        c.Name == d.Name && c.Nullable == d.Nullable && c.Plain == d.Plain &&
        c.TypeArguments.Length == d.TypeArguments.Length &&
        c.TypeArguments.Zip(d.TypeArguments, SameType).All(same => same);

    public IrExpr ToDeclared(IrExpr value, IrType? declared) =>
        declared is IrOptionType option && value is not IrNull &&
        value.Type is { } type and not IrOptionType && SameType(type, option.Inner)
            ? new IrOptionOp(value.Loc, OptionOpKind.Some, value) { Type = option }
            : value;

    private bool DeclaredNullable(ExpressionSyntax e) =>
        model.GetTypeInfo(e).Type is { NullableAnnotation: NullableAnnotation.Annotated };

    /// <summary>
    /// Type equality that compares a bound type's arguments element by element (a record's
    /// <c>ImmutableArray</c> member compares by reference).
    /// </summary>
    private static bool BoundAlike(IrType a, IrType b) =>
        SameType(a, b) ||
        a is IrUserSpecType ua && b is IrUserSpecType ub && ua.FStar == ub.FStar &&
        ua.Args.Length == ub.Args.Length && ua.Args.Zip(ub.Args, (x, y) => SameType(x, y)).All(same => same);

    /// <summary>
    /// R10.5, R24.23. <c>e!</c> is transparent, but for an <c>option</c>: there C# types
    /// it at the non-nullable type, and the translation reads the value, <c>Some?.v</c>,
    /// whose refinement is the proof obligation that <c>e</c> is not null.
    /// </summary>
    private IrExpr SuppressNull(PostfixUnaryExpressionSyntax node, TypeInfo info)
    {
        var operand = Lower(node.Operand);
        return operand.Type is IrOptionType && known.MapType(info.Type) is { } t and not IrOptionType
            ? NonNull(operand)
            : operand;
    }

    /// <summary>
    /// R20.11. A read through a nullable reference is a read through its value: the
    /// <c>option</c> is unwrapped with <c>Some?.v</c>, whose refinement makes F* prove the
    /// reference non-null where it is read -- which is exactly C#'s
    /// <c>NullReferenceException</c>, ruled out.
    /// </summary>
    private static IrExpr NonNull(IrExpr receiver) =>
        receiver.Type is IrOptionType o
            ? new IrOptionOp(receiver.Loc, OptionOpKind.Value, receiver) { Type = o.Inner }
            : receiver;

    /// <summary>
    /// The receiver of a member named by <paramref name="callee"/>: the expression left of
    /// the dot, or, inside a <c>?.</c>, the non-null value it is testing.
    /// </summary>
    private IrExpr? Receiver(ExpressionSyntax callee) => callee switch
    {
        MemberAccessExpressionSyntax m => Lower(m.Expression),
        MemberBindingExpressionSyntax => _bound,
        _ => null,
    };

    private IrExpr? _bound;
    private ExpressionSyntax? BoundSyntax;

    /// <summary>
    /// R20.11. <c>a?.M</c> evaluates <c>a</c> once, and is <c>null</c> when it is and
    /// <c>a.M</c> otherwise: <c>let t = a in if Some? t then [Some] t.M else None</c>.
    /// The member is evaluated only on the branch where <c>a</c> is not null, so a call in
    /// it runs exactly when C# would run it.
    /// </summary>
    private IrExpr LowerConditionalAccess(ConditionalAccessExpressionSyntax node, IrLoc loc)
    {
        var resultType = known.MapType(model.GetTypeInfo(node).Type);
        var tested = Lower(node.Expression);
        // R31.6. `x?.F` on a region pointer, as a value, is `x != null ? x.F : null`: R27.29's
        // statement form, as an expression. The pointer is a value, so testing and reading it
        // read the same `x`; one with an effect would be evaluated twice, and is refused.
        if (known.IsRegionClass(model.GetTypeInfo(node.Expression).Type) &&
            tested.Type is IrClassType pointer && !HasEffect(tested) &&
            resultType is IrClassType { Nullable: true } or IrOptionType)
        {
            var bound = tested with { Type = pointer with { Nullable = false } };
            var read = WithBound(bound, node.Expression, () => Lower(node.WhenNotNull));
            if (resultType is IrOptionType && read.Type is not IrOptionType)
                read = new IrOptionOp(loc, OptionOpKind.Some, read) { Type = resultType };
            var test = new IrBinary(loc, BinOp.Ne, tested, new IrNull(loc) { Type = pointer with { Nullable = true } })
            {
                Type = IrPrim.Bool,
            };
            return new IrConditional(loc, test, read, new IrNull(loc) { Type = resultType }) { Type = resultType };
        }
        if (tested.Type is not IrOptionType inner || resultType is not IrOptionType result)
            return Unsupported(node, loc);

        var prelude = ImmutableArray.CreateBuilder<IrStmt>();
        var subject = tested;
        if (HasEffect(tested))
        {
            var name = Fresh("access");
            prelude.Add(new IrLocalDecl(loc, name, inner, tested) { Immutable = true });
            subject = new IrVar(loc, name) { Type = inner };
        }

        var (savedBound, savedSyntax) = (_bound, BoundSyntax);
        _bound = new IrOptionOp(loc, OptionOpKind.Value, subject) { Type = inner.Inner };
        BoundSyntax = node.Expression;
        IrExpr member;
        try { member = Lower(node.WhenNotNull); }
        finally { (_bound, BoundSyntax) = (savedBound, savedSyntax); }

        if (member.Type is not IrOptionType)
            member = new IrOptionOp(loc, OptionOpKind.Some, member) { Type = result };
        var conditional = new IrConditional(loc,
            new IrOptionOp(loc, OptionOpKind.HasValue, subject) { Type = new IrPrim(PrimKind.Bool) },
            member,
            new IrNull(loc) { Type = result }) { Type = result };
        return prelude.Count == 0
            ? conditional
            : new IrStmtExpr(loc, prelude.ToImmutable(), conditional) { Type = result };
    }

    /// <summary>
    /// R27.29. Runs <paramref name="body"/> with <c>?.</c>'s bound value set to
    /// <paramref name="bound"/>, as <see cref="LowerConditionalAccess"/> does for its member.
    /// </summary>
    public T WithBound<T>(IrExpr bound, ExpressionSyntax syntax, Func<T> body)
    {
        var (savedBound, savedSyntax) = (_bound, BoundSyntax);
        _bound = bound;
        BoundSyntax = syntax;
        try { return body(); }
        finally { (_bound, BoundSyntax) = (savedBound, savedSyntax); }
    }

    private int _steps;
    private string Fresh(string hint) => $"__pal_{hint}{_steps++}";

    /// <summary>
    /// R5.3. <c>x op= e</c> and <c>x++</c> are notations for <c>x = x op e</c>, and that
    /// expansion mentions the L-value <em>twice</em> — three times for the expression form,
    /// which also snapshots it. C# evaluates it exactly once (ECMA-334 §12.21, §12.18.3),
    /// so if any part of the L-value has an effect, the expansion is a different program
    /// from the one that runs, and what is proved is a theorem about that other program.
    ///
    /// <para>The remedy is the one R5.14 already applies to a <c>switch</c> scrutinee: the
    /// effectful part is evaluated once, into an immutable local, and every copy of the
    /// L-value names that local. Only an <em>index</em> is hoisted. An effectful array or
    /// receiver would have to be hoisted as a resource rather than a value — a move, not a
    /// binding — so it is refused instead, per §0 rule 3.</para>
    /// </summary>
    public IrExpr LinearizeLValue(IrExpr lvalue, ImmutableArray<IrStmt>.Builder prelude)
    {
        switch (lvalue)
        {
            case IrElement el:
                return el with
                {
                    Array = Opaque(el.Array, "array"),
                    Index = Hoist(el.Index, prelude),
                };

            case IrField f:
                return f with { Receiver = Opaque(f.Receiver, "receiver") };

            default:
                return Opaque(lvalue, "target");
        }

        // A part that cannot be hoisted must at least not be duplicated.
        IrExpr Opaque(IrExpr part, string what)
        {
            if (!HasEffect(part)) return part;
            diagnostics.Error("PALCS0578", part.Loc,
                $"The {what} of this compound assignment or increment has an effect, and " +
                "R5.3 expands the notation into an assignment that names the L-value twice. " +
                "Evaluating it twice is not the program C# runs, and pal-csharp will not " +
                "translate one program as another. Bind it to a local first.");
            return part;
        }
    }

    /// <summary>
    /// Binds <paramref name="index"/> to a fresh immutable local when it has an effect, so
    /// that the copies of the L-value around it share one evaluation.
    /// </summary>
    private IrExpr Hoist(IrExpr index, ImmutableArray<IrStmt>.Builder prelude)
    {
        if (!HasEffect(index)) return index;

        if (index.Type is not { } type)
        {
            diagnostics.Error("PALCS0578", index.Loc,
                "This index has an effect and no type pal-csharp can bind it at, so R5.3's " +
                "expansion would evaluate it twice. Bind it to a local first.");
            return index;
        }

        var name = Fresh("index");
        prelude.Add(new IrLocalDecl(index.Loc, name, type, index) { Immutable = true });
        return new IrVar(index.Loc, name) { Type = type };
    }

    /// <summary>
    /// Whether evaluating this expression can do something — call a method, run the
    /// prelude of an already-lowered increment, or allocate. Deliberately conservative:
    /// the cost of a false positive is a refusal, and of a false negative a wrong program.
    /// </summary>
    public static bool HasEffect(IrExpr expr) =>
        Subexpressions(expr).Any(e => e is IrCall { Kind: CalleeKind.Method }
                                       or IrStmtExpr or IrNew or IrNewArray or IrRaise
                                       or IrEnumOp { Op: EnumOpKind.MoveNext });

    internal static IEnumerable<IrExpr> Subexpressions(IrExpr expr)
    {
        yield return expr;
        IEnumerable<IrExpr> kids = expr switch
        {
            IrUnary u => [u.Operand],
            IrBinary b => [b.Left, b.Right],
            IrConditional c => [c.Cond, c.Then, c.Else],
            IrElement e => [e.Array, e.Index],
            IrLength l => [l.Array],
            IrField f => [f.Receiver],
            IrNew n => [.. n.Fields.Select(f => f.Value)],
            IrRefArg r => [r.Operand],
            IrLambdaRef l => l.Captures,
            IrCall c => c.Args,
            IrConvert c => [c.Operand],
            IrStmtExpr se => [se.Value],
            IrRaise ra => [ra.Exception],
            IrOptionOp oo => [oo.Operand],
            IrOld o => [o.Operand],
            IrLive l => [l.Operand],
            IrQuantifier q => [q.Body],
            IrNewArray n => n.Source is { } src ? [n.Length, src] : [n.Length],
            IrContents c => [c.Array],
            IrEnumOp e => [e.Source, .. e.Args],
            IrClassTest e => [e.Source],
            IrSpanCreate sc => [sc.Source, .. new[] { sc.Start, sc.Length }.OfType<IrExpr>()],
            IrSpanWrap sw => [sw.Span, sw.Ctor],
            IrSeqOp s => s.Args,
            IrListOp l => l.Args,
            IrSpecOp o => o.Args,
            _ => [],
        };
        foreach (var kid in kids)
            foreach (var r in Subexpressions(kid)) yield return r;
    }

    /// <summary>
    /// R6.10. A <c>ref</c>/<c>out</c>/<c>in</c> argument passes the variable itself, so
    /// the reference must survive lowering; without this the callee would be handed a
    /// snapshot of the value and the write it performs would be lost.
    /// </summary>
    /// <summary>R27.39. An argument at a <c>[Callback]</c> parameter is a lifted lambda.</summary>
    private IrExpr LowerCallArgument(ArgumentSyntax arg, int i, IMethodSymbol method) =>
        SnapshotArgument(arg, i, method) ??
        (!SpecPosition && arg.NameColon is null && i < method.Parameters.Length &&
        CallbackOf(method.Parameters[i], known, diagnostics) is { } cb
            ? LowerCallbackArgument(arg, cb, Locations.From(arg))
            // R30.30. In a specification, a non-null reference passed for a nullable parameter
            // (`SameEquality(Result, ...)`, `Result` an `IEqualityComparer<T>`) is `Some`.
            : SpecPosition && arg.NameColon is null && i < method.Parameters.Length &&
              arg.RefKindKeyword.IsKind(SyntaxKind.None) &&
              method.Parameters[i].Type is { IsReferenceType: true, NullableAnnotation: NullableAnnotation.Annotated } pt
            ? SpecArgument(arg, known.MapType(pt))
            : LowerArgument(arg));

    /// <summary>
    /// R35.6. Whether <paramref name="node"/> is a member's result at a collection interface
    /// -- a call, a property read, or a postcondition's <c>Result</c> -- which is a box.
    /// </summary>
    private bool MemberResult(ExpressionSyntax node, TypeInfo info) =>
        WellKnown.IsBoxedCollectionInterface(info.Type) &&
        model.GetSymbolInfo(node).Symbol switch
        {
            IMethodSymbol { MethodKind: not MethodKind.Constructor } or IPropertySymbol => true,
            IParameterSymbol { Name: SpecBinder.ResultParameter } p =>
                p.ContainingSymbol.Name.StartsWith(SpecBinder.ShimMethodPrefix, StringComparison.Ordinal),
            _ => false,
        };

    /// <summary>R35.6. Whether <paramref name="node"/> is, up to parentheses and <c>!</c>, a call's argument.</summary>
    private static bool AtArgument(SyntaxNode node)
    {
        var p = node.Parent;
        while (p is ParenthesizedExpressionSyntax or PostfixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.SuppressNullableWarningExpression })
            p = p.Parent;
        return p is ArgumentSyntax;
    }

    /// <summary>
    /// R34.26. An object of a translated class <c>C</c> passed at an enumerable parameter:
    /// an <c>[Exactly(typeof(C))]</c> parameter, or an expression of static type <c>C</c>
    /// where every translated object of <c>C</c> has dynamic type <c>C</c> (R27.1). It is
    /// passed as a snapshot of its items, <c>var s = new T[o.Count]; o.CopyTo(s, 0);</c>,
    /// lent as the enumerable for the call (<see cref="EnumOpKind.Lend"/>), which is what
    /// enumerating the object yields under the verified contracts of <c>C</c>'s
    /// <c>Count</c>, <c>CopyTo</c> and enumerator, trusting the runtime's dispatch of the
    /// interface's members to them.
    /// </summary>
    private IrExpr? SnapshotArgument(ArgumentSyntax arg, int i, IMethodSymbol method)
    {
        if (!SpecPosition && arg.NameColon is null && i < method.Parameters.Length &&
            arg.RefKindKeyword.IsKind(SyntaxKind.None) &&
            LowerEnumerableForward(arg, method.Parameters[i]) is { } forwarded)
            return forwarded;
        if (!SpecPosition && arg.NameColon is not null &&
            method.Parameters.Any(p => EnumerableCasts.Target(p, known) is not null))
        {
            diagnostics.Error("PALCS0866", Locations.From(arg),
                "Source-owning enumerable adapters currently accept positional concrete source arguments only; " +
                "forwarding or relabeling an existing enumerable loan requires an explicit adapter.");
            return null;
        }
        if (SpecPosition || arg.NameColon is not null || i >= method.Parameters.Length ||
            !arg.RefKindKeyword.IsKind(SyntaxKind.None) ||
            Declarations.Has(method.Parameters[i], known.ExactlyAttribute) ||
            (EnumerableCasts.ParameterType(method.Parameters[i], known) ??
                known.MapType(method.Parameters[i].Type)) is not IrEnumerableType enumerable)
            return null;
        if (enumerable.Capability is not null)
            return NominalSnapshot(arg, method.Parameters[i], enumerable);
        var cls = ExactClassOf(arg.Expression) ??
            (model.GetTypeInfo(arg.Expression).Type is INamedTypeSymbol { TypeKind: TypeKind.Class, IsAbstract: false } st &&
             known.HasModel(st) && (st.IsSealed || FrontendPass.EffectivelySealed(st.OriginalDefinition, known))
                ? st : null);
        if (cls is null || method.Parameters[i].Type is not INamedTypeSymbol { TypeArguments: [var elementSymbol] })
        {
            if (enumerable.CastTarget is not null)
                diagnostics.Error("PALCS0866", Locations.From(arg),
                    "A source-owning enumerable cast argument currently requires a concrete sealed sequence-model class.");
            return null;
        }
        if (enumerable.CastTarget is not null && (!cls.IsSealed || !EnumerableCasts.Eligible(cls, enumerable, known)))
        {
            diagnostics.Error("PALCS0866", Locations.From(arg),
                "Enumerable cast adapters require a sealed, directly object-derived source with a sequence model or an [EnumerationModel] [Spec] projection. " +
                "Borrowing views and open classes require assignability-aware abstract dispatch.");
            return null;
        }
        var castTarget = EnumerableCasts.Target(method.Parameters[i], known);
        var castMatch = castTarget is null ? (bool?)null : EnumerableCasts.Classify(cls, castTarget);
        if (castTarget is not null && castMatch is null)
        {
            diagnostics.Error("PALCS0866", Locations.From(arg),
                "The source and target generic instantiations are neither equal nor provably disjoint. " +
                "An unknown type argument can instantiate to the target argument; runtime type evidence is required.");
            return null;
        }
        var loc = Locations.From(arg);
        var count = cls.GetMembers("Count").OfType<IPropertySymbol>()
            .FirstOrDefault(p => !p.IsStatic && p.Parameters.IsEmpty && p.Type.SpecialType == SpecialType.System_Int32);
        var copyTo = cls.GetMembers("CopyTo").OfType<IMethodSymbol>().FirstOrDefault(m =>
            !m.IsStatic && m.Parameters.Length == 2 &&
            m.Parameters[0].Type is IArrayTypeSymbol { Rank: 1 } at &&
            SymbolEqualityComparer.Default.Equals(at.ElementType, elementSymbol) &&
            m.Parameters[1].Type.SpecialType == SpecialType.System_Int32);
        var collection = cls.AllInterfaces.Any(t =>
            t.OriginalDefinition.SpecialType == SpecialType.System_Collections_Generic_ICollection_T);
        var enumerator = cls.GetMembers("GetEnumerator").OfType<IMethodSymbol>()
            .FirstOrDefault(m => !m.IsStatic && m.Parameters.IsEmpty && m.DeclaredAccessibility == Accessibility.Public);
        if (count?.GetMethod is not { } getter || copyTo is null ||
            Declarations.KindOf(getter, known) is not { } countKind ||
            Declarations.KindOf(copyTo, known) is not { } copyKind ||
            enumerator is null || Declarations.KindOf(enumerator, known) is null ||
            (enumerable.Collection && !collection))
        {
            diagnostics.Error("PALCS0864", loc,
                $"`{arg}` is an object of `{cls.Name}` passed at enumerable parameter " +
                $"`{method.Parameters[i].Name}`. It is passed as a snapshot of its items, which " +
                "needs `Count`, `CopyTo(T[], int)` and `GetEnumerator()` members translated on the class, and the " +
                "class to implement `ICollection<T>` when the parameter is one " +
                "(doc/translation.md R34.26).");
            return null;
        }
        var receiver = Lower(arg.Expression);
        var protocol = enumerable.CastTarget is not null
            ? EnumerationProtocols.Evidence(cls, elementSymbol, known) : null;
        var evidenceMethod = protocol ?? enumerator;
        if (enumerable.CastTarget is not null &&
            (receiver is not IrVar { Type: IrClassType { Nullable: false } } ||
             !Declarations.IsReadOnly(getter, model.Compilation, known) ||
             !Declarations.IsReadOnly(copyTo, model.Compilation, known) ||
             !Declarations.IsReadOnly(evidenceMethod, model.Compilation, known) ||
             (protocol is null && (Iterators.Element(enumerator) is null ||
             !cls.AllInterfaces.Where(t => t.OriginalDefinition.SpecialType ==
                 SpecialType.System_Collections_Generic_IEnumerable_T)
                 .SelectMany(t => t.GetMembers("GetEnumerator")).Any(m =>
                     SymbolEqualityComparer.Default.Equals(cls.FindImplementationForInterfaceMember(m), enumerator))))))
        {
            diagnostics.Error("PALCS0866", loc,
                "A sealed enumerable adapter requires a named nonnullable source, nonmutating Count/CopyTo, " +
                "and either the actual interface yield iterator or a checked [EnumerationProtocol] traversal " +
                "of its nominal borrowing-struct factory, MoveNext, Current, and Dispose.");
            return null;
        }
        var arrayType = new IrArrayType(enumerable.Element);
        foreach (var tp in WellKnown.DefaultedIn(elementSymbol))
            DefaultedTypeParameters.Add(tp.Name);
        var name = Fresh("snapshot");
        var snapshot = new IrVar(loc, name) { Type = arrayType };
        var length = new IrCall(loc, Naming.Of(getter), [receiver])
        {
            Kind = countKind,
            ResultType = IrPrim.Int,
            HasReceiver = true,
            ParamTypes = Declarations.ParamTypes(getter, known, true),
            TypeArguments = known.TypeArguments(getter),
            MutatesReceiver = false,
        };
        var copy = new IrCall(loc, Naming.Of(copyTo), [receiver, snapshot, new IrLiteral(loc, 0) { Type = IrPrim.Int }])
        {
            Kind = copyKind,
            ResultType = known.MapReturnType(copyTo.ReturnType),
            HasReceiver = true,
            KeepsArguments = true,
            ParamTypes = Declarations.ParamTypes(copyTo, known, true),
            TypeArguments = known.TypeArguments(copyTo),
            MutatesReceiver = !Declarations.IsReadOnly(copyTo, model.Compilation, known),
        };
        var lentType = enumerable with { Collection = collection };
        var setup = new List<IrStmt> {
            new IrLocalDecl(loc, name, arrayType, new IrNewArray(loc, enumerable.Element, length) { Type = arrayType }),
            new IrExprStmt(loc, copy)
        };
        var evidence = ImmutableArray<IrExpr>.Empty;
        if (enumerable.CastTarget is not null)
        {
            if (protocol is not null && EnumerationProtocols.Resolve(cls, elementSymbol, known) is { } plan)
                setup.AddRange(EnumerationProtocols.Guard(plan, this, receiver, Fresh("factory_guard"), loc));
            // Check the *actual interface implementation*, not just a conveniently
            // named CopyTo: its yielded sequence must also equal the source model.
            var yieldedName = Fresh("enumerated");
            var yieldedType = new IrSeqType(enumerable.Element);
            setup.Add(new IrLocalDecl(loc, yieldedName, yieldedType,
                new IrCall(loc, Naming.Of(evidenceMethod), [receiver]) {
                    Kind = Declarations.KindOf(evidenceMethod, known)!.Value,
                    ResultType = yieldedType,
                    HasReceiver = true,
                    ParamTypes = Declarations.ParamTypes(evidenceMethod, known, true),
                    TypeArguments = known.TypeArguments(evidenceMethod),
                    MutatesReceiver = !Declarations.IsReadOnly(evidenceMethod, model.Compilation, known),
                }));
            evidence = [receiver, new IrVar(loc, yieldedName) { Type = yieldedType }];
        }
        return new IrStmtExpr(loc,
            [.. setup], new IrEnumOp(loc, EnumOpKind.Lend, snapshot, evidence)
                {
                    Type = lentType,
                    CastMatch = castMatch,
                    SourceProjection = EnumerableCasts.Projection(cls, known),
                }) { Type = lentType };
    }

    private IrExpr? LowerEnumerableForward(ArgumentSyntax argument, IParameterSymbol parameter)
    {
        if (Declared(Unparenthesized(argument.Expression)) is not IrEnumerableType { CastTarget: not null } source ||
            (EnumerableCasts.ParameterType(parameter, known) ?? known.MapType(parameter.Type)) is not IrEnumerableType target)
            return null;
        var value = Lower(argument.Expression);
        if (target.Capability is not null || source.Capability is not null && target.CastTarget is not null)
        {
            diagnostics.Error("PALCS0866", Locations.From(argument),
                "Forwarding a nominal observation capability needs an explicit forwarding ABI.");
            return value;
        }
        if (value is not IrVar || Declarations.Has(parameter, known.ExactlyAttribute) ||
            !Equals(source.Element, target.Element) ||
            target.CastTarget is not null &&
                (source.CastTarget.Name != target.CastTarget.Name ||
                 !source.CastTarget.TypeArguments.SequenceEqual(target.CastTarget.TypeArguments) ||
                 source.CastProjection != target.CastProjection))
        {
            diagnostics.Error("PALCS0866", Locations.From(argument),
                "An enumerable loan can be forwarded at the same nominal capability or to a snapshot-only callee; " +
                "changing the cast target or asserting an exact concrete type requires additional evidence.");
            return value;
        }
        return new IrEnumOp(Locations.From(argument), EnumOpKind.Forward, value, []) { Type = target };
    }

    private List<IrStmt>? _outFieldWrites;
    private List<(IFieldSymbol Field, IrVar Local)>? _ctorOutFields;
    private SyntaxNode? _outFieldStatement;

    /// <summary>
    /// R34.14. Lowers the expression of statement <paramref name="statement"/>, returning the
    /// field writes its <c>out</c> field arguments leave to follow it.
    /// </summary>
    public (T Value, ImmutableArray<IrStmt> Writes) OutFieldWrites<T>(SyntaxNode statement, Func<T> lower)
    {
        var (saved, savedStmt) = (_outFieldWrites, _outFieldStatement);
        _outFieldWrites = [];
        _outFieldStatement = statement;
        try
        {
            var value = lower();
            return (value, [.. _outFieldWrites]);
        }
        finally
        {
            (_outFieldWrites, _outFieldStatement) = (saved, savedStmt);
        }
    }

    private IrExpr SpecArgument(ArgumentSyntax arg, IrType? declared)
    {
        var lowered = LowerArgument(arg);
        // A postcondition's `Result` is typed by the method's declared return type.
        return declared is IrOptionType option && lowered is IrResult &&
               DeclaredResult is { } t and not IrOptionType && SameType(t, option.Inner)
            ? new IrOptionOp(lowered.Loc, OptionOpKind.Some, lowered) { Type = option }
            : ToDeclared(lowered, declared);
    }

    public IrExpr LowerArgument(ArgumentSyntax arg)
    {
        // R33.7. `out _` passes a fresh local at its type's default, which nothing reads; so
        // does a repeated `ref x` to a parameter only assigned (ghost code aside) when nothing
        // else reads `x`.
        if (!SpecPosition &&
            ((arg.RefKindKeyword.IsKind(SyntaxKind.OutKeyword) &&
              (arg.Expression is DeclarationExpressionSyntax { Designation: DiscardDesignationSyntax } ||
               model.GetSymbolInfo(arg.Expression).Symbol is IDiscardSymbol)) ||
             IsRepeatedDeadRef(arg)) &&
            model.GetTypeInfo(arg.Expression).Type is { } discardType &&
            known.MapType(discardType) is { } discardIr &&
            DefaultValue(discardType, Locations.From(arg)) is { } discardInit)
        {
            var dloc = Locations.From(arg);
            var name = Fresh("discard");
            return new IrStmtExpr(dloc, [new IrLocalDecl(dloc, name, discardIr, discardInit)],
                new IrRefArg(dloc, new IrVar(dloc, name) { Type = discardIr })) { Type = discardIr };
        }
        // R34.14. `out _f`, for a field `_f` the statement mentions nowhere else, passes a
        // fresh local, copied into the field once the call returns (OutFieldWrites).
        if (!SpecPosition && _outFieldWrites is { } outWrites &&
            arg.RefKindKeyword.IsKind(SyntaxKind.OutKeyword) &&
            model.GetSymbolInfo(arg.Expression).Symbol is IFieldSymbol { IsStatic: false } outField &&
            _outFieldStatement is { } outStmt &&
            outStmt.DescendantNodes().OfType<SimpleNameSyntax>().Count(n =>
                SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(n).Symbol, outField)) == 1 &&
            known.MapType(outField.Type) is { } outIr &&
            DefaultValue(outField.Type, Locations.From(arg)) is { } outInit)
        {
            var oloc = Locations.From(arg);
            var name = Fresh("out");
            // R37.6. In a view's constructor the field is given the local's value: the
            // constructor builds the record, and does not write it.
            if (_ctorOutFields is { } ctorOuts && Borrow is { Constructor: true } cb && cb.IsState(outField))
                ctorOuts.Add((outField, new IrVar(oloc, name) { Type = outIr }));
            else
                outWrites.Add(new IrAssign(oloc, Lower(arg.Expression), new IrVar(oloc, name) { Type = outIr }));
            return new IrStmtExpr(oloc, [new IrLocalDecl(oloc, name, outIr, outInit)],
                new IrRefArg(oloc, new IrVar(oloc, name) { Type = outIr })) { Type = outIr };
        }
        var inner = Lower(arg.Expression);
        if (!arg.RefKindKeyword.IsKind(SyntaxKind.None))
            return new IrRefArg(Locations.From(arg), inner);

        // R20.13. A written parameter is passed by reference, so the argument must be a
        // variable for the write to land in.
        if (!SpecPosition && Declarations.WrittenParameterOf(arg, model, known) is { } written)
        {
            if (inner is not IrVar ||
                model.GetSymbolInfo(arg.Expression).Symbol is not (IParameterSymbol or ILocalSymbol))
            {
                diagnostics.Unsupported(Locations.From(arg),
                    $"An argument to `{written.Name}`, which the callee writes, that is not a " +
                    "local or a parameter (doc/translation.md R20.13)");
                return inner;
            }
            return new IrRefArg(Locations.From(arg), inner);
        }
        return inner;
    }

    /// <summary>
    /// R33.7. <paramref name="arg"/> is <c>ref x</c> for a local <c>x</c> that an earlier
    /// argument of the same call also passes by <c>ref</c>, the callee only assigns the
    /// parameter (never reads it, outside the ghost arguments of <c>Pal</c> intrinsics), and <c>x</c> is used nowhere but in this call's arguments.
    /// Aliasing is then unobservable: the callee cannot see it, and nobody reads the final
    /// value of <c>x</c>.
    /// </summary>
    private bool IsRepeatedDeadRef(ArgumentSyntax arg)
    {
        if (!arg.RefKindKeyword.IsKind(SyntaxKind.RefKeyword) ||
            arg.Parent is not ArgumentListSyntax { Parent: InvocationExpressionSyntax call } list ||
            model.GetSymbolInfo(arg.Expression).Symbol is not ILocalSymbol local ||
            model.GetSymbolInfo(call).Symbol is not IMethodSymbol callee)
            return false;
        var index = list.Arguments.IndexOf(arg);
        bool SameRef(ArgumentSyntax a) => a.RefKindKeyword.IsKind(SyntaxKind.RefKeyword) &&
            SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(a.Expression).Symbol, local);
        if (!list.Arguments.Take(index).Any(SameRef) || arg.NameColon is not null || index >= callee.Parameters.Length)
            return false;

        var scope = local.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax()
            .FirstAncestorOrSelf<SyntaxNode>(n => n is BaseMethodDeclarationSyntax or AccessorDeclarationSyntax or LocalFunctionStatementSyntax);
        if (scope is null) return false;
        foreach (var use in scope.DescendantNodes().OfType<IdentifierNameSyntax>())
            if (SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(use).Symbol, local) &&
                !(use.Parent is ArgumentSyntax a && a.Parent == list && SameRef(a)))
                return false;

        var parameter = callee.OriginalDefinition.Parameters[index];
        if (parameter.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is not ParameterSyntax
            {
                Parent.Parent: BaseMethodDeclarationSyntax method
            })
            return false;
        var calleeModel = method.SyntaxTree == model.SyntaxTree ? model : model.Compilation.Model(method.SyntaxTree);
        foreach (var use in method.DescendantNodes().OfType<IdentifierNameSyntax>())
            if (use.Identifier.ValueText == parameter.Name &&
                SymbolEqualityComparer.Default.Equals(calleeModel.GetSymbolInfo(use).Symbol, parameter) &&
                !(use.Parent is AssignmentExpressionSyntax { RawKind: (int)SyntaxKind.SimpleAssignmentExpression } assign && assign.Left == use) &&
                !use.Ancestors().OfType<InvocationExpressionSyntax>().Any(inv =>
                    calleeModel.GetSymbolInfo(inv).Symbol is IMethodSymbol m && known.IsPalIntrinsic(m)))
                return false;
        return true;
    }

    /// <summary>
    /// R20.13. <c>x[k] = v</c> through a <c>[SpecOp]</c> indexer setter: <c>x</c> becomes
    /// the setter's function applied to <c>x</c>'s value, <c>k</c> and <c>v</c>. Null when the
    /// assignment is not one.
    /// </summary>
    public IrStmt? SpecIndexerWrite(AssignmentExpressionSyntax node, IrLoc loc)
    {
        if (node.Left is not ElementAccessExpressionSyntax { ArgumentList.Arguments: [var key] } ea ||
            Declarations.SpecSetter(model.GetSymbolInfo(ea).Symbol, known) is not { } setter)
            return null;
        if (!node.IsKind(SyntaxKind.SimpleAssignmentExpression) ||
            ea.Expression is not IdentifierNameSyntax receiverName ||
            model.GetSymbolInfo(receiverName).Symbol is not (IParameterSymbol or ILocalSymbol))
        {
            diagnostics.Unsupported(loc,
                "A write through a `[SpecOp]` indexer whose receiver is not a local or a " +
                "parameter, or by a compound operator (doc/translation.md R20.13)");
            return new IrBlock(loc, []);
        }
        var receiver = Lower(receiverName);
        var update = new IrSpecOp(loc, setter,
            [NonNull(receiver), Lower(key.Expression), Lower(node.Right)])
        { Type = receiver.Type };
        return new IrAssign(loc, receiver, update);
    }

    /// <summary>
    /// R26.6. <c>(int)((double)n * c)</c>, or <c>(int)(n * c)</c>, with <c>n</c> an <c>int</c> and <c>c</c> a literal
    /// in <c>[0, 1]</c>: the one floating-point idiom in the collections (a capacity
    /// threshold), translated without floating point to a trusted bound on its result.
    /// </summary>
    private (ExpressionSyntax Value, double Factor)? ScaledInt(CastExpressionSyntax c)
    {
        static ExpressionSyntax Strip(ExpressionSyntax e) =>
            e is ParenthesizedExpressionSyntax p ? Strip(p.Expression) : e;
        if (model.GetTypeInfo(c.Type).Type?.SpecialType != SpecialType.System_Int32) return null;
        if (Strip(c.Expression) is not BinaryExpressionSyntax { RawKind: (int)SyntaxKind.MultiplyExpression } m)
            return null;
        // `n` is converted to `double` either by a cast or implicitly.
        ExpressionSyntax n;
        if (Strip(m.Left) is CastExpressionSyntax inner &&
            model.GetTypeInfo(inner.Type).Type?.SpecialType == SpecialType.System_Double &&
            model.GetTypeInfo(inner.Expression).Type?.SpecialType == SpecialType.System_Int32)
            n = inner.Expression;
        else if (model.GetTypeInfo(m.Left) is { Type.SpecialType: SpecialType.System_Int32,
                     ConvertedType.SpecialType: SpecialType.System_Double })
            n = m.Left;
        else
            return null;
        if (model.GetConstantValue(m.Right) is not { HasValue: true, Value: double k } || !(k >= 0 && k <= 1))
            return null;
        return (n, k);
    }

    /// <summary>R26.8/R29.1. A pair is built by F*'s constructor; its components keep their types.</summary>
    private IrExpr Pair(IrLoc loc, IrUserSpecType pair, ExpressionSyntax first, ExpressionSyntax second) =>
        new IrSpecOp(loc, "Mktuple2",
            [ToDeclared(Lower(first), pair.Args[0]), ToDeclared(Lower(second), pair.Args[1])])
            { MachineArgs = true, Type = pair };

    public bool ArgumentsInOrder(ArgumentListSyntax list)
    {
        for (var i = 0; i < list.Arguments.Count; i++)
        {
            var arg = list.Arguments[i];
            if (arg.NameColon is null) continue;
            if (model.GetOperation(arg) is Microsoft.CodeAnalysis.Operations.IArgumentOperation
                { Parameter: { Ordinal: var ordinal } } && ordinal == i)
                continue;
            diagnostics.Unsupported(Locations.From(arg), "An out-of-position named argument",
                "The translation currently requires parameter order. Reordering arguments " +
                "without first evaluating them in source order changes C# semantics.");
            return false;
        }
        return true;
    }

    /// <summary>
    /// R35.9. The implementation <c>((I)this).M(…)</c> calls, in a sealed class: its own,
    /// since no subclass can re-implement the interface. Null for any other call.
    /// </summary>
    public IMethodSymbol? ThisInterfaceImpl(InvocationExpressionSyntax node, IMethodSymbol method) =>
        Borrow is null && !SpecPosition &&
        node.Expression is MemberAccessExpressionSyntax { Expression: var castee } &&
        Unparenthesized(castee) is CastExpressionSyntax { Expression: var casted } &&
        Unparenthesized(casted) is ThisExpressionSyntax &&
        method.ContainingType?.TypeKind == TypeKind.Interface &&
        model.GetEnclosingSymbol(node.SpanStart)?.ContainingType is { IsSealed: true, TypeKind: TypeKind.Class } self &&
        self.FindImplementationForInterfaceMember(method) is IMethodSymbol { IsStatic: false } impl &&
        !impl.DeclaringSyntaxReferences.IsEmpty
            ? impl
            : null;

    private IrExpr LowerInvocation(InvocationExpressionSyntax node, IrLoc loc)
    {
        if (!ArgumentsInOrder(node.ArgumentList)) return new IrLiteral(loc, null);
        if (model.GetSymbolInfo(node).Symbol is not IMethodSymbol method) return Unsupported(node, loc);

        var args = node.ArgumentList.Arguments;
        if (NominalIteratorCall(node, method, loc) is { } nominalIterator) return nominalIterator;
        if (NominalHelperCall(node, method, loc) is { } nominalHelper) return nominalHelper;

        // R35.9. `((I)this).M(…)` in a sealed class is the call of its own implementation of
        // `I.M` on `this`: no subclass can re-implement the interface.
        var viaThis = false;
        if (ThisInterfaceImpl(node, method) is { } thisImpl)
        {
            method = thisImpl;
            viaThis = true;
        }

        // R29.1. `KeyValuePair.Create(k, v)`.
        if (method is { IsStatic: true, Name: "Create", Parameters.Length: 2 } &&
            method.ContainingType?.ToDisplayString() == "System.Collections.Generic.KeyValuePair" &&
            known.MapReturnType(method.ReturnType) is IrUserSpecType created)
            return Pair(loc, created, args[0].Expression, args[1].Expression);

        // R30.29. `Unsafe.IsNullRef(ref r)`; and `Pal.Result`, `Pal.ResultRef` read in a
        // snapshot method's contract or loop.
        if (LowerIsNullRef(node, method, loc) is { } isNull) return isNull;
        if (known.IsPalIntrinsic(method) && method.Name is nameof(PalLang.Pal.Result) or nameof(PalLang.Pal.ResultRef) &&
            EnclosingSnapshot(node) is { } snapshotType)
            return Deref(InLoop(node)
                ? new IrVar(loc, StmtLowerer.ReturnedValue) { Type = snapshotType }
                : new IrResult(loc) { Type = snapshotType });

        if (known.IsPalIntrinsic(method))
            return LowerIntrinsic(method, node, args, loc);
        if (EnumerableCall(node, method, loc) is { } enumerableCall) return enumerableCall;

        // R28.3. Reference identity, in a contract.
        if (SpecPosition && method is { IsStatic: true, Name: "ReferenceEquals", Parameters.Length: 2 } &&
            method.ContainingType?.SpecialType == SpecialType.System_Object)
            return LowerReferenceEquals(node, loc);

        // R28.6. A borrowing struct's member is translated, and called from nowhere: what a
        // call would pass for the borrowed object is not designed.
        // R29.4. `((I)this).M()` in a sealed borrowing type is the call of its own
        // implementation of `I.M`: no subclass can re-implement the interface.
        if (Borrow is { Struct: { } selfType } &&
            node.Expression is MemberAccessExpressionSyntax { Expression: var castee } &&
            Unparenthesized(castee) is CastExpressionSyntax { Expression: var casted } &&
            Unparenthesized(casted) is ThisExpressionSyntax &&
            (selfType.IsSealed || selfType.TypeKind == TypeKind.Struct) &&
            method.ContainingType?.TypeKind == TypeKind.Interface &&
            selfType.FindImplementationForInterfaceMember(method) is IMethodSymbol impl &&
            BorrowingSelfCall(impl, [.. node.ArgumentList.Arguments.Select(a => a.Expression)], loc) is { } dispatched)
            return dispatched;
        // R32.13. In a view, a call on the view itself, or through `base`.
        if (Borrow is { ViewBase: not null } &&
            (node.Expression is IdentifierNameSyntax or MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax or BaseExpressionSyntax }) &&
            ViewSelfCall(method, [.. node.ArgumentList.Arguments.Select(a => a.Expression)], loc,
                viaBase: node.Expression is MemberAccessExpressionSyntax { Expression: BaseExpressionSyntax }) is { } viewCall)
            return viewCall;
        if (Borrowing.IsMember(method, known) && method.MethodKind != MethodKind.Constructor &&
            (node.Expression is IdentifierNameSyntax or MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax }) &&
            BorrowingSelfCall(method, [.. node.ArgumentList.Arguments.Select(a => a.Expression)], loc) is { } selfCall)
            return selfCall;
        if (HeldInvocation(node, method, loc) is { } held) return held;
        if (ForwardedToHeld(node, method, loc) is { } forwarded) return forwarded;
        // R27.42. An iterator method is verified as one whole enumeration; what a caller
        // holds is the enumerable it returns, which is not designed.
        if (!SpecPosition && Iterators.Element(method) is not null)
        {
            diagnostics.Error("PALCS0711", loc,
                $"A call to the iterator method `{method.Name}`. An iterator is verified as one whole " +
                "enumeration of what it yields; the enumerable a call returns has no translation " +
                "(doc/translation.md R27.42).");
            return new IrLiteral(loc, null);
        }
        if (Borrowing.IsMember(method, known) && method.MethodKind != MethodKind.Constructor)
        {
            diagnostics.Error("PALCS0731", loc,
                $"A call to `{method.ContainingType!.Name}.{method.Name}`, a member of a struct that " +
                "borrows its collection. Such members are verified, but calling one from verified code " +
                "is not supported (doc/translation.md R28.6).");
            return new IrLiteral(loc, null);
        }

        // R27.39. Calling a `[Callback]` parameter.
        if (LowerCallbackInvoke(method, node, loc) is { } callback) return callback;

        // R26.1. Calling a callable delegate, `d(x)` or `d.Invoke(x)`, is applying the pure
        // function that models it, in code and in a contract alike.
        if (method.MethodKind == MethodKind.DelegateInvoke &&
            known.MapType(method.ContainingType) is IrDelegateType { Callable: true } dlg &&
            args.Count == dlg.Params.Length)
        {
            var target = node.Expression is MemberAccessExpressionSyntax { Name.Identifier.ValueText: "Invoke" } inv
                ? inv.Expression : node.Expression;
            return new IrSpecOp(loc, $"Pulse.Lib.CSharp.Delegate.apply{dlg.Params.Length}",
                [Lower(target), .. args.Select((a, i) => ToDeclared(Lower(a.Expression), dlg.Params[i]))])
                { Type = dlg.Return, MachineArgs = true };
        }

        if (method.ContainingType?.ToDisplayString() == "System.Linq.Enumerable")
            return LowerLinq(method, node, loc);

        // R22.25. `Array.IndexOf(a, x, i, n)` and `Array.LastIndexOf(a, x, index, count)`
        // read `a` and compare by the default equality.
        if (!SpecPosition &&
            method is { IsStatic: true, Name: "IndexOf" or "LastIndexOf", IsGenericMethod: true } &&
            method.ContainingType?.SpecialType == SpecialType.System_Array && args.Count == 4)
            return new IrArraySearch(loc, method.Name == "LastIndexOf",
                Lower(args[0].Expression), Lower(args[1].Expression),
                Lower(args[2].Expression), Lower(args[3].Expression)) { Type = IrPrim.Int };

        // R23.5. `Array.LastIndexOf(a, x, startIndex)` searches `[0, startIndex]`: it is the
        // four-argument search with `count = startIndex + 1`, the index evaluated once.
        if (!SpecPosition &&
            method is { IsStatic: true, Name: "LastIndexOf", IsGenericMethod: true } &&
            method.ContainingType?.SpecialType == SpecialType.System_Array && args.Count == 3 &&
            method.Parameters[2].Type.SpecialType == SpecialType.System_Int32 &&
            Lower(args[2].Expression) is var lastStart && !HasEffect(lastStart))
            return new IrArraySearch(loc, true,
                Lower(args[0].Expression), Lower(args[1].Expression), lastStart,
                new IrBinary(loc, BinOp.Add, lastStart, new IrLiteral(loc, 1) { Type = IrPrim.Int }) { Type = IrPrim.Int })
                { Type = IrPrim.Int };

        // R23.1. `Array.Empty<T>()` is read, in code, as a fresh `new T[0]`, as R22.8 reads
        // a class's own shared empty array.
        if (!SpecPosition &&
            method is { IsStatic: true, Name: "Empty", IsGenericMethod: true, Parameters.Length: 0 } &&
            method.ContainingType?.SpecialType == SpecialType.System_Array &&
            known.MapReturnType(method.ReturnType) is IrArrayType emptyType)
            return new IrNewArray(loc, emptyType.Element, new IrLiteral(loc, 0) { Type = IrPrim.Int }) { Type = emptyType };

        // R23.12. `Math.Min(a, b)` and `Math.Max(a, b)` at `int`, with effect-free arguments,
        // are the conditionals they compute.
        if (method is { IsStatic: true, Name: "Min" or "Max", Parameters.Length: 2 } &&
            method.ContainingType?.ToDisplayString() == "System.Math" &&
            method.Parameters.All(p => p.Type.SpecialType == SpecialType.System_Int32))
        {
            var a = Lower(node.ArgumentList.Arguments[0].Expression);
            var b = Lower(node.ArgumentList.Arguments[1].Expression);
            if (!HasEffect(a) && !HasEffect(b))
            {
                var op = method.Name == "Min" ? BinOp.Le : BinOp.Ge;
                return new IrConditional(loc, new IrBinary(loc, op, a, b) { Type = IrPrim.Bool }, a, b)
                    { Type = IrPrim.Int };
            }
        }

        // R27.47. `c.Equals(o)` on a comparer is `object.Equals`, which the comparer's class
        // may override: an uninterpreted function of the two.
        if (method is { IsStatic: false, Name: "Equals", Parameters.Length: 1 } &&
            method.Parameters[0].Type.SpecialType == SpecialType.System_Object &&
            node.Expression is MemberAccessExpressionSyntax eqs &&
            Sorted.IsComparerSymbol(model.GetTypeInfo(eqs.Expression).Type))
            return new IrSpecOp(loc, Sorted.Identity + ".equals",
                [Lower(eqs.Expression), Lower(args[0].Expression)])
                { Type = IrPrim.Bool, MachineArgs = true };

        // R25.1. `c.Compare(x, y)` on a comparer is the comparison the model gives it.
        if (method is { IsStatic: false, Name: "Compare", Parameters.Length: 2 } &&
            Sorted.IsComparerSymbol(method.ContainingType) &&
            node.Expression is MemberAccessExpressionSyntax cmp)
            return new IrSpecOp(loc, Sorted.Module + ".compare_i32",
                [Lower(cmp.Expression), Lower(args[0].Expression), Lower(args[1].Expression)])
                { Type = IrPrim.Int, MachineArgs = true };

        // R25.5. `Array.BinarySearch<T>(a, index, length, value, comparer)` reads `a`.
        if (!SpecPosition &&
            method is { IsStatic: true, Name: "BinarySearch", IsGenericMethod: true } &&
            method.ContainingType?.SpecialType == SpecialType.System_Array && args.Count == 5 &&
            args.All(a => a.NameColon is null))
        {
            var comparer = Lower(args[4].Expression);
            if (model.GetTypeInfo(args[4].Expression).Nullability.FlowState != NullableFlowState.NotNull)
                comparer = Sorted.OrDefault(loc, comparer);
            return new IrArrayBinarySearch(loc,
                Lower(args[0].Expression), Lower(args[1].Expression), Lower(args[2].Expression),
                Lower(args[3].Expression), comparer) { Type = IrPrim.Int };
        }

        // R22.26. `RuntimeHelpers.IsReferenceOrContainsReferences<T>()` is a constant per
        // type that the JIT folds; to the proof it is an unknown one.
        if (method is { IsStatic: true, Name: "IsReferenceOrContainsReferences", TypeArguments.Length: 1 } &&
            method.ContainingType?.ToDisplayString() == "System.Runtime.CompilerServices.RuntimeHelpers" &&
            known.MapType(method.TypeArguments[0]) is { } refType)
            return new IrSpecOp(loc, "Pulse.Lib.CSharp.Bcl.is_reference_or_contains_references", [])
                { TypeArgs = [refType], Type = IrPrim.Bool };

        // R17.5. Framework AsSpan and Slice share the borrow lowering, not their identity.
        // A user or library member with the same shape need not borrow the same memory.
        if (known.IsAnySpan(method.ReturnType) &&
            node.Expression is MemberAccessExpressionSyntax borrow &&
            LowerBorrow(method, borrow, args, loc) is { } window)
            return window;

        // R17.7. Everything else a span can do -- `CopyTo`, `Fill`, `ToArray`, `TryCopyTo`
        // -- is refused. Each is a real operation with a real Pulse counterpart, and none
        // of them is a *borrow*, which is what §17 is about.
        if (known.IsAnySpan(method.ContainingType) || known.IsAnySpan(method.ReturnType))
            return SpanUnsupported($"Span<T>.{method.Name}", loc);

        // R10.5. The constructors and operations of the ghost inductive types. They are
        // static methods on `SpecList`/`SpecTree`, recognised by containing type so that
        // `using static` and qualification make no difference.
        if (SymbolEqualityComparer.Default.Equals(method.ContainingType, known.SpecListOps))
        {
            var op = method.Name switch
            {
                "Empty" => ListOpKind.Empty,
                "Cons" => ListOpKind.Cons,
                "Append" => ListOpKind.Append,
                "Take" => ListOpKind.Take,
                "Drop" => ListOpKind.Drop,
                "InsertAt" => ListOpKind.InsertAt,
                "RemoveAt" => ListOpKind.RemoveAt,
                "Reverse" => ListOpKind.Reverse,
                _ => (ListOpKind?)null,
            };
            if (op is null) return Unsupported(node, loc);
            return new IrListOp(loc, op.Value, [.. args.Select(a => Lower(a.Expression))]);
        }

        // R11.2/R11.3. A user-declared operation or constructor, recognised by attribute
        // rather than by containing type, so that where the user chose to put it makes no
        // difference. An *instance* operation puts the receiver first, which is the same
        // rule a property already followed — `m.Map.Get(k, 0)` and `m.Map.Count` are the
        // same application with a different number of arguments.
        // R27.22. An operation over a region's nodes: the F* term applied to the region
        // class's view and links, then to the arguments.
        if (known.RegionOpName(method) is { } regionOp)
        {
            if (method.TypeArguments is not [INamedTypeSymbol rc, ..] ||
                !Declarations.Has(rc.OriginalDefinition, known.RegionAttribute))
            {
                diagnostics.Error("PALCS0706", loc,
                    $"`{method.Name}` is a `[RegionOp]`, and its first type argument must be a " +
                    "`[Region]` class (doc/translation.md R27.22).");
                return new IrLiteral(loc, null);
            }
            var regionModule = Names.ClassModule(rc.Name);
            var fn = $"{regionOp} {regionModule}.{Region.ViewOf(rc.Name)} {regionModule}.{Region.LeftOf(rc.Name)} {regionModule}.{Region.RightOf(rc.Name)}";
            var lowered = args.Select(a => Lower(a.Expression)).ToImmutableArray();
            return new IrSpecOp(loc, fn, lowered)
            {
                Type = method.ReturnsVoid ? null : known.MapReturnType(method.ReturnType),
                ParamTypes = SpecParamTypes(method, lowered),
                Region = true,
            };
        }

        if (known.SpecOpName(method) is not null || known.SpecCtorName(method) is not null)
        {
            var ops = ImmutableArray.CreateBuilder<IrExpr>();
            if (!method.IsStatic && Receiver(node.Expression) is { } recv)
                ops.Add(NonNull(recv));
            foreach (var (a, i) in args.Select((a, i) => (a, i)))
                ops.Add(LowerGhostArgument(a.Expression, method.Parameters[i]));
            return SpecMember(method, ops.ToImmutable(), node, loc);
        }

        // R30.29. A snapshot method's call is the `option` it returns; read, the value.
        var snapshot = SnapshotType(method);
        if (snapshot is not null && !_snapshotRaw)
            return Deref(LowerRaw(node) ?? new IrLiteral(loc, null));
        if (snapshot is null && method.ReturnsByRef && InlineRef(node, method, args, loc) is { } inlined) return inlined;

        if (Bcl.Models(method))
        {
            var bclReceiver = !method.IsStatic && node.Expression is MemberAccessExpressionSyntax bm
                ? Lower(bm.Expression) : null;
            var bclArgs = args.Select(a => Lower(a.Expression)).ToImmutableArray();
            var constants = args.Select(a => model.GetConstantValue(a.Expression) is { HasValue: true } cv
                ? cv.Value : null).ToImmutableArray();
            if (Bcl.Call(method, bclReceiver, bclArgs, constants, loc, out var refusal) is { } modelled)
                return modelled;
            diagnostics.Error("PALCS0625", loc,
                $"`{Trim(node)}`. {refusal ?? "This use of the member is not modelled."} " +
                "(doc/translation.md R20.10).");
            return new IrLiteral(loc, null);
        }

        var kind = Declarations.KindOf(method, known);
        if (kind is null)
        {
            // R18.1. A method the compilation does not declare has no module and never
            // will, so this is not "not yet supported" — it is outside what a whole-program
            // translator can see, and saying which of the two is the difference between a
            // gap the user can wait for and one they must design around.
            if (method.DeclaringSyntaxReferences.IsEmpty)
            {
                diagnostics.Error("PALCS0592", loc,
                    $"`{method.ContainingType?.Name}.{method.Name}` is declared outside this " +
                    "compilation. pal-csharp translates a whole program: a method emits a module " +
                    "and a call emits an `open` of it (doc/translation.md R2.1, R18.1), so a method " +
                    "whose body it cannot see has no module to call and no contract to trust. " +
                    "Only `Pal.*`, a `[Spec]`/`[Lemma]`, and methods declared in this program " +
                    "can be called.");
                return new IrLiteral(loc, null);
            }
            diagnostics.Unsupported(loc,
                $"A call to `{method.Name}`",
                "Only pal-csharp methods, [Spec] functions and [Lemma]s can be called.");
            return new IrLiteral(loc, null);
        }

        // §4.5. An instance method is emitted as a function whose first binder is the
        // object, so the receiver is lowered as the first argument. A method called with
        // no receiver at all is called on `this`, which is the same node the frontend
        // synthesised as the enclosing method's first parameter.
        //
        // R9.18f. That node carries the *enclosing* class as its type, and for a virtual
        // method the type is the whole content of the call: R9.18 gives every class a
        // forwarder for every method it inherits, and which forwarder to call is read off
        // the receiver's static type, never off the class that declared the member. An
        // untyped `this` falls back to the declaring class, and a call one level up then
        // hands a derived reference to a wrapper expecting a base one. C# writes the same
        // bare `GetArea()` either way, so nothing in the source marks the difference.
        var receiver = viaThis
            ? new IrVar(loc, Names.This) { Type = Enclosing(node) }
            : method is { IsStatic: false, MethodKind: MethodKind.Ordinary } &&
                       known.HasModel(method.ContainingType!)
            ? node.Expression is MemberAccessExpressionSyntax m && m.Expression is not ThisExpressionSyntax
                ? Lower(m.Expression)
                // R20.11. Inside `a?.M()`, the receiver is the value `a` was tested to be.
                : node.Expression is MemberBindingExpressionSyntax && _bound is { } boundModel
                ? boundModel
                : new IrVar(loc, Names.This) { Type = Enclosing(node) }
            // R27.16. A region object's method takes the object first, as any instance method does.
            : method is { IsStatic: false, MethodKind: MethodKind.Ordinary } &&
              method.ContainingType is { } plainType && known.IsPlainLike(plainType)
            ? node.Expression is MemberAccessExpressionSyntax rm && rm.Expression is not ThisExpressionSyntax
                ? NonNull(Lower(rm.Expression))
                : node.Expression is MemberBindingExpressionSyntax && _bound is { } rb
                ? rb
                : RegionThis(loc, method.ContainingType!)
            // R17.10. A span wrapper's method takes the span first.
            : method is { IsStatic: false, MethodKind: MethodKind.Ordinary } &&
              known.SpanWrapperField(method.ContainingType) is { } wrappedField
            ? node.Expression is MemberAccessExpressionSyntax wm && wm.Expression is not ThisExpressionSyntax
                ? Lower(wm.Expression)
                : new IrVar(loc, Names.This) { Type = known.MapType(wrappedField.Type) }
            : null;

        // R20.12. A receiver-free callee is passed the receiver's readonly fields it reads.
        // Only a receiver-free caller has them to pass, and only for its own receiver.
        var context = ImmutableArray<ISymbol>.Empty;
        if (Declarations.IsReceiverFree(method, known) &&
            Declarations.ContextFields(method.ContainingType!, model.Compilation, known) is { IsEmpty: false } fields)
        {
            var onThis = node.Expression is IdentifierNameSyntax or GenericNameSyntax ||
                         node.Expression is MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax };
            if (!onThis || model.GetEnclosingSymbol(node.SpanStart) is not IMethodSymbol caller ||
                !Declarations.IsReceiverFree(caller, known) ||
                !SymbolEqualityComparer.Default.Equals(caller.ContainingType, method.ContainingType))
            {
                diagnostics.Unsupported(loc,
                    $"A call to `{method.Name}`, which reads fields of its receiver, from outside a " +
                    "receiver-free method of the same object (doc/translation.md R20.12)");
                return new IrLiteral(loc, null);
            }
            context = fields;
        }

        // R35.18. A method translated only at constants is reached only through a view's call.
        if (!SpecPosition && known.IsSpecialized(method))
        {
            diagnostics.Error("PALCS0881", loc,
                $"`{method.Name}` has a `[Specialize]` parameter and is called here other than as a member of a " +
                "view on the view itself (doc/translation.md R35.18).");
            return new IrLiteral(loc, null);
        }

        // R27.38. An omitted optional argument is the parameter's constant default.
        var omitted = new List<IrExpr>();
        if (args.All(a => a.NameColon is null))
            for (var k = args.Count; k < method.Parameters.Length; k++)
                if (method.Parameters[k] is { HasExplicitDefaultValue: true, ExplicitDefaultValue: bool or int } dp &&
                    known.MapType(dp.Type) is { } dt)
                    omitted.Add(new IrLiteral(loc, dp.ExplicitDefaultValue) { Type = dt });

        // R27.57. On an object of a representation-sharing subclass, the module is the one
        // the subclass's dispatch reaches.
        var calleeName = Naming.Of(method);
        if (receiver is not null && !SpecPosition && !viaThis &&
            Subclasses.ReceiverClass(node.Expression is MemberAccessExpressionSyntax rma ? rma.Expression : null, node, model, known) is { } aliasAt)
            calleeName = Subclasses.Bind(method, aliasAt,
                node.Expression is MemberAccessExpressionSyntax { Expression: BaseExpressionSyntax }, known, model.Compilation);

        return new IrCall(loc, calleeName,
            receiver is null
                ? [.. args.Select((a, i) => LowerCallArgument(a, i, method)), .. omitted, .. context.Select(ContextRead)]
                : [receiver, .. args.Select((a, i) => LowerCallArgument(a, i, method)), .. omitted])
        {
            Kind = kind.Value,
            ResultType = snapshot ?? known.MapReturnType(method.ReturnType),
            Type = snapshot,
            HasReceiver = receiver is not null,
            BaseCall = node.Expression is MemberAccessExpressionSyntax { Expression: BaseExpressionSyntax },
            KeepsArguments = method.MethodKind != MethodKind.Constructor &&
                !method.Parameters.Any(p => Declarations.Has(p, known.ConsumesAttribute)),
            ParamTypes = [.. Declarations.ParamTypes(method, known, receiver is not null),
                          .. context.Select(f => (IrType?)known.MapType(Declarations.ContextType(f)))],
            TypeArguments = known.TypeArguments(method),
            // R17.10. A wrapper over a writable span leaves its span under a fresh
            // existential, whatever the method writes: it changes its receiver.
            MutatesReceiver = receiver is not null &&
                (known.SpanWrapperField(method.ContainingType) is { } heldSpan
                    ? known.IsSpan(heldSpan.Type)
                    : !Declarations.IsReadOnly(method, model.Compilation, known)),
            DoesNotReturn = method.GetAttributes().Any(a => a.AttributeClass?.ToDisplayString() ==
                "System.Diagnostics.CodeAnalysis.DoesNotReturnAttribute"),
        };
    }

    /// <summary>
    /// R27.51. A call of the parameterless, read-only instance method <paramref name="method"/>
    /// of an owner class on <paramref name="receiver"/>, as <c>receiver.M()</c> lowers.
    /// </summary>
    public IrCall OwnerCall(IMethodSymbol method, IrExpr receiver, IrLoc loc) =>
        new(loc, Naming.Of(method), [receiver])
        {
            Kind = Declarations.KindOf(method, known)!.Value,
            ResultType = known.MapReturnType(method.ReturnType),
            HasReceiver = true,
            KeepsArguments = true,
            ParamTypes = [.. Declarations.ParamTypes(method, known, true)],
            TypeArguments = known.TypeArguments(method),
            MutatesReceiver = !Declarations.IsReadOnly(method, model.Compilation, known),
        };

    /// <summary>R27.16. The receiver of a region class's member: a non-null reference.</summary>
    private IrVar RegionThis(IrLoc loc, INamedTypeSymbol self) =>
        new(loc, Names.This)
        {
            Type = known.MapType(self) is IrClassType k ? k with { Nullable = false } : new IrClassType(self.Name),
        };

    /// <summary>
    /// R9.18f. The class whose method is being lowered, as the type of a synthesised
    /// <c>this</c>. Read from the position rather than from the callee, because the callee
    /// may have been declared several levels up.
    /// </summary>
    private IrType? Enclosing(SyntaxNode node) =>
        model.GetEnclosingSymbol(node.SpanStart)?.ContainingType is { } self && known.HasModel(self)
            ? known.MapType(self) ?? new IrClassType(self.Name)
            : null;

    /// <summary>R20.5. The hidden counter of the <c>foreach</c> over <paramref name="variable"/>.</summary>
    public static string ForEachIndex(string variable) => variable + "__index";

    /// <summary>R34.19. The two variables of <c>foreach ((A a, B b) in e)</c> or <c>foreach (var (a, b) in e)</c>.</summary>
    public static (SingleVariableDesignationSyntax, SingleVariableDesignationSyntax)? DeconstructedPair(
        ForEachVariableStatementSyntax node)
    {
        static SingleVariableDesignationSyntax? One(ExpressionSyntax e) =>
            e is DeclarationExpressionSyntax { Designation: SingleVariableDesignationSyntax v } ? v : null;
        return node.Variable switch
        {
            TupleExpressionSyntax { Arguments: [var a, var b] } when One(a.Expression) is { } x && One(b.Expression) is { } y => (x, y),
            DeclarationExpressionSyntax { Designation: ParenthesizedVariableDesignationSyntax
                { Variables: [SingleVariableDesignationSyntax x, SingleVariableDesignationSyntax y] } } => (x, y),
            _ => null,
        };
    }

    /// <summary>R27.51. The hidden enumerator of the <c>foreach</c> over an owner with variable <paramref name="variable"/>.</summary>
    public static string ForEachEnumerator(string variable) => variable + "__enumerator";

    /// <summary>
    /// R20.6. <c>src.OrderBy(x =&gt; x.P).ToList()</c>, where <c>P</c> is a
    /// <c>[SpecOp]</c> member: a stable sort, as <c>Pulse.Lib.CSharp.Linq.order_by_to_list</c>.
    /// Every other LINQ operator is refused.
    /// </summary>
    private IrExpr LowerLinq(IMethodSymbol method, InvocationExpressionSyntax node, IrLoc loc)
    {
        if (method.Name == "ToList" && Key(node) is { } k &&
            node.Expression is MemberAccessExpressionSyntax
            {
                Expression: InvocationExpressionSyntax { Expression: MemberAccessExpressionSyntax src },
            } &&
            known.MapType(model.GetTypeInfo(src.Expression).Type) is IrArrayType)
            return new IrOrderBy(loc, Lower(src.Expression), k.Key, k.Type);

        diagnostics.Error("PALCS0622", loc,
            $"`{Trim(node)}`. The only LINQ translated is `src.OrderBy(x => x.P).ToList()` over " +
            "an array or a list, where `P` is a `[SpecOp]` member of integer or decimal type " +
            "(doc/translation.md R20.6).");
        return new IrLiteral(loc, null);
    }

    private (string Key, IrType Type)? Key(InvocationExpressionSyntax toList)
    {
        if (toList.Expression is not MemberAccessExpressionSyntax { Expression: InvocationExpressionSyntax inner }) return null;
        if (model.GetSymbolInfo(inner).Symbol is not IMethodSymbol { Name: "OrderBy" } ob ||
            ob.ContainingType?.ToDisplayString() != "System.Linq.Enumerable") return null;
        if (inner.ArgumentList.Arguments.Count != 1 ||
            inner.ArgumentList.Arguments[0].Expression is not SimpleLambdaExpressionSyntax
            {
                Body: MemberAccessExpressionSyntax { Expression: IdentifierNameSyntax v } access,
            } lambda ||
            v.Identifier.ValueText != lambda.Parameter.Identifier.ValueText) return null;
        if (model.GetSymbolInfo(access).Symbol is not IPropertySymbol prop ||
            known.SpecOpName(prop) is not { } key) return null;
        if (known.MapType(prop.Type) is not IrPrim { Kind: PrimKind.Decimal or PrimKind.Int or PrimKind.Long } t) return null;
        return (key, t);
    }

    /// <summary>R24.14. Whether <paramref name="node"/> is inside a loop of its own method.</summary>
    private static bool InLoop(SyntaxNode node) =>
        node.Ancestors()
            .TakeWhile(a => a is not (MemberDeclarationSyntax or AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax))
            .Any(a => a is WhileStatementSyntax or DoStatementSyntax or ForStatementSyntax or CommonForEachStatementSyntax
                // R30.36. A join's facts may say what a loop in its arms returned.
                || a is InvocationExpressionSyntax { Expression: MemberAccessExpressionSyntax { Name.Identifier.Text: nameof(PalLang.Pal.Join) } });

    private IrExpr LowerIntrinsic(
        IMethodSymbol method, InvocationExpressionSyntax node,
        SeparatedSyntaxList<ArgumentSyntax> args, IrLoc loc)
    {
        IrExpr Arg(int i) => Lower(args[i].Expression);

        switch (method.Name)
        {
            case nameof(PalLang.Pal.Old): return new IrOld(loc, Arg(0));
            case nameof(PalLang.Pal.Permission): return new IrVar(loc, "$permission");
            case nameof(PalLang.Pal.Ghost):
                if (!SpecPosition || args.Count != 1 ||
                    ConstantString(args[0].Expression) is not { } ghostName ||
                    !GhostArguments.TryGetValue(ghostName, out var ghostType) ||
                    method.TypeArguments.Length != 1 ||
                    known.MapType(method.TypeArguments[0]) is not { } requestedType ||
                    !SameType(ghostType, requestedType))
                    return Refused("PALCS0885", loc,
                        "`Pal.Ghost<T>(name)` must name an enclosing GhostArg binder of exactly type T, in a proof expression.");
                return new IrVar(loc, ghostName) { Type = ghostType };
            // R24.14. Inside a loop, the method's result is the cell its `return` stored to.
            case nameof(PalLang.Pal.Result) or nameof(PalLang.Pal.ResultRef) when InLoop(node):
                return new IrVar(loc, StmtLowerer.ReturnedValue)
                    { Type = model.GetEnclosingSymbol(node.SpanStart) is IMethodSymbol rm ? known.MapReturnType(rm.ReturnType) : null };
            case nameof(PalLang.Pal.Result) or nameof(PalLang.Pal.ResultRef): return new IrResult(loc);
            case nameof(PalLang.Pal.Returned) when InLoop(node):
                return new IrVar(loc, StmtLowerer.ReturnedFlag) { Type = IrPrim.Bool };
            case nameof(PalLang.Pal.Returned):
                diagnostics.Error("PALCS0645", loc,
                    "`Pal.Returned()` names whether a loop's `return` has run, so it may appear only inside a loop.");
                return new IrLiteral(loc, false) { Type = IrPrim.Bool };
            // R35.13. In a try's invariant, whether the body is being left by a raise.
            case nameof(PalLang.Pal.Raised) when node.Ancestors().Any(a => a is TryStatementSyntax):
                return new IrVar(loc, StmtLowerer.RaisedFlag) { Type = IrPrim.Bool };
            case nameof(PalLang.Pal.Raised):
                diagnostics.Error("PALCS0880", loc,
                    "`Pal.Raised()` names whether a `try`'s body is left by a raise, so it may appear only in a `try`'s invariant (doc/translation.md R35.13).");
                return new IrLiteral(loc, false) { Type = IrPrim.Bool };
            case nameof(PalLang.Pal.Live): return new IrLive(loc, Arg(0));
            case nameof(PalLang.Pal.Implies): return new IrBinary(loc, BinOp.Implies, Arg(0), Arg(1));
            case nameof(PalLang.Pal.Iff): return new IrBinary(loc, BinOp.Iff, Arg(0), Arg(1));
            // R15.6. The same equality `==` denotes everywhere else in spec position.
            case nameof(PalLang.Pal.Same): return new IrBinary(loc, BinOp.Eq, Arg(0), Arg(1));
            // R29.4. `o` is the box of `v`: the only fact there is about an `object`.
            case nameof(PalLang.Pal.Boxes):
            {
                var boxed = Arg(1);
                return new IrBinary(loc, BinOp.Eq, Arg(0), WellKnown.IsObj(boxed.Type) ? boxed : Box(loc, boxed));
            }
            // R35.7. `o is T` and the value a cast of `o` to `T` yields.
            case nameof(PalLang.Pal.IsA) when TypeTests.Target(known, method.TypeArguments[0]) is { } isTarget:
                return TypeTests.IsA(loc, isTarget, Arg(0));
            case nameof(PalLang.Pal.Unbox) when TypeTests.Target(known, method.TypeArguments[0]) is { } unboxTarget:
                return TypeTests.Unbox(loc, unboxTarget, Arg(0));
            case nameof(PalLang.Pal.Contents): return new IrContents(loc, Arg(0));
            // R20.5. The position of a `foreach` iteration variable: the loop's counter.
            case nameof(PalLang.Pal.Index):
                // R34.6. How many items an enumerator in scope has moved past.
                if (CursorOf(args[0].Expression) is ({ } cursor, _))
                    return Cursor(loc, cursor);
                if (args[0].Expression is IdentifierNameSyntax iter &&
                    model.GetSymbolInfo(iter).Symbol is ILocalSymbol local &&
                    local.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is ForEachStatementSyntax)
                    return new IrVar(loc, ForEachIndex(local.Name)) { Type = IrPrim.Int };
                // R30.37. A `ref` local into an array (R24.8, R30.1): the index it is at.
                if (args[0].Expression is IdentifierNameSyntax rl &&
                    model.GetSymbolInfo(rl).Symbol is ILocalSymbol { IsRef: true } rs &&
                    _patternBindings.TryGetValue(rs, out var bound) && bound is IrElement { Index: var at })
                    return at;
                // R34.19. Either variable of a deconstructing `foreach`: the cursor, named after the first.
                if (args[0].Expression is IdentifierNameSyntax dIter &&
                    model.GetSymbolInfo(dIter).Symbol is ILocalSymbol dLocal &&
                    dLocal.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is SingleVariableDesignationSyntax dv &&
                    dv.FirstAncestorOrSelf<ForEachVariableStatementSyntax>() is { } dLoop &&
                    dLoop.Variable.Span.Contains(dv.Span) &&
                    DeconstructedPair(dLoop) is ({ } dFirst, _))
                    return new IrVar(loc, ForEachIndex(dFirst.Identifier.ValueText)) { Type = IrPrim.Int };
                diagnostics.Error("PALCS0621", loc,
                    "`Pal.Index` names the iteration variable of an enclosing `foreach` " +
                    "(doc/translation.md R20.5).");
                return new IrLiteral(loc, null);
            case nameof(PalLang.Pal.IsPermutation):
                return new IrSeqOp(loc, SeqOpKind.IsPermutation, [Arg(0), Arg(1)]);
            case nameof(PalLang.Pal.SetAt):
                return new IrSeqOp(loc, SeqOpKind.SetAt, [Arg(0), Arg(1), Arg(2)]);
            case nameof(PalLang.Pal.Slice):
                return new IrSeqOp(loc, SeqOpKind.Slice, [Arg(0), Arg(1), Arg(2)]);
            case nameof(PalLang.Pal.Snoc):
                return new IrSeqOp(loc, SeqOpKind.Snoc, [Arg(0), Arg(1)]);
            case nameof(PalLang.Pal.Concat):
                return new IrSeqOp(loc, SeqOpKind.Concat, [Arg(0), Arg(1)]);
            // R27.42. The values an iterator has yielded: so far, in its body; all, in its contract.
            case nameof(PalLang.Pal.Yielded):
                return IteratorTrace is { } trace
                    ? new IrVar(loc, trace) { Type = known.MapReturnType(method.ReturnType) }
                    : new IrResult(loc) { Type = known.MapReturnType(method.ReturnType) };
            case nameof(PalLang.Pal.EmptySeq):
                return new IrSeqOp(loc, SeqOpKind.Empty, []);
            case nameof(PalLang.Pal.Reverse):
                return new IrSeqOp(loc, SeqOpKind.Reverse, [Arg(0)]);
            // R22.25. The default equality, and the searches made with it.
            case nameof(PalLang.Pal.DefaultEquals):
                return new IrSpecOp(loc, "Pulse.Lib.CSharp.Bcl.default_equals", [Arg(0), Arg(1)])
                    { Type = IrPrim.Bool };
            case nameof(PalLang.Pal.IndexOf) when args.Count == 4:
                return new IrSpecOp(loc, "CS.index_of", [Arg(0), Arg(1), Arg(2), Arg(3)]) { Type = IrPrim.SpecIntType };
            case nameof(PalLang.Pal.IndexOf):
                return new IrSpecOp(loc, "CS.index_of_all", [Arg(0), Arg(1)]) { Type = IrPrim.SpecIntType };
            case nameof(PalLang.Pal.LastIndexOf) when args.Count == 4:
                return new IrSpecOp(loc, "CS.last_index_of_at", [Arg(0), Arg(1), Arg(2), Arg(3)]) { Type = IrPrim.SpecIntType };
            case nameof(PalLang.Pal.LastIndexOf):
                return new IrSpecOp(loc, "CS.last_index_of_all", [Arg(0), Arg(1)]) { Type = IrPrim.SpecIntType };
            // R26.3. The searches, filters and maps a delegate drives.
            case nameof(PalLang.Pal.FindIndex) when args.Count == 4:
                return new IrSpecOp(loc, "Pulse.Lib.CSharp.Find.find_index", [Arg(0), Arg(1), Arg(2), Arg(3)]) { Type = IrPrim.SpecIntType };
            case nameof(PalLang.Pal.FindIndex):
                return new IrSpecOp(loc, "Pulse.Lib.CSharp.Find.find_index_all", [Arg(0), Arg(1)]) { Type = IrPrim.SpecIntType };
            case nameof(PalLang.Pal.FindLastIndex) when args.Count == 4:
                return new IrSpecOp(loc, "Pulse.Lib.CSharp.Find.find_last_index", [Arg(0), Arg(1), Arg(2), Arg(3)]) { Type = IrPrim.SpecIntType };
            case nameof(PalLang.Pal.FindLastIndex):
                return new IrSpecOp(loc, "Pulse.Lib.CSharp.Find.find_last_index_all", [Arg(0), Arg(1)]) { Type = IrPrim.SpecIntType };
            case nameof(PalLang.Pal.TrueForAll):
                return new IrSpecOp(loc, "Pulse.Lib.CSharp.Find.true_for_all", [Arg(0), Arg(1)]) { Type = IrPrim.Bool };
            case nameof(PalLang.Pal.FindAll) or nameof(PalLang.Pal.RemoveAll) or nameof(PalLang.Pal.ConvertAll):
                return new IrSpecOp(loc, method.Name switch
                    {
                        nameof(PalLang.Pal.FindAll) => "Pulse.Lib.CSharp.Find.find_all",
                        nameof(PalLang.Pal.RemoveAll) => "Pulse.Lib.CSharp.Find.remove_all",
                        _ => "Pulse.Lib.CSharp.Find.map",
                    }, [Arg(0), Arg(1)]) { Type = known.MapReturnType(method.ReturnType), Built = true };
            // R26.7. Permutation, and what a sort guarantees.
            case nameof(PalLang.Pal.Permutation):
                return new IrSpecOp(loc, "Pulse.Lib.CSharp.Sort.permutation", [Arg(0), Arg(1)]) { Type = IrPrim.Bool };
            case nameof(PalLang.Pal.SortedRange) or nameof(PalLang.Pal.SortedRangeBy):
                return new IrSpecOp(loc, "Pulse.Lib.CSharp.Sort.sorted_range",
                    [Arg(0), Arg(1), Arg(2), Arg(3), Arg(4)]) { Type = IrPrim.Bool };
            // R26.10. A 4-ary min-heap of (element, priority) nodes.
            case nameof(PalLang.Pal.IsHeap) or nameof(PalLang.Pal.HeapMin) or nameof(PalLang.Pal.HeapUp)
                or nameof(PalLang.Pal.HeapDown) or nameof(PalLang.Pal.HeapMinChild)
                or nameof(PalLang.Pal.HeapUpStop) or nameof(PalLang.Pal.HeapDownStop):
                return new IrSpecOp(loc, "Pulse.Lib.CSharp.Heap." + method.Name switch
                    {
                        nameof(PalLang.Pal.IsHeap) => "is_heap",
                        nameof(PalLang.Pal.HeapMin) => "is_min",
                        nameof(PalLang.Pal.HeapUp) => "up_inv",
                        nameof(PalLang.Pal.HeapDown) => "down_inv",
                        nameof(PalLang.Pal.HeapUpStop) => "up_stop",
                        nameof(PalLang.Pal.HeapDownStop) => "down_stop",
                        _ => "min_child",
                    }, [.. args.Select((_, i) => Arg(i))])
                    { TypeArgs = [.. method.TypeArguments.Select(t => known.MapType(t)!)], Type = IrPrim.Bool };
            // R17.8. What a parent holds after a window is given back.
            case nameof(PalLang.Pal.Splice):
                return new IrSeqOp(loc, SeqOpKind.Splice, [Arg(0), Arg(1), Arg(2), Arg(3)]);
            case nameof(PalLang.Pal.Rotate):
                return new IrSeqOp(loc, SeqOpKind.Rotate, [Arg(0), Arg(1)]);
            // R23.10. A circular buffer's live elements.
            case nameof(PalLang.Pal.Ring):
                return new IrSpecOp(loc, "CS.ring", [Arg(0), Arg(1), Arg(2)])
                    { Type = known.MapReturnType(method.ReturnType) };
            // §25. Comparers and sorted sequences.
            case nameof(PalLang.Pal.Compare):
                return new IrSpecOp(loc, "Pulse.Lib.CSharp.Order.compare", [Arg(0), Arg(1), Arg(2)])
                    { Type = IrPrim.SpecIntType };
            case nameof(PalLang.Pal.IsNull):
                return new IrSpecOp(loc, Sorted.Module + ".is_null", [Arg(0)])
                    { Type = IrPrim.Bool, MachineArgs = true };
            case nameof(PalLang.Pal.Sorted):
                return new IrSpecOp(loc, Sorted.Module + ".sorted", [Arg(0), Arg(1)]) { Type = IrPrim.Bool };
            case nameof(PalLang.Pal.StrictlySorted):
                return new IrSpecOp(loc, Sorted.Module + ".strictly_sorted", [Arg(0), Arg(1)]) { Type = IrPrim.Bool };
            case nameof(PalLang.Pal.BinarySearch):
                return new IrSpecOp(loc, Sorted.Module + ".range_search",
                    [Arg(0), Arg(1), Arg(2), Arg(3), Arg(4)]) { Type = IrPrim.SpecIntType };
            case nameof(PalLang.Pal.KeyIndex):
                return new IrSpecOp(loc, Sorted.Module + ".key_index", [Arg(0), Arg(1), Arg(2)])
                    { Type = IrPrim.SpecIntType };
            case nameof(PalLang.Pal.LowerBound):
                return new IrSpecOp(loc, Sorted.Module + ".lower_bound", [Arg(0), Arg(1), Arg(2)])
                    { Type = IrPrim.SpecIntType };
            // R27.7. The tree a region pointer reaches, and the region's well-formedness at
            // it: functions of the heap the enclosing method holds, named `$heap_<class>`.
            // R27.21. The heap the enclosing method holds for a region class's objects.
            case nameof(PalLang.Pal.Heap):
            {
                if (method.TypeArguments is not [INamedTypeSymbol hc] ||
                    !Declarations.Has(hc.OriginalDefinition, known.RegionAttribute))
                {
                    diagnostics.Error("PALCS0707", loc,
                        $"`Pal.{method.Name}` takes a `[Region]` class as its type argument " +
                        "(doc/translation.md R27.21).");
                    return new IrLiteral(loc, null);
                }
                return new IrVar(loc, HeapVarName(hc.Name)) { Type = known.MapReturnType(method.ReturnType) };
            }
            case nameof(PalLang.Pal.Tree) or nameof(PalLang.Pal.WellFormed) or nameof(PalLang.Pal.InRegion)
                or nameof(PalLang.Pal.Unshared) or nameof(PalLang.Pal.Reshaped)
                or nameof(PalLang.Pal.LeftOf) or nameof(PalLang.Pal.RightOf):
            {
                var typed = method.Name == nameof(PalLang.Pal.Reshaped) &&
                            model.GetTypeInfo(args[0].Expression).Type is null ? args[1] : args[0];
                if (model.GetTypeInfo(typed.Expression).Type is not INamedTypeSymbol
                        { TypeKind: TypeKind.Class } rc ||
                    !Declarations.Has(rc.OriginalDefinition, known.RegionAttribute))
                {
                    diagnostics.Error("PALCS0703", loc,
                        $"`Pal.{method.Name}` takes a reference to a `[Region]` class " +
                        "(doc/translation.md R27.7).");
                    return new IrLiteral(loc, null);
                }
                // R31.1. A ring has no tree: its shape is stated through `SpecRing`.
                if (method.Name is nameof(PalLang.Pal.Tree) or nameof(PalLang.Pal.WellFormed)
                        or nameof(PalLang.Pal.Unshared) or nameof(PalLang.Pal.Reshaped) &&
                    Declarations.Find(rc.OriginalDefinition, known.RegionAttribute) is { } ra &&
                    Declarations.NamedFlag(ra, "Cyclic"))
                {
                    diagnostics.Error("PALCS0780", loc,
                        $"`Pal.{method.Name}` describes a tree, and `{rc.Name}` is `[Region(Cyclic = true)]`: " +
                        "its nodes form rings, whose shape `SpecRing` states (doc/translation.md R31.1).");
                    return new IrLiteral(loc, null);
                }
                var heap = new IrVar(loc, HeapVarName(rc.Name)) { Type = IrPrim.SpecIntType };
                if (method.Name == nameof(PalLang.Pal.InRegion))
                    return new IrSpecOp(loc, $"{Region.Module}.mem", [heap, Arg(0)])
                        { Type = IrPrim.Bool, MachineArgs = true };
                // R27.18. A child link at the heap: `Region.link_at` of the class's projection.
                if (method.Name is nameof(PalLang.Pal.LeftOf) or nameof(PalLang.Pal.RightOf))
                    return new IrSpecOp(loc,
                        $"{Region.Module}.link_at {Names.ClassModule(rc.Name)}." +
                        (method.Name == nameof(PalLang.Pal.LeftOf) ? Region.LeftOf(rc.Name) : Region.RightOf(rc.Name)),
                        [heap, Arg(0)])
                        { Type = known.MapReturnType(method.ReturnType), MachineArgs = true };
                if (method.Name == nameof(PalLang.Pal.Unshared))
                    return new IrSpecOp(loc, $"{Names.ClassModule(rc.Name)}.{Region.UnsharedOf(rc.Name)}", [heap, Arg(0)])
                        { Type = IrPrim.Bool, MachineArgs = true };
                if (method.Name == nameof(PalLang.Pal.Reshaped))
                    return new IrSpecOp(loc, $"{Names.ClassModule(rc.Name)}.{Region.ReshapedOf(rc.Name)}",
                        [new IrOld(loc, heap) { Type = heap.Type }, heap, Arg(0), Arg(1)])
                        { Type = IrPrim.Bool, MachineArgs = true };
                return method.Name == nameof(PalLang.Pal.Tree)
                    ? new IrSpecOp(loc, $"{Names.ClassModule(rc.Name)}.{Region.TreeOf(rc.Name)}", [heap, Arg(0)])
                        { Type = known.MapReturnType(method.ReturnType), MachineArgs = true }
                    : new IrSpecOp(loc, $"{Names.ClassModule(rc.Name)}.{Region.WfOf(rc.Name)}", [heap, Arg(0)])
                        { Type = IrPrim.Bool, MachineArgs = true };
            }
            case nameof(PalLang.Pal.Trace):
                return LowerTrace(method, args, loc);
            case nameof(PalLang.Pal.CallBound):
                return LowerCallBound(args, loc);
            case nameof(PalLang.Pal.Forall) or nameof(PalLang.Pal.Exists):
                return LowerQuantifier(method.Name == nameof(PalLang.Pal.Forall), args, loc);
            // R26.2. The cells a `return` inside a loop leaves its outcome in.
            case nameof(PalLang.Pal.Broke):
                return new IrVar(loc, StmtLowerer.BrokeFlag) { Type = IrPrim.Bool };
            case nameof(PalLang.Pal.ReturnValue):
                return new IrVar(loc, StmtLowerer.ReturnedValue) { Type = known.MapType(method.TypeArguments[0]) };
            case nameof(PalLang.Pal.InlinePulse) when ConstantString(args[0].Expression) is { } text:
                return new IrInlinePulse(loc, text);
            default:
                diagnostics.Unsupported(loc, $"`Pal.{method.Name}` in this position");
                return new IrLiteral(loc, null);
        }
    }

    private IrExpr LowerQuantifier(
        bool isForall, SeparatedSyntaxList<ArgumentSyntax> args, IrLoc loc)
    {
        if (args.Count != 1 || args[0].Expression is not ParenthesizedLambdaExpressionSyntax lambda)
        {
            diagnostics.Unsupported(loc, "A quantifier whose body is not a lambda",
                "Write `Pal.Forall((int i) => ...)`.");
            return new IrLiteral(loc, null);
        }

        var binders = ImmutableArray.CreateBuilder<IrBinder>();
        foreach (var p in lambda.ParameterList.Parameters)
        {
            var symbol = model.GetDeclaredSymbol(p);
            var type = known.MapType(symbol?.Type);
            if (type is null)
            {
                diagnostics.Unsupported(Locations.From(p), $"The quantifier binder type `{p.Type}`");
                type = IrPrim.SpecIntType;
            }
            binders.Add(new IrBinder(p.Identifier.ValueText, type));
        }

        if (lambda.ExpressionBody is null)
        {
            diagnostics.Unsupported(loc, "A quantifier with a statement body",
                "The body must be a single expression.");
            return new IrLiteral(loc, null);
        }

        return new IrQuantifier(loc, isForall, binders.ToImmutable(), Lower(lambda.ExpressionBody));
    }

    public string? ConstantString(ExpressionSyntax expression) =>
        model.GetConstantValue(expression) is { HasValue: true, Value: string s } ? s : null;
}
