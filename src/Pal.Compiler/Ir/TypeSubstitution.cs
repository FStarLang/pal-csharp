using System.Collections.Immutable;

namespace Pal.Compiler.Ir;

/// <summary>Simultaneous substitution: replacements are not substituted again.</summary>
public static class TypeSubstitution
{
    public static IrType Apply(IrType type, IReadOnlyDictionary<string, IrType> arguments) => type switch
    {
        IrTypeParamType p when arguments.TryGetValue(p.Name, out var actual) => actual,
        IrClassType c => c with { TypeArguments = Apply(c.TypeArguments, arguments) },
        IrNamedType n => n with { TypeArguments = Apply(n.TypeArguments, arguments) },
        IrUserSpecType u => u with { Args = Apply(u.Args, arguments) },
        IrArrayType a => a with { Element = Apply(a.Element, arguments) },
        IrSeqType s => s with { Element = Apply(s.Element, arguments) },
        IrSpanType s => s with { Element = Apply(s.Element, arguments) },
        IrSpecListType l => l with { Element = Apply(l.Element, arguments) },
        IrGhostType g => g with { Inner = Apply(g.Inner, arguments) },
        IrOptionType o => o with { Inner = Apply(o.Inner, arguments) },
        IrDelegateType d => d with
        {
            Params = Apply(d.Params, arguments),
            Return = d.Return is null ? null : Apply(d.Return, arguments),
        },
        IrEnumerableType e => e with
        {
            Element = Apply(e.Element, arguments),
            CastTarget = e.CastTarget is null ? null : (IrClassType)Apply(e.CastTarget, arguments),
            Capability = e.Capability is null ? null : e.Capability with
            {
                ScalarType = Apply(e.Capability.ScalarType, arguments),
            },
        },
        IrNominalIteratorType i => i with { Element = Apply(i.Element, arguments) },
        IrPrim or IrTypeParamType or IrExnType or IrPulseType => type,
        _ => throw new ArgumentOutOfRangeException(nameof(type), type, "Unknown IR type"),
    };

    public static ImmutableArray<IrType> Apply(
        ImmutableArray<IrType> types, IReadOnlyDictionary<string, IrType> arguments) =>
        [.. types.Select(t => Apply(t, arguments))];

    public static IReadOnlyDictionary<string, IrType> Bind(
        IrClass declaration, IrClassType instance)
    {
        if (declaration.Name != instance.Name || declaration.TypeParameters.Length != instance.TypeArguments.Length)
            throw new ArgumentException($"Cannot instantiate {declaration.Name} at {instance}", nameof(instance));
        return declaration.TypeParameters.Zip(instance.TypeArguments, (name, type) => (name, type))
            .ToDictionary(pair => pair.name, pair => pair.type, StringComparer.Ordinal);
    }
}

/// <summary>Instantiated ancestry; an edge is expressed in its declaring class's parameters.</summary>
public sealed class IrHierarchy(IEnumerable<IrClass> declarations)
{
    private readonly Dictionary<string, IrClass> _classes =
        declarations.GroupBy(c => c.Name).ToDictionary(g => g.Key, g => g.First(), StringComparer.Ordinal);

    public static ImmutableArray<string> VtableDefaults(IrClass declaration, IEnumerable<IrMethod> methods)
    {
        var needed = new HashSet<string>(methods
            .Where(m => m.DeclaringClass == declaration.Name && m.Overrides is not null)
            .SelectMany(m => m.DefaultedTypeParameters));
        return [.. declaration.TypeParameters.Where(needed.Contains)];
    }

    public static IrClassType Self(IrClass declaration) => new(declaration.Name)
    {
        TypeArguments = [.. declaration.TypeParameters.Select(p => (IrType)new IrTypeParamType(p))],
        Plain = declaration.IsPlain,
        EqualityStorage = declaration.EqualityStorage,
    };

    public IrClassType? Parent(IrClassType instance)
    {
        if (!_classes.TryGetValue(instance.Name, out var declaration)) return null;
        var arguments = TypeSubstitution.Bind(declaration, instance);
        return declaration.BaseType is { } parent
            ? (IrClassType)TypeSubstitution.Apply(parent, arguments)
            : null;
    }

    /// <summary>R9.23. Whether a reference typed at this class is a dynamic one (R9.2).</summary>
    public bool IsDynamic(string name) =>
        _classes.TryGetValue(name, out var declaration) && declaration.IsAbstract;

    /// <summary>R9.24. The <c>[Lent]</c> field of this class, if it has one.</summary>
    public IrFieldDecl? Lent(string name) =>
        _classes.TryGetValue(name, out var declaration) ? declaration.Lent : null;

    /// <summary>R9.23. Whether this class takes part in a hierarchy (R9.1).</summary>
    public bool InHierarchy(string name) =>
        _classes.TryGetValue(name, out var declaration) && declaration.InHierarchy;

    public IrClassType? View(IrClassType instance, string ancestor)
    {
        var visited = new HashSet<string>(StringComparer.Ordinal);
        for (var at = instance.AsNonNull; at is not null && visited.Add(at.Name); at = Parent(at))
            if (at.Name == ancestor) return at;
        return null;
    }
}
