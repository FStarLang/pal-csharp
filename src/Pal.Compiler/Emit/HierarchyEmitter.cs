using System.Collections.Immutable;
using System.Text;
using Pal.Compiler.Diagnostics;
using Pal.Compiler.Ir;

namespace Pal.Compiler.Emit;

/// <summary>
/// doc/translation.md §9. The inheritance encoding: an abstract class becomes a vtable
/// type, an object record, and a reference type that is <c>FStar.Dyn.dyn</c>; a leaf
/// keeps its M2 representation and gains a forgetting function, a base-model view of its
/// own invariant, a vtable value and an upcast.
///
/// <para>
/// Nothing here is invented. Every construct appears in
/// <c>test/pulse_facts/ShapeHierarchy.fst</c>, which was written and verified before this
/// file existed, exactly as §0 rule 1 requires. Where a body below looks over-explicit —
/// a <c>rewrite</c> that seems to do nothing, a slot let-bound before it is applied — it
/// is because the study found that the direct version does not typecheck, and the fact is
/// recorded in §1 (F31, F33, F34).
/// </para>
/// </summary>
public sealed class HierarchyEmitter(SpecEmitter spec, DiagnosticBag diagnostics)
{
    /// <summary>R9.19. Forwarded to the spec emitter this class owns.</summary>
    public IReadOnlyDictionary<string, string> Bases
    {
        set => spec.Bases = value;
    }

    /// <summary>
    /// R9.11a. Whether every class of a class's hierarchy can be shared. An owner of a region
    /// is held whole (R27.4), so a hierarchy with one has no dispatched share or gather.
    /// </summary>
    public Func<IrClass, bool> HierarchyShares { get; set; } = _ => true;

    private const string Perm = "p";
    private const string Model = "m";
    private const string Obj = "o";

    /// <summary>R9.16. The erased leaf value a downcast names: the caller's knowledge.</summary>
    private const string Witness = "c";
    private const string Ret = Names.Result;

    /// <summary>The permission a mutating slot demands: all of it.</summary>
    private const string Full = "1.0R";
    private const string Effects = "Pulse.Lib.Effects.Rules";

    // =======================================================================
    // The abstract class
    // =======================================================================

    /// <summary>
    /// R9.17. What a generated module publishes and what it keeps. A declaration is
    /// <em>shared</em> (its definition is part of the interface), <em>public</em> (its
    /// signature is, its proof is not), or <em>private</em> (neither).
    ///
    /// <para>The distinction is not cosmetic. R9.8's reference type is
    /// <c>FStar.Dyn.dyn</c>, and a client that could see that could write things about a
    /// C# object no C# program can express — and would then depend on a choice §9 makes
    /// for its own convenience. Hiding it makes the dyn an implementation detail in the
    /// sense F* enforces: the implementation is checked against the interface, so the
    /// encapsulation is a proof obligation and not a convention.</para>
    /// </summary>
    private sealed class Parts
    {
        public readonly StringBuilder Iface = new();
        public readonly StringBuilder Impl = new();

        /// <summary>A definition the interface carries: the model, the vtable, a spec function.</summary>
        public void Shared(string text) => Iface.Append(text).AppendLine();

        /// <summary>A definition only the implementation sees.</summary>
        public void Private(string text) => Impl.Append(text).AppendLine();

        /// <summary>A signature the interface carries, with its definition kept back.</summary>
        public void Public(string signature, string definition)
        {
            Iface.Append("val ").Append(signature).AppendLine();
            Impl.Append(definition).AppendLine();
        }

        /// <summary>
        /// A Pulse <c>fn</c> or <c>ghost fn</c>: the interface takes the signature exactly
        /// as written and stops where the body would start, which is Pulse's own way of
        /// declaring a computation in an interface.
        /// </summary>
        public void Code(string signature, string body)
        {
            Iface.Append(signature).AppendLine();
            Impl.Append(signature).AppendLine()
                .Append(body.TrimStart('\n')).AppendLine();
        }
    }

    /// <summary>
    /// R9.9/R9.18. The whole of an abstract class: the model, the observations, the
    /// vtable, the object record, the reference type, the two invariants, and a
    /// dispatching wrapper per virtual method — split (R9.17) into what a subclass and a
    /// client may see and what only this module may.
    ///
    /// <para>R9.18. One routine emits both a root and an intermediate class, and that is a
    /// claim about the encoding rather than a saving in code. Everything below the three
    /// primitives <c>is</c>, <c>ref</c> and <c>obj_at</c> — the invariants, pack and
    /// unpack, dispatch, sharing, gathering — is written once and is the same text at
    /// every depth. A class with a parent then adds, and only adds, the derived vtable
    /// that presents it as its parent, and the two casts across that one edge. So depth is
    /// not a case in this emitter: a hierarchy of any depth is the two-level rule applied
    /// once per edge.</para>
    /// </summary>
    /// <param name="parent">The base class, or null for the root of a hierarchy.</param>
    /// <param name="inherited">
    /// The virtual methods visible at <paramref name="parent"/>, in the order its vtable
    /// declares them. This class re-declares every one of them, at <em>its</em> model:
    /// a subclass fills one vtable and one only, and R9.18's derived slots are what turn
    /// that into the parent's.
    /// </param>
    public (string Iface, string Impl) EmitAbstract(
        IrClass c, IrClass? parent,
        ImmutableArray<IrMethod> inherited, ImmutableArray<IrMethod> own)
    {
        var parts = new Parts();
        Header(parts.Iface, Names.ClassModule(c.Name));
        Header(parts.Impl, Names.ClassModule(c.Name));

        // R9.9. A slot's type is fixed by the base class, so a virtual method whose
        // signature has no implementation-independent reading has no slot. Checked once,
        // here, so that a refused method is absent from the vtable and from dispatch alike.
        var slots = inherited.Concat(own.Where(v => CheckVirtual(c, v))).ToImmutableArray();
        var tb = TypeBinders.Of(c);
        var model = tb.App(Names.ClassModel(c.Name));

        // The model and its observations are the vocabulary every specification about this
        // class is written in, so they are the one part of it that is entirely public.
        var shared = new StringBuilder();
        EmitModelType(shared, c);
        EmitObservations(shared, c);
        parts.Shared(shared.ToString().TrimEnd('\n'));

        // R9.6. An intermediate class refines its parent exactly as a leaf does, and by the
        // same declaration: the `override` of the parent's `[Model]` member.
        if (parent is not null) parts.Shared(Forget(c, parent));

        // R9.9. One field per virtual method, at *this* class's model, plus the two
        // things a vtable must carry that no C# declaration mentions: the representation
        // type, and how a permission splits over it. A subclass builds one of these, so it
        // is shared — it is the class's dispatch interface, not its encoding.
        //
        // R9.26. The slots are a record of their own, parameterized by `impl` and `inv`, and
        // the vtable is `Dispatch.vt` of it: a slot can then name this hierarchy's object
        // record, `Dispatch.obj` of the same record, which a slot returning the base type
        // must (R9.26).
        //
        // R9.8. The reference type comes first, because it is all a slot returning the root
        // needs of it (D4): what the result denotes is said through `to_dyn`, which is
        // abstract to everyone else, and `Dispatch.root_inv_at`.
        var knots = parent is null && slots.Any(IsKnot);
        var selfType = tb.App(Names.ClassType(c.Name));
        parts.Public($"{Names.ClassType(c.Name)}{tb.Explicit} : Type0",
            $"let {Names.ClassType(c.Name)}{tb.Explicit} : Type0 = " +
            (parent is null ? "Dn.dyn" : ParentType(c, Names.ClassType(parent.Name))));
        if (knots)
            parts.Public($"{Names.ClassToDyn(c.Name)}{tb.Implicit} (s: {selfType}) : Dn.dyn",
                $"let {Names.ClassToDyn(c.Name)}{tb.Implicit} (s: {selfType}) : Dn.dyn = s");
        if (parent is not null)
            foreach (var v in inherited.Where(IsKnot))
                diagnostics.Error("PALCS0868", c.Loc,
                    $"`{c.Name}` inherits `{Member(v)}`, which returns its root class, and a class " +
                    "between a root and a leaf does not fill such a slot yet (doc/divergence-plan.md D4).");
        var fields = slots.Select(v => (Names.VtblSlot(Member(v)), $"({SlotType(c, v)})")).ToList();
        // R9.11. R3.10d emits share and gather per class because their proofs recurse into
        // the class's own fields. Behind a dyn there is no structure to recurse into, so
        // they become dispatched operations and the leaf supplies the bodies it already
        // has. They are `stt_ghost`, which is why aliasing a `Shape` stays free at runtime.
        if (HierarchyShares(c)) fields.Add(("vshare",
            $"(x: impl -> #{Perm}: perm -> #{Model}: erased {model} ->\n" +
            "            stt_ghost unit emp_inames\n" +
            $"              (inv x {Perm} {Model})\n" +
            $"              (fun _ -> inv x ({Perm} /. 2.0R) {Model} ** inv x ({Perm} /. 2.0R) {Model}))"));
        if (HierarchyShares(c)) fields.Add(("vgather",
            $"(x: impl -> {Perm}: perm -> q: perm ->" +
            $" #{Model}: erased {model} -> #{Names.Alt(Model)}: erased {model} ->\n" +
            "             stt_ghost unit emp_inames\n" +
            $"               (inv x {Perm} {Model} ** inv x q {Names.Alt(Model)})\n" +
            $"               (fun _ -> inv x ({Perm} +. q) {Model} **" +
            $" pure (reveal {Model} == reveal {Names.Alt(Model)})))"));
        var implInv = $"(impl: Type0) (inv: impl -> perm -> {model} -> slprop)";
        var vtbl = new StringBuilder();
        vtbl.AppendLine($"noeq type {Names.ClassSlots(c.Name)}{tb.Explicit} {implInv} = {{");
        vtbl.Append(string.Join(";\n\n", fields.Select(f => $"  {f.Item1} : {f.Item2}")));
        vtbl.AppendLine();
        vtbl.Append("}");
        parts.Shared(vtbl.ToString());
        // R9.26. A record literal of a parameterized record elaborates its parameters as
        // unknowns before it meets its expected type, and an implicit binder in a slot's
        // lambda then has nothing to unify with. A subclass fills the table through this
        // instead, which takes `impl` and `inv` first.
        var mk = new StringBuilder();
        mk.AppendLine($"let {Names.ClassMkSlots(c.Name)}{tb.Explicit} {implInv}");
        foreach (var f in fields) mk.AppendLine($"  ({f.Item1}: {f.Item2})");
        mk.AppendLine($"  : {tb.App(Names.ClassSlots(c.Name))} impl inv =");
        mk.Append("  { " + string.Join("; ", fields.Select(f => $"{f.Item1} = {f.Item1}")) + " }");
        parts.Shared(mk.ToString());
        parts.Shared($"let {Names.ClassVtbl(c.Name)}{tb.Explicit} = {Dispatch}.vt ({tb.App(Names.ClassSlots(c.Name))})");

        var obj = tb.App(Names.ClassObj(c.Name));
        var at = Names.ClassAt(c.Name);
        var inv = Names.ClassInv(c.Name);
        var invAt = Names.ClassInvAt(c.Name);
        var self = tb.App(Names.ClassType(c.Name));
        var isP = Names.ClassIs(c.Name);
        var objAt = Names.ClassObjAt(c.Name);

        // F28: a vtable together with a value of *its* implementation type is far too big
        // to live in a heap cell or an array. A subclass names one of these as the index
        // its casts are stated at, so it too is part of the interface.
        // R9.18. `sub` is the extension point, and the one field the two-level scheme did
        // not need. A class *between* this one and a leaf adds virtual methods this class
        // has never heard of, and a reference of this static type must still reach them,
        // because in this encoding the reference *is* the object. So the class declares one
        // field of the erased type `Dn.dyn` and says nothing whatever about its contents;
        // a descendant stores its own object record there, and its own invariant is what
        // says what is in it. A direct leaf stores `Dn.mkdyn ()`.
        //
        // Open-world, which is the point: the class is compiled once and admits subclasses
        // that do not exist yet. A sum over the known subclasses — the obvious cheaper
        // encoding — would not. It hangs off the *object* and not the vtable because what a
        // descendant needs back is a vtable applied to a representation; recovering a bare
        // vtable would leave its `impl` only propositionally equal to `pkg.impl`. Nothing is
        // stored twice at runtime: `sub` and the object are the same reference.
        parts.Shared($"let {Names.ClassObj(c.Name)}{tb.Explicit} = {Dispatch}.obj ({tb.App(Names.ClassSlots(c.Name))})");

        // R9.18. The derived vtable: this class presented as its parent. It is what makes
        // the parent's `impl` this class's *reference* type rather than a leaf's
        // representation, and so what lets a leaf implement one vtable and get every
        // ancestor's for free.
        // S1. A knot that throws is applied through its `_call`, which returns the outcome.
        foreach (var v in slots.Where(v => !v.Throws.IsEmpty && !(knots && IsKnot(v)))) EmitInvoke(parts, c, v);
        if (knots) foreach (var v in slots.Where(IsKnot)) EmitKnotCall(parts, c, v);
        if (parent is not null) EmitDerived(parts, c, parent, inherited);

        // R9.8/R9.17. F29 promotes the pair into `dyn`, which is `Type0` and therefore
        // boxable, array-able, and admissible as a field — and *that* is the choice a
        // client must not see, because nothing in C# corresponds to it.
        // R9.18. An intermediate class's references *are* its parent's: an upcast changes
        // the invariant and never the value, so there is one reference type per hierarchy
        // and the dyn is made once, at the root.

        // F34: named apart from the invariant so that a `fold` can be handed an explicit
        // witness for the existential. Private: it mentions nothing but is the shape of
        // the encoding, and everything a subclass needs from it is `pack` and `unpack`.
        parts.Private($"let {at}{tb.Implicit} (o: {obj}) ({Perm}: perm) ({Model}: {model}) : slprop =" +
                      $" o.pkg.inv o.rep {Perm} {Model}");

        // R9.18. "This reference denotes this object record". At the root that is what
        // `mkdyn` says; at an intermediate class it is the parent's own `is` about the
        // record this one presents as. Abstract, because it is the encoding: what a client
        // and a subclass need from it is that it is *some* proposition the three primitives
        // below agree on.
        parts.Public($"{isP}{tb.Implicit} (s: {self}) (o: {obj}) : prop",
            $"let {isP}{tb.Implicit} (s: {self}) (o: {obj}) : prop = " +
            (parent is null
                ? $"(s == Dn.mkdyn o)"
                : $"{Names.ClassModule(parent.Name)}.{Names.ClassIs(parent.Name)} s ({Names.ClassView(c.Name)} o)"));

        // R9.9. The same signature an M2 class invariant has (§3.4), which is why a client
        // of a hierarchy needs no new rules: R4.5's model binders, R4.10's fold/unfold
        // bracket, R3.10b's nested objects and R5.12's loops all apply unchanged. The
        // *signature* is all of that; the body is where the dyn is.
        var invSig = $"{inv}{tb.Implicit} (s: {self}) (#[T.exact (`{Full})] {Perm}: perm)" +
                     $" ({Model}: {model}) : slprop";
        parts.Public(invSig,
            $"let {invSig} =\n" +
            $"  exists* ({Obj}: {obj}). pure ({isP} s {Obj}) ** {at} {Obj} {Perm} {Model}");

        // R9.10. The primitive form, with the object record named. `gather` forces it —
        // two views of one object otherwise unfold to separate witnesses related only by
        // `s == mkdyn o1` and `s == mkdyn o2`, and equating those is injectivity of
        // `mkdyn`, which is Cantor-inconsistent. A checked downcast needs the same index.
        var invAtSig = $"{invAt}{tb.Implicit} (s: {self}) ({Obj}: erased {obj}) ({Perm}: perm)" +
                       $" ({Model}: {model}) : slprop";
        parts.Public(invAtSig,
            $"let {invAtSig} =\n" +
            $"  pure ({isP} s (reveal {Obj})) ** {at} {Obj} {Perm} {Model}");

        // R9.10. Forgetting is one ghost step, and irreversible: recovering the index from
        // the plain invariant would again be injectivity of `mkdyn`.
        parts.Code(
            $"ghost fn {Names.ClassForgetImpl(c.Name)}{tb.Implicit} (s: {self}) ({Obj}: erased {obj})" +
            $" (#{Perm}: perm) (#{Model}: erased {model})\n" +
            $"  requires {invAt} s {Obj} {Perm} {Model}\n" +
            $"  ensures  {inv} s #{Perm} {Model}",
            "{\n" +
            $"  unfold ({invAt} s {Obj} {Perm} {Model});\n" +
            $"  fold ({inv} s #{Perm} {Model});\n" +
            "}");

        // R9.22. The converse, with the record left unnamed. It does not recover a
        // forgotten index: it yields *some* record, about which nothing is known but that
        // it is the one the reference denotes, and a runtime type test is what then says
        // which class built it.
        parts.Code(
            $"ghost fn {Names.ClassIndex(c.Name)}{tb.Implicit} (s: {self})" +
            $" (#{Perm}: perm) (#{Model}: erased {model})\n" +
            $"  requires {inv} s #{Perm} {Model}\n" +
            $"  ensures  exists* ({Obj}: {obj}). {invAt} s (hide {Obj}) {Perm} {Model}",
            "{\n" +
            $"  unfold ({inv} s #{Perm} {Model});\n" +
            $"  with {Obj}. assert ({at}{tb.ImplicitArguments} {Obj} {Perm} {Model});\n" +
            $"  fold ({invAt} s (hide {Obj}) {Perm} {Model});\n" +
            "}");

        // R9.18. Opening and closing the indexed invariant. A descendant has to reach the
        // resource its parent's invariant carries, in order to re-read it at its own model;
        // since the definition is not exported these two are the only way, and they are
        // what the casts across one inheritance edge are written with.
        var raw = $"(reveal {Obj}).pkg.inv (reveal {Obj}).rep {Perm} {Model}";
        parts.Code(
            $"ghost fn {Names.ClassElimAt(c.Name)}{tb.Implicit} (s: {self}) ({Obj}: erased {obj})" +
            $" (#{Perm}: perm) (#{Model}: erased {model})\n" +
            $"  requires {invAt} s {Obj} {Perm} {Model}\n" +
            $"  ensures  {raw} ** pure ({isP} s (reveal {Obj}))",
            "{\n" +
            $"  unfold ({invAt} s {Obj} {Perm} {Model});\n" +
            $"  rewrite ({at} {Obj} {Perm} {Model}) as ({raw});\n" +
            "}");

        parts.Code(
            $"ghost fn {Names.ClassIntroAt(c.Name)}{tb.Implicit} (s: {self}) ({Obj}: erased {obj})" +
            $" (#{Perm}: perm) (#{Model}: erased {model})\n" +
            $"  requires {raw} ** pure ({isP} s (reveal {Obj}))\n" +
            $"  ensures  {invAt} s {Obj} {Perm} {Model}",
            "{\n" +
            $"  rewrite ({raw}) as ({at} {Obj} {Perm} {Model});\n" +
            $"  fold ({invAt} s {Obj} {Perm} {Model});\n" +
            "}");

        // R9.18. Making a reference from an object record, and recovering the record from
        // the reference. These two and `is` are the whole of what an encoding supplies; at
        // the root they are `mkdyn` and R9.13's recovery, and at an intermediate class they
        // are the parent's, one `sub` field further in.
        parts.Code(
            $"fn {Names.ClassRef(c.Name)}{tb.Implicit} (o: {obj})\n" +
            $"  returns  s: {self}\n" +
            $"  ensures  pure ({isP} s o)",
            "{\n" +
            (parent is null
                ? "  (Dn.mkdyn o)\n"
                : $"  ({Names.ClassModule(parent.Name)}.{Names.ClassRef(parent.Name)}" +
                  $" ({Names.ClassView(c.Name)} o))\n") +
            "}");

        parts.Code(
            $"fn {objAt}{tb.Implicit} (s: {self}) ({Obj}: erased {obj})\n" +
            $"  requires pure ({isP} s (reveal {Obj}))\n" +
            $"  returns  ob: {obj}\n" +
            $"  ensures  pure (ob == reveal {Obj})",
            "{\n" +
            (parent is null
                ? $"  CAs.recover #{obj} #{Obj} s\n"
                // R9.18. One level further: the parent hands back the record this class
                // presents as, and `sub` is where that record put this one.
                : $"  let pob = {Names.ClassModule(parent.Name)}.{Names.ClassObjAt(parent.Name)}" +
                  $" s (hide ({Names.ClassView(c.Name)} (reveal {Obj})));\n" +
                  $"  CAs.recover #{obj} #{Obj} pob.sub\n") +
            "}");

        // R9.17. The two operations that make the dyn private. `pack` is what a reference
        // conversion is (R9.15): an object record becomes a reference, and the invariant
        // follows it. Every subclass's upcast is this call, so `Dn.mkdyn` is written once
        // in the whole translation.
        parts.Code(
            $"fn {Names.ClassPack(c.Name)}{tb.Implicit} ({Obj}: {obj}) (#{Perm}: perm) (#{Model}: erased {model})\n" +
            $"  requires {Obj}.pkg.inv {Obj}.rep {Perm} {Model}\n" +
            $"  returns  s: {self}\n" +
            $"  ensures  {invAt} s (hide {Obj}) {Perm} {Model}",
            "{\n" +
            $"  let s = {Names.ClassRef(c.Name)} {Obj};\n" +
            $"  rewrite ({Obj}.pkg.inv {Obj}.rep {Perm} {Model}) as ({at} {Obj} {Perm} {Model});\n" +
            $"  fold ({invAt} s (hide {Obj}) {Perm} {Model});\n" +
            "  s\n" +
            "}");

        // R9.16/R9.17. And `unpack` is what a checked downcast is: a reference whose index
        // names the record it was packed from gives that record's representation back.
        // Reading `o.rep` out directly would need a coercion across `o.pkg.impl == impl`,
        // which is only propositionally true; going back through `mkdyn` keeps everything
        // a dyn, and congruence on the box then delivers the equation `recover` asks for.
        var pkg = "v";
        var made = $"({{ pkg = {pkg}; rep = reveal x; sub = reveal sub }})";
        parts.Private($"let {Names.ClassBox(c.Name)}{tb.Implicit} (o: {obj}) : Dn.dyn = Dn.mkdyn o.rep");

        parts.Code(
            $"fn {Names.ClassUnpack(c.Name)}{tb.Implicit} ({pkg}: {tb.App(Names.ClassVtbl(c.Name))}) (x: erased {pkg}.impl)" +
            $" (sub: erased Dn.dyn) (s: {self}) (#{Perm}: perm) (#{Model}: erased {model})\n" +
            $"  requires {invAt} s (hide {made}) {Perm} {Model}\n" +
            $"  returns  r: {pkg}.impl\n" +
            $"  ensures  {pkg}.inv r {Perm} {Model} ** pure (r == reveal x)",
            "{\n" +
            $"  unfold ({invAt} s (hide {made}) {Perm} {Model});\n" +
            $"  let ob = {objAt} s (hide {made});\n" +
            $"  let r = CAs.recover #{pkg}.impl #x ({Names.ClassBox(c.Name)} ob);\n" +
            $"  rewrite ({at} {made} {Perm} {Model}) as ({pkg}.inv r {Perm} {Model});\n" +
            "  r\n" +
            "}");

        if (HierarchyShares(c)) EmitShareGather(parts, c);
        if (knots) EmitRootConversions(parts, c);
        foreach (var v in slots) EmitDispatch(parts, c, v);

        // R9.18. The two casts across this one inheritance edge. They are the *whole* of
        // what depth costs: a client that upcasts a Square to a Shape does it in two steps,
        // each of which is the two-level rule, and neither step knows about the other.
        if (parent is not null) EmitInnerCasts(parts, c, parent);

        // R9.27. A knot's slot names this class's own type and invariant, and the shared
        // renderers qualify those; F* reads a self-qualified name as a dependency cycle.
        var selfRef = new System.Text.RegularExpressions.Regex($@"\b{Names.ClassModule(c.Name)}\.");
        return (selfRef.Replace(parts.Iface.ToString(), ""), selfRef.Replace(parts.Impl.ToString(), ""));
    }

    /// <summary>
    /// R9.6. The base's model as a function of this class's — the <c>override</c> of the
    /// base's <c>[Model]</c> member. Identical for an intermediate class and a leaf, which
    /// is the point: a class is a refinement of its parent for the same reason at every
    /// depth.
    /// </summary>
    private string Forget(IrClass c, IrClass parent)
    {
        var tb = TypeBinders.Of(c);
        var pModel = ParentType(c, Names.ClassModel(parent.Name));
        var scope = new SpecScope { DefiningClass = c.Name };
        scope.Bind(c.ModelMember, new Term(Model, MethodPlan.KindOf(c.ModelType), c.ModelType));
        var forget = c.ForgetBody is null
            ? Model
            : MethodPlan.KindOf(parent.ModelType) == TermKind.Math
                ? spec.Math(c.ForgetBody, scope)
                : spec.Emit(c.ForgetBody, scope).Text;
        return $"let {Names.ClassForget(c.Name)}{tb.Implicit} ({Model}: {tb.App(Names.ClassModel(c.Name))}) : {pModel} =\n" +
               $"  {forget}";
    }

    /// <summary>
    /// R9.18. The derived vtable: an arbitrary vtable of this class, read as one of its
    /// parent's.
    ///
    /// <para>This is the whole content of "an intermediate class is still a subclass". The
    /// parent's <c>impl</c> is instantiated to *this* class's representation type, its
    /// <c>inv</c> to this class's invariant existentially quantified over the models that
    /// forget to the parent's, and each of its slots to a wrapper that opens that
    /// existential, dispatches one level down and closes it again. A leaf therefore fills
    /// exactly one vtable — its immediate parent's — and every ancestor's follows.</para>
    /// </summary>
    private void EmitDerived(Parts parts, IrClass c, IrClass parent, ImmutableArray<IrMethod> inherited)
    {
        var tb = TypeBinders.Of(c);
        var pMod = Names.ClassModule(parent.Name);
        var pModel = ParentType(c, Names.ClassModel(parent.Name));
        var vtbl = tb.App(Names.ClassVtbl(c.Name));
        var asBase = Names.ClassAsBase(c.Name, parent.Name);
        var forget = Names.ClassForget(c.Name);
        var own = "own";

        // R9.14, at a vtable rather than at a reference: the same view a leaf takes of its
        // own invariant, taken instead of a vtable applied to a representation, because
        // that is what an intermediate class has and a leaf's representation is not.
        parts.Private(
            $"let {asBase}{tb.Implicit} (qp: {vtbl}) (x: qp.impl) ({Perm}: perm) ({Model}: {pModel}) : slprop =\n" +
            $"  exists* ({own}: {tb.App(Names.ClassModel(c.Name))}). qp.inv x {Perm} {own} **" +
            $" pure ({Model} == {forget} {own})");

        foreach (var v in inherited) EmitDerivedSlot(parts, c, parent, v);

        var half = $"({Perm} /. 2.0R)";
        var alt = Names.Alt(Model);
        if (HierarchyShares(c)) parts.Private(
            $"ghost fn {Names.ClassPkgSlot(c.Name, "share")}{tb.Implicit} (qp: {vtbl}) (x: qp.impl)" +
            $" (#{Perm}: perm) (#{Model}: erased {pModel})\n" +
            $"  requires {asBase} qp x {Perm} {Model}\n" +
            $"  ensures  {asBase} qp x {half} {Model} ** {asBase} qp x {half} {Model}\n" +
            "{\n" +
            $"  unfold ({asBase} qp x {Perm} {Model});\n" +
            $"  with {own}. assert (qp.inv x {Perm} {own});\n" +
            "  let f = qp.tbl.vshare;\n" +
            $"  f x #{Perm} #{own};\n" +
            $"  fold ({asBase} qp x {half} {Model});\n" +
            $"  fold ({asBase} qp x {half} {Model});\n" +
            "}");

        if (HierarchyShares(c)) parts.Private(
            "[@@allow_ambiguous]\n" +
            $"ghost fn {Names.ClassPkgSlot(c.Name, "gather")}{tb.Implicit} (qp: {vtbl}) (x: qp.impl)" +
            $" ({Perm}: perm) (q: perm) (#{Model}: erased {pModel}) (#{alt}: erased {pModel})\n" +
            $"  requires {asBase} qp x {Perm} {Model} ** {asBase} qp x q {alt}\n" +
            $"  ensures  {asBase} qp x ({Perm} +. q) {Model} **" +
            $" pure (reveal {Model} == reveal {alt})\n" +
            "{\n" +
            $"  unfold ({asBase} qp x {Perm} {Model});\n" +
            $"  with {own}. assert (qp.inv x {Perm} {own});\n" +
            $"  unfold ({asBase} qp x q {alt});\n" +
            $"  with {own}2. assert (qp.inv x q {own}2);\n" +
            "  let g = qp.tbl.vgather;\n" +
            $"  g x {Perm} q #{own} #{own}2;\n" +
            $"  fold ({asBase} qp x ({Perm} +. q) {Model});\n" +
            "}");

        // F33 again: the meta-argument-defaulted permission binder does not match a vtable
        // field type, so every slot is eta-expanded here exactly as a leaf's is.
        // R9.26. The table is its own definition, at its own type, so that each slot's
        // lambda is checked against the slot's type and not against an unknown.
        var pkgName = Names.ClassBasePkg(c.Name, parent.Name);
        var pkgInv = $"({pkgName}_inv qp)";
        var pkg = new StringBuilder();
        pkg.AppendLine($"unfold let {pkgName}_inv{tb.Implicit} (qp: {vtbl}) : qp.impl -> perm -> {pModel} -> slprop =");
        pkg.AppendLine($"  fun (x: qp.impl) ({Perm}: perm) ({Model}: {pModel}) -> {asBase} qp x {Perm} {Model}");
        pkg.AppendLine($"let {pkgName}_slots{tb.Implicit} (qp: {vtbl}) :" +
                       $" {ParentType(c, Names.ClassSlots(parent.Name))} qp.impl {pkgInv} =");
        pkg.AppendLine($"  {ParentType(c, Names.ClassMkSlots(parent.Name))} qp.impl {pkgInv}");
        foreach (var v in inherited)
        {
            var plan = SlotPlan(parent, v, "x", "qp.impl",
                (p, m) => $"{asBase} qp x {p} {m}", c);
            var pass = string.Concat(Value(v).Select(p => " " + Names.Local(p.Name)));
            pkg.AppendLine($"  (fun {string.Join(" ", plan.Binders)} ->");
            pkg.AppendLine($"    {Names.ClassPkgSlot(c.Name, Member(v))} qp x{pass}{GhostArguments(plan)})");
        }
        if (HierarchyShares(c))
        {
            pkg.AppendLine($"  (fun (x: qp.impl) (#{Perm}: perm) (#{Model}: erased {pModel}) ->");
            pkg.AppendLine($"    {Names.ClassPkgSlot(c.Name, "share")} qp x #{Perm} #{Model})");
            pkg.AppendLine($"  (fun (x: qp.impl) ({Perm}: perm) (q: perm)" +
                           $" (#{Model}: erased {pModel}) (#{alt}: erased {pModel}) ->");
            pkg.AppendLine($"    {Names.ClassPkgSlot(c.Name, "gather")} qp x {Perm} q #{Model} #{alt})");
        }
        pkg.AppendLine($"let {pkgName}{tb.Implicit} (qp: {vtbl}) :" +
                       $" {ParentType(c, Names.ClassVtbl(parent.Name))} =");
        pkg.Append($"  {{ impl = qp.impl; inv = {pkgInv}; tbl = {pkgName}_slots qp }}");
        parts.Private(pkg.ToString());

        // R9.18. The parent object record a value of this class presents as. `sub` carries
        // this class's own record back, so the view is a pure function and both casts are
        // free: the reference is the same value, and only the invariant changes.
        parts.Public(
            $"{Names.ClassView(c.Name)}{tb.Implicit} (o: {tb.App(Names.ClassObj(c.Name))}) : {ParentType(c, Names.ClassObj(parent.Name))}",
            $"let {Names.ClassView(c.Name)}{tb.Implicit} (o: {tb.App(Names.ClassObj(c.Name))}) :" +
            $" {ParentType(c, Names.ClassObj(parent.Name))} =\n" +
            // R9.26. Both `impl`s are the one projector of `Dispatch.vt` at different
            // indices, which the unifier compares index by index without unfolding the
            // package, so the equation goes to SMT.
            $"  {{ pkg = {Names.ClassBasePkg(c.Name, parent.Name)} o.pkg; rep = coerce_eq () o.rep;" +
            " sub = Dn.mkdyn o }");
    }

    /// <summary>
    /// R9.18. One inherited method's derived implementation: open the existential the
    /// parent's view hides, dispatch through <em>this</em> class's vtable, close it again.
    ///
    /// <para>The proof that the parent's contract holds is the whole of R9.7 restated one
    /// level up, and is discharged by the model equation alone: the slot's own contract is
    /// this class's reading of the same C# annotation, which R9.19 composes with
    /// <c>forget</c>, and the view says the parent's model *is* that composition.</para>
    /// </summary>
    private void EmitDerivedSlot(Parts parts, IrClass c, IrClass parent, IrMethod v)
    {
        var tb = TypeBinders.Of(c);
        var pMod = Names.ClassModule(parent.Name);
        var pModel = ParentType(c, Names.ClassModel(parent.Name));
        var asBase = Names.ClassAsBase(c.Name, parent.Name);
        var moves = !v.IsReadOnly;
        var plan = SlotPlan(parent, v, "x", "qp.impl",
            (p, m) => $"{asBase} qp x {p} {m}", c);
        var perm = moves ? Full : Perm;
        var own = "own";
        var postOwn = "post_own";
        var args = string.Concat(Value(v).Select(p => " " + Names.Local(p.Name)));
        var isVoid = v.ReturnType is IrPrim { Kind: PrimKind.Void };

        var sig = new StringBuilder();
        sig.AppendLine($"{Fn(v)} {Names.ClassPkgSlot(c.Name, Member(v))}{tb.Implicit} (qp: {tb.App(Names.ClassVtbl(c.Name))})" +
                       $" {string.Join(" ", plan.Binders)}");
        sig.AppendLine($"  requires {plan.Requires}");
        if (!isVoid) sig.AppendLine($"  returns  {Ret}: {Types.Render(v.ReturnType)}");
        sig.Append($"  ensures  {plan.Ensures}");
        if (plan.Raises is not null) sig.Append($"\n  raises {plan.Raises}");

        var body = new StringBuilder();
        body.AppendLine("{");
        body.AppendLine($"  unfold ({asBase} qp x {perm} {Model});");
        body.AppendLine($"  with {own}. assert (qp.inv x {perm} {own});");
        // F31: a stored Pulse computation must be let-bound before it is applied.
        body.AppendLine($"  let f = qp.tbl.{Names.VtblSlot(Member(v))};");
        if (plan.Raises is not null) body.AppendLine($"  let invoke = {InvokeName(c, v)}{tb.Arguments};");
        // R9.12b, the same rule at the other dispatch site: bound when there is a value,
        // returned after the fold, in both branches.
        var call = plan.Raises is null
            ? $"f x{args}{GhostArguments(plan, own)}"
            : $"invoke qp x{args}{GhostArguments(plan, own)}";
        var cleanup = new StringBuilder();
        if (moves)
        {
            cleanup.AppendLine($"  with {postOwn}. assert (qp.inv x {perm} {postOwn});");
            cleanup.AppendLine($"  fold ({asBase} qp x {perm} ({Names.ClassForget(c.Name)} {postOwn}));");
        }
        else
        {
            cleanup.AppendLine($"  fold ({asBase} qp x {perm} {Model});");
        }
        body.Append(CallAndRestore(call, cleanup.ToString(), !isVoid, plan.Raises is not null));
        body.Append("}");
        parts.Private(sig + "\n" + body);
    }

    /// <summary>
    /// R9.18. The two casts across one inheritance edge, for an intermediate class. They
    /// are R9.15a and R9.16 with the leaf's representation replaced by this class's object
    /// record, and they are ghost in substance: the reference handed back is the one that
    /// came in, because in this encoding an upcast changes the invariant and not the value.
    /// </summary>
    private static void EmitInnerCasts(Parts parts, IrClass c, IrClass parent)
    {
        var tb = TypeBinders.Of(c);
        var pMod = Names.ClassModule(parent.Name);
        var pModel = ParentType(c, Names.ClassModel(parent.Name));
        var pSelf = ParentType(c, Names.ClassType(parent.Name));
        var model = tb.App(Names.ClassModel(c.Name));
        var obj = tb.App(Names.ClassObj(c.Name));
        var self = tb.App(Names.ClassType(c.Name));
        var asBase = Names.ClassAsBase(c.Name, parent.Name);
        var view = $"({Names.ClassView(c.Name)} (reveal {Obj}))";
        var pInvAt = $"{pMod}.{Names.ClassInvAt(parent.Name)}";
        var forget = $"({Names.ClassForget(c.Name)} (reveal {Model}))";
        var raw = $"{view}.pkg.inv {view}.rep {Perm}";

        parts.Code(
            $"fn {Names.UpcastToAt(c.Name, parent.Name)}{tb.Implicit} (s: {self}) ({Obj}: erased {obj})" +
            $" (#{Perm}: perm) (#{Model}: erased {model})\n" +
            $"  requires {Names.ClassInvAt(c.Name)} s {Obj} {Perm} {Model}\n" +
            $"  returns  r: {pSelf}\n" +
            $"  ensures  {pInvAt} r (hide {view}) {Perm} {forget}",
            "{\n" +
            $"  {Names.ClassElimAt(c.Name)} s {Obj} #{Perm} #{Model};\n" +
            $"  fold ({asBase} (reveal {Obj}).pkg (reveal {Obj}).rep {Perm} {forget});\n" +
            $"  rewrite ({asBase} (reveal {Obj}).pkg (reveal {Obj}).rep {Perm} {forget})" +
            $" as ({raw} {forget});\n" +
            $"  {pMod}.{Names.ClassIntroAt(parent.Name)} s (hide {view}) #{Perm} #{forget};\n" +
            "  s\n" +
            "}");

        // R9.18. And with the index dropped. A `Quadrilateral` this method was handed
        // rather than made has no known object record, and C# converts it to a `Shape`
        // just the same; the index is what a later downcast needs, so a conversion that
        // starts without one ends without one.
        parts.Code(
            $"fn {Names.UpcastTo(c.Name, parent.Name)}{tb.Implicit} (s: {self})" +
            $" (#{Perm}: perm) (#{Model}: erased {model})\n" +
            $"  requires {Names.ClassInv(c.Name)} s #{Perm} {Model}\n" +
            $"  returns  r: {pSelf}\n" +
            $"  ensures  {pMod}.{Names.ClassInv(parent.Name)} r #{Perm} {forget}",
            "{\n" +
            $"  unfold ({Names.ClassInv(c.Name)} s #{Perm} {Model});\n" +
            $"  with {Obj}. assert ({Names.ClassAt(c.Name)}{tb.ImplicitArguments} {Obj} {Perm} {Model});\n" +
            $"  fold ({Names.ClassInvAt(c.Name)} s (hide {Obj}) {Perm} {Model});\n" +
            $"  let r = {Names.UpcastToAt(c.Name, parent.Name)} s (hide {Obj}) #{Perm} #{Model};\n" +
            $"  {pMod}.{Names.ClassForgetImpl(parent.Name)} r" +
            $" (hide ({Names.ClassView(c.Name)} {Obj})) #{Perm} #{forget};\n" +
            "  r\n" +
            "}");

        // R9.16. The checked downcast across the inner edge. What the caller must know is
        // *which* object record the reference denotes, and that is exactly what C# would
        // test for; the model it gets back is existential because forgetting is not
        // injective — a Shape model does not determine the Quadrilateral it came from.
        parts.Code(
            $"fn {Names.DowncastFrom(c.Name, parent.Name)}{tb.Implicit} (s: {pSelf})" +
            $" (#{Obj}: erased {obj}) (#{Perm}: perm) (#{Model}: erased {pModel})\n" +
            $"  requires {pInvAt} s (hide {view}) {Perm} {Model}\n" +
            $"  returns  r: {self}\n" +
            $"  ensures  exists* own. {Names.ClassInvAt(c.Name)} r {Obj} {Perm} own **" +
            $" pure (reveal {Model} == {Names.ClassForget(c.Name)} own)",
            "{\n" +
            $"  {pMod}.{Names.ClassElimAt(parent.Name)} s (hide {view}) #{Perm} #{Model};\n" +
            $"  rewrite ({raw} {Model})" +
            $" as ({asBase} (reveal {Obj}).pkg (reveal {Obj}).rep {Perm} {Model});\n" +
            $"  unfold ({asBase} (reveal {Obj}).pkg (reveal {Obj}).rep {Perm} {Model});\n" +
            $"  with own. assert ((reveal {Obj}).pkg.inv (reveal {Obj}).rep {Perm} own);\n" +
            $"  {Names.ClassIntroAt(c.Name)} s {Obj} #{Perm} #own;\n" +
            "  s\n" +
            "}");

        EmitInnerTryCast(parts, c, parent);
    }

    /// <summary>
    /// R9.22. The runtime-tested downcast across an inner edge. The record asked about is
    /// the parent's; it is this class's exactly when it is <c>view o</c> for some record
    /// <c>o</c> of this class, because R9.18's upcast is the only way such a record is
    /// made. The reference that comes back is the one that went in (R9.18), so the
    /// postcondition says so, and the restore at the end of the guarded branch needs it.
    /// </summary>
    private static void EmitInnerTryCast(Parts parts, IrClass c, IrClass parent)
    {
        var tb = TypeBinders.Of(c);
        var pMod = Names.ClassModule(parent.Name);
        var pModel = ParentType(c, Names.ClassModel(parent.Name));
        var pSelf = ParentType(c, Names.ClassType(parent.Name));
        var pObj = ParentType(c, Names.ClassObj(parent.Name));
        var model = tb.App(Names.ClassModel(c.Name));
        var obj = tb.App(Names.ClassObj(c.Name));
        var self = tb.App(Names.ClassType(c.Name));
        var asBase = Names.ClassAsBase(c.Name, parent.Name);
        var inv = Names.ClassInv(c.Name);
        var forget = Names.ClassForget(c.Name);
        var viewOf = Names.ClassView(c.Name);
        var pInv = $"{pMod}.{Names.ClassInv(parent.Name)}";
        var pInvAt = $"{pMod}.{Names.ClassInvAt(parent.Name)}";
        var built = Names.TryDowncastFrom(c.Name, parent.Name) + "_is";
        var post = Names.TryDowncastPost(c.Name, parent.Name);
        var pa = tb.ImplicitArguments;

        parts.Shared(
            $"let {built}{tb.Implicit} (ob: {pObj}) : prop =\n" +
            $"  exists (o: {obj}). ob == {viewOf} o");

        var postSig = $"{post}{tb.Implicit} (s: {pSelf}) ({Perm}: perm) ({Model}: {pModel})" +
                      $" (r: option {self}) : slprop";
        parts.Shared(
            $"let {postSig} =\n" +
            "  match r with\n" +
            $"  | Some x -> exists* (own: {model}). {inv} x #{Perm} own **\n" +
            $"      pure ({Model} == {forget} own /\\ x === s)\n" +
            $"  | None -> {pInv} s #{Perm} {Model}");

        var w = "(reveal w)";
        var vw = $"({viewOf} {w})";
        parts.Code(
            $"divergent fn {Names.TryDowncastFrom(c.Name, parent.Name)}{tb.Implicit} (s: {pSelf})" +
            $" (#{Perm}: perm) (#{Model}: erased {pModel})\n" +
            $"  requires {pInv} s #{Perm} {Model}\n" +
            $"  returns  r: option {self}\n" +
            $"  ensures  {post}{pa} s {Perm} (reveal {Model}) r",
            "{\n" +
            $"  {pMod}.{Names.ClassIndex(parent.Name)} s #{Perm} #{Model};\n" +
            $"  with {Obj}. assert ({pInvAt} s (hide {Obj}) {Perm} {Model});\n" +
            $"  {pMod}.{Names.ClassElimAt(parent.Name)} s (hide {Obj}) #{Perm} #{Model};\n" +
            $"  let ob = {pMod}.{Names.ClassObjAt(parent.Name)} s (hide {Obj});\n" +
            $"  {pMod}.{Names.ClassIntroAt(parent.Name)} s (hide {Obj}) #{Perm} #{Model};\n" +
            $"  let k = CAs.try_recover #(u: unit {{ {built}{pa} ob }}) #unit #(hide ()) (Dn.mkdyn ());\n" +
            "  match k {\n" +
            "    Some u -> {\n" +
            $"      let w = FStar.IndefiniteDescription.indefinite_description_tot ({obj})\n" +
            $"                (fun o -> ob == {viewOf} o);\n" +
            $"      rewrite ({pInvAt} s (hide {Obj}) {Perm} {Model})\n" +
            $"           as ({pInvAt} s (hide {vw}) {Perm} {Model});\n" +
            $"      {pMod}.{Names.ClassElimAt(parent.Name)} s (hide {vw}) #{Perm} #{Model};\n" +
            $"      rewrite ({vw}.pkg.inv {vw}.rep {Perm} {Model})" +
            $" as ({asBase} {w}.pkg {w}.rep {Perm} {Model});\n" +
            $"      unfold ({asBase} {w}.pkg {w}.rep {Perm} {Model});\n" +
            $"      with own. assert ({w}.pkg.inv {w}.rep {Perm} own);\n" +
            $"      {Names.ClassIntroAt(c.Name)} s w #{Perm} #own;\n" +
            $"      {Names.ClassForgetImpl(c.Name)} s w #{Perm} #own;\n" +
            $"      fold ({post}{pa} s {Perm} (reveal {Model}) (Some s));\n" +
            "      Some s\n" +
            "    }\n" +
            "    None -> {\n" +
            $"      {pMod}.{Names.ClassForgetImpl(parent.Name)} s (hide {Obj}) #{Perm} #{Model};\n" +
            $"      fold ({post}{pa} s {Perm} (reveal {Model}) None);\n" +
            $"      None #({self})\n" +
            "    }\n" +
            "  }\n" +
            "}");

        var fo = $"({forget} (reveal own))";
        var vo = $"({viewOf} {Obj})";
        parts.Code(
            $"ghost fn {Names.RestoreTo(c.Name, parent.Name)}{tb.Implicit} (s: {pSelf}) (x: {self})" +
            $" (#{Perm}: perm) (#own: erased {model})\n" +
            $"  requires {inv} x #{Perm} (reveal own) ** pure (x === s)\n" +
            $"  ensures  {pInv} s #{Perm} {fo}",
            "{\n" +
            $"  {Names.ClassIndex(c.Name)} x #{Perm} #own;\n" +
            $"  with {Obj}. assert ({Names.ClassInvAt(c.Name)} x (hide {Obj}) {Perm} (reveal own));\n" +
            $"  {Names.ClassElimAt(c.Name)} x (hide {Obj}) #{Perm} #own;\n" +
            $"  fold ({asBase} {Obj}.pkg {Obj}.rep {Perm} {fo});\n" +
            $"  rewrite ({asBase} {Obj}.pkg {Obj}.rep {Perm} {fo}) as ({vo}.pkg.inv {vo}.rep {Perm} {fo});\n" +
            $"  {pMod}.{Names.ClassIntroAt(parent.Name)} s (hide {vo}) #{Perm} #{fo};\n" +
            $"  {pMod}.{Names.ClassForgetImpl(parent.Name)} s (hide {vo}) #{Perm} #{fo};\n" +
            "}");
    }

    /// <summary>
    /// R9.9. A vtable slot's type: the virtual method's contract with the receiver read as
    /// the vtable's own <c>inv x p m</c>. It is generated here rather than through
    /// <see cref="MethodPlan"/> because a slot's <c>inv</c> takes its permission
    /// positionally, where R4.10's takes it as F21's meta-argument-defaulted implicit.
    /// </summary>
    private string SlotType(IrClass c, IrMethod v)
    {
        var knot = c.BaseType is null && IsKnot(v) ? KnotOf(c, null) : null;
        var plan = SlotPlan(c, v, "x", "impl", (p, m) => $"inv x {p} {m}", knot: knot);
        var binders = string.Join(" -> ", plan.Binders.Select(b => b.Substring(1, b.Length - 2)));
        // R9.27. A knot slot is also handed its receiver's class (`Dispatch.same_class`).
        if (knot is not null) binders = $"({Names.Up}: {UpType(c, null, "impl", "inv")}) -> " + binders;
        var result = plan.Raises is null ? Types.Render(v.ReturnType)
            : $"{Effects}.native_outcome exn ({Types.Render(v.ReturnType)})";
        var stt = $"{Stt(v)} ({result}) ({plan.Requires})\n" +
                  $"                      ({OutcomePost(plan)})";
        // D4. The slot names the record it is a field of, under `exists*`: not strictly
        // positive, so it is admitted only behind `Dv`, and the slot is divergent.
        return $"{binders} ->\n           {(knot is null ? stt : $"Dv ({stt})")}";
    }

    /// <summary>
    /// D4. Whether a slot returns its own root class. The root's object record is defined
    /// by its slots, so such a slot is a recursive occurrence of the record (a knot).
    /// </summary>
    internal static bool IsKnot(IrMethod v) =>
        v.ReturnType is IrClassType { Plain: false, Nullable: false } rt && rt.Name == v.DeclaringClass;

    /// <summary>
    /// R9.27. The type of a knot slot's <c>up</c>: making an object of the class whose
    /// representation is <paramref name="impl"/> and invariant <paramref name="inv"/>.
    /// </summary>
    internal static string UpType(IrClass root, IrClass? from, string impl, string inv) =>
        UpType(from is null ? TypeBinders.Of(root).App(Names.ClassSlots(root.Name))
            : ParentType(from, Names.ClassSlots(root.Name)), impl, inv);

    internal static string UpType(string slots, string impl, string inv) =>
        $"{Dispatch}.same_class #_ #({slots}) {impl} {inv}";

    internal static string KnotCallName(IrClass c, IrMethod v) => Names.Dispatch(c.Name, Member(v)) + "_call";

    internal static string KnotWrapperName(IrClass leaf, IrMethod v) =>
        Names.ClassVtblValue(leaf.Name) + "_" + Member(v);

    /// <summary>
    /// D4. A result of the root's type, as a slot owns it: through the root's object record
    /// and <c>Dispatch.root_inv_at</c>, written in <paramref name="from"/>'s module (the
    /// root's own when null).
    /// </summary>
    private static MethodPlan.KnotResult KnotOf(IrClass root, IrClass? from)
    {
        var slotsApp = from is null ? TypeBinders.Of(root).App(Names.ClassSlots(root.Name))
            : ParentType(from, Names.ClassSlots(root.Name));
        var toDyn = from is null ? Names.ClassToDyn(root.Name)
            : $"{Names.ClassModule(root.Name)}.{Names.ClassToDyn(root.Name)}";
        return new(root.Name, $"{Dispatch}.obj ({slotsApp})",
            (r, o, m) => $"{Dispatch}.root_inv_at #_ #({slotsApp}) ({toDyn} {r}) {o} 1.0R {m}",
            (r, m) => $"{Dispatch}.root_inv #_ #({slotsApp}) ({toDyn} {r}) 1.0R {m}");
    }

    /// <summary>
    /// D4. Calling a knot slot. Its field is a <c>Dv</c> arrow, which a Pulse body cannot
    /// apply; <c>hide_div</c> makes the application the <c>stt_div</c> computation it is.
    /// </summary>
    private void EmitKnotCall(Parts parts, IrClass c, IrMethod v)
    {
        var tb = TypeBinders.Of(c);
        var plan = SlotPlan(c, v, "x", "qp.impl", (p, m) => $"qp.inv x {p} {m}", knot: KnotOf(c, null));
        var args = string.Concat(Value(v).Select(p => " " + Names.Local(p.Name)));
        parts.Private($"let {KnotCallName(c, v)}{tb.Explicit} (qp: {tb.App(Names.ClassVtbl(c.Name))})" +
            $" ({Names.Up}: {UpType(c, null, "qp.impl", "qp.inv")})" +
            $" {string.Join(" ", plan.Binders)}\n" +
            $"  : stt_div ({(plan.Raises is null ? Types.Render(v.ReturnType) : $"{Effects}.outcome exn ({Types.Render(v.ReturnType)})")})" +
            $" ({plan.Requires}) ({OutcomePost(plan)}) =\n" +
            $"  hide_div (fun () -> qp.tbl.{Names.VtblSlot(Member(v))} {Names.Up} x{args}{GhostArguments(plan)})");
    }

    /// <summary>
    /// D4. The root's invariants and <c>Dispatch.root_inv</c> are the same resource, the
    /// one named through the reference and the other through its <c>dyn</c>. A leaf filling
    /// a knot slot converts its result one way, and dispatch converts it back.
    /// </summary>
    private void EmitRootConversions(Parts parts, IrClass c)
    {
        var tb = TypeBinders.Of(c);
        var model = tb.App(Names.ClassModel(c.Name));
        var self = tb.App(Names.ClassType(c.Name));
        var obj = tb.App(Names.ClassObj(c.Name));
        var at = Names.ClassAt(c.Name);
        var invAt = Names.ClassInvAt(c.Name);
        var inv = Names.ClassInv(c.Name);
        var knot = KnotOf(c, null);
        var rootAt = knot.InvAt("s", Obj, Model).Replace(" 1.0R ", $" {Perm} ");
        var root = knot.Inv("s", Model).Replace(" 1.0R ", $" {Perm} ");
        var raw = $"(reveal {Obj}).pkg.inv (reveal {Obj}).rep {Perm} {Model}";
        var binders = $" (#{Perm}: perm) (#{Model}: erased {model})";
        parts.Code(
            $"ghost fn {Names.ClassToRootAt(c.Name)}{tb.Implicit} (s: {self}) ({Obj}: erased {obj}){binders}\n" +
            $"  requires {invAt} s {Obj} {Perm} {Model}\n" +
            $"  ensures  {rootAt}",
            "{\n" +
            $"  unfold ({invAt} s {Obj} {Perm} {Model});\n" +
            $"  rewrite ({at} {Obj} {Perm} {Model}) as ({raw});\n" +
            $"  fold ({rootAt});\n" +
            "}");
        parts.Code(
            $"ghost fn {Names.ClassOfRootAt(c.Name)}{tb.Implicit} (s: {self}) ({Obj}: erased {obj}){binders}\n" +
            $"  requires {rootAt}\n" +
            $"  ensures  {invAt} s {Obj} {Perm} {Model}",
            "{\n" +
            $"  unfold ({rootAt});\n" +
            $"  rewrite ({raw}) as ({at} {Obj} {Perm} {Model});\n" +
            $"  fold ({invAt} s {Obj} {Perm} {Model});\n" +
            "}");
        parts.Code(
            $"ghost fn {Names.ClassToRoot(c.Name)}{tb.Implicit} (s: {self}){binders}\n" +
            $"  requires {inv} s #{Perm} {Model}\n" +
            $"  ensures  {root}",
            "{\n" +
            $"  {Names.ClassIndex(c.Name)} s #{Perm} #{Model};\n" +
            $"  with {Obj}. assert ({invAt} s (hide {Obj}) {Perm} {Model});\n" +
            $"  {Names.ClassToRootAt(c.Name)} s (hide {Obj}) #{Perm} #{Model};\n" +
            $"  fold ({root});\n" +
            "}");
        parts.Code(
            $"ghost fn {Names.ClassOfRoot(c.Name)}{tb.Implicit} (s: {self}){binders}\n" +
            $"  requires {root}\n" +
            $"  ensures  {inv} s #{Perm} {Model}",
            "{\n" +
            $"  unfold ({root});\n" +
            $"  with {Obj}. assert ({knot.InvAt("s", $"(hide {Obj})", Model).Replace(" 1.0R ", $" {Perm} ")});\n" +
            $"  {Names.ClassOfRootAt(c.Name)} s (hide {Obj}) #{Perm} #{Model};\n" +
            $"  {Names.ClassForgetImpl(c.Name)} s (hide {Obj}) #{Perm} #{Model};\n" +
            "}");
        // R9.27. An object of a class known only by its `up`, as a knot slot's body builds
        // one of its own class: the same `pack` and `elim_at` a vtable's own conversion
        // uses, with the object record `up` makes in place of the vtable's.
        var upBinders = $" (#i: Type0) (#iv: i -> perm -> {model} -> slprop) ({Names.Up}: {UpType(c, null, "i", "iv")}) ";
        parts.Code(
            $"fn {Names.ClassPackUp(c.Name)}{tb.Implicit}{upBinders}(x: i){binders}\n" +
            $"  requires iv x {Perm} {Model}\n" +
            $"  returns  s: {self}\n" +
            $"  ensures  {invAt} s (hide ({Names.Up} x)) {Perm} {Model}",
            "{\n" +
            $"  rewrite (iv x {Perm} {Model}) as (({Names.Up} x).pkg.inv ({Names.Up} x).rep {Perm} {Model});\n" +
            $"  {Names.ClassPack(c.Name)} ({Names.Up} x) #{Perm} #{Model}\n" +
            "}");
        parts.Code(
            $"ghost fn {Names.ClassUnpackUp(c.Name)}{tb.Implicit}{upBinders}(s: {self}) (x: i){binders}\n" +
            $"  requires {invAt} s (hide ({Names.Up} x)) {Perm} {Model}\n" +
            $"  ensures  iv x {Perm} {Model}",
            "{\n" +
            $"  {Names.ClassElimAt(c.Name)} s (hide ({Names.Up} x)) #{Perm} #{Model};\n" +
            $"  rewrite (({Names.Up} x).pkg.inv ({Names.Up} x).rep {Perm} {Model}) as (iv x {Perm} {Model});\n" +
            "}");
    }

    /// <summary>R9.12. The dispatching wrapper, at the index and then plain (R9.10).</summary>
    private void EmitDispatch(Parts parts, IrClass c, IrMethod v)
    {
        var tb = TypeBinders.Of(c);
        var model = tb.App(Names.ClassModel(c.Name));
        var self = tb.App(Names.ClassType(c.Name));
        var obj = tb.App(Names.ClassObj(c.Name));
        var at = Names.ClassAt(c.Name);
        var invAt = Names.ClassInvAt(c.Name);
        var inv = Names.ClassInv(c.Name);
        var moves = !v.IsReadOnly;
        // R9.25. A lent receiver is lent whole.
        var perm = moves || v.LendsThis ? Full : Perm;
        var args = string.Concat(Value(v).Select(p => " " + Names.Local(p.Name)));
        var knot = c.BaseType is null && IsKnot(v);
        var indexed = SlotPlan(c, v, "s", self, (p, m) => $"{invAt} s {Obj} {p} {m}");
        var plain = SlotPlan(c, v, "s", self, (p, m) => $"{inv} s #{p} {m}");
        var ghosts = GhostArguments(indexed);
        var returns = v.ReturnType is IrPrim { Kind: PrimKind.Void }
            ? "" : $"  returns {Ret}: {Types.Render(v.ReturnType)}\n";

        // The indexed form is the one that dispatches (R9.10).
        var sb = new StringBuilder();
        sb.AppendLine($"{Fn(v)} {Names.DispatchAt(c.Name, Member(v))}{tb.Explicit} " +
                      $"{string.Join(" ", indexed.Binders.Where(b => !b.StartsWith("(#", StringComparison.Ordinal)))}" +
                      $" (#{Obj}: erased {obj}) " +
                      string.Join(" ", indexed.Binders.Where(b => b.StartsWith("(#", StringComparison.Ordinal))));
        sb.AppendLine($"  requires {indexed.Requires}");
        sb.Append(returns);
        sb.Append($"  ensures  {indexed.Ensures}");
        if (indexed.Raises is not null) sb.Append($"\n  raises {indexed.Raises}");

        var body = new StringBuilder();
        body.AppendLine("{");
        body.AppendLine($"  unfold ({invAt} s {Obj} {perm} {Model});");
        // R9.18. The record the reference denotes. At the root R9.13's recovery is the one
        // assumption behind it; at an intermediate class it is one `sub` field further in.
        // Dispatch does not know which, and that is why depth costs it nothing.
        body.AppendLine($"  let ob = {Names.ClassObjAt(c.Name)} s {Obj};");
        body.AppendLine($"  rewrite ({at} {Obj} {perm} {Model}) as ({at} ob {perm} {Model});");
        body.AppendLine($"  unfold ({at} ob {perm} {Model});");
        // F31: a stored Pulse computation must be let-bound before it is applied.
        body.AppendLine($"  let f = ob.pkg.tbl.{Names.VtblSlot(Member(v))};");
        if (indexed.Raises is not null && !knot) body.AppendLine($"  let invoke = {InvokeName(c, v)}{tb.Arguments};");
        // R9.12b. The slot's result is bound exactly when the slot has one, and returned
        // after the invariant is folded back, in both branches. It used to be bound only in
        // the read-only branch, so a virtual method that *both* mutated and returned a
        // value emitted a wrapper declaring `returns ret: I32.t` whose body ended in the
        // unit from a `fold` -- ill-typed F* with `0 error(s)`, and reachable from the
        // subset §9 already shipped.
        var returnsValue = v.ReturnType is not IrPrim { Kind: PrimKind.Void };
        var call = knot ? $"{KnotCallName(c, v)}{tb.Arguments} ob.pkg ({Dispatch}.sibling ob) ob.rep{args}{ghosts}"
            : indexed.Raises is null ? $"f ob.rep{args}{ghosts}"
            : $"invoke ob.pkg ob.rep{args}{ghosts}";
        if (knot) body.Replace($"  let f = ob.pkg.tbl.{Names.VtblSlot(Member(v))};\n", "");
        var cleanup = new StringBuilder();
        if (knot && v.LendsThis)
        {
            // D4. The slot's window is the root's invariant read through the `dyn`, and its
            // trade gives back the record's own invariant; dispatch states both at the
            // reference, so each is converted, the trade under its quantifier.
            var raw = SlotPlan(c, v, "x", "qp.impl", (p, m) => $"ob.pkg.inv ob.rep {p} {m}", knot: KnotOf(c, null));
            var index = $"(hide {Names.Alt(Obj)})";
            cleanup.AppendLine($"  with {Names.Alt(Obj)} w. assert ({raw.LentWindowAt!("v", index).Replace(MethodPlan.LentWindow, "w")});");
            cleanup.AppendLine($"  {Names.ClassOfRootAt(c.Name)} v {index};");
            cleanup.AppendLine($"  intro {indexed.LentTrade!("v", index)}");
            cleanup.AppendLine($"    #({raw.LentTrade!("v", index)} ** pure ({Names.ClassIs(c.Name)} s ob /\\ ob == reveal {Obj}))");
            cleanup.AppendLine($"    fn _ {MethodPlan.LentWindow} {{");
            cleanup.AppendLine($"      Pulse.Lib.Forall.elim_forall #_ #(fun ({MethodPlan.LentWindow}: {raw.LentWindowModel}) ->" +
                               $" Pulse.Lib.Trade.trade ({raw.LentWindowAt("v", index)}) {raw.LentBack}) {MethodPlan.LentWindow};");
            cleanup.AppendLine($"      {Names.ClassToRootAt(c.Name)} v {index};");
            cleanup.AppendLine($"      Pulse.Lib.Trade.elim_trade ({raw.LentWindowAt("v", index)}) {raw.LentBack};");
            cleanup.AppendLine($"      with lo. assert (ob.pkg.inv ob.rep 1.0R lo);");
            cleanup.AppendLine($"      fold ({at} ob 1.0R lo);");
            cleanup.AppendLine($"      rewrite ({at} ob 1.0R lo) as ({at} {Obj} 1.0R lo);");
            cleanup.AppendLine($"      fold ({invAt} s {Obj} 1.0R lo);");
            cleanup.AppendLine("    };");
        }
        else if (moves)
        {
            cleanup.AppendLine($"  with {PostModel}. assert (ob.pkg.inv ob.rep {perm} {PostModel});");
            cleanup.AppendLine($"  fold ({at} ob {perm} {PostModel});");
            cleanup.AppendLine($"  rewrite ({at} ob {perm} {PostModel}) as ({at} {Obj} {perm} {PostModel});");
            cleanup.AppendLine($"  fold ({invAt} s {Obj} {perm} {PostModel});");
        }
        else
        {
            cleanup.AppendLine($"  fold ({at} ob {perm} {Model});");
            cleanup.AppendLine($"  rewrite ({at} ob {perm} {Model}) as ({at} {Obj} {perm} {Model});");
            cleanup.AppendLine($"  fold ({invAt} s {Obj} {perm} {Model});");
        }
        // D4. An owned result of the root's type comes back through its `dyn`.
        if (knot && !v.LendsThis) cleanup.AppendLine($"  {Names.ClassOfRoot(c.Name)} v;");
        // S1. A lending knot that raised lent nothing: its receiver comes back as a mutating
        // call's does.
        string? raised = knot && v.LendsThis && indexed.Raises is not null
            ? $"  with {MethodPlan.RaisedOwner}. assert (ob.pkg.inv ob.rep {perm} {MethodPlan.RaisedOwner});\n" +
              $"  fold ({at} ob {perm} {MethodPlan.RaisedOwner});\n" +
              $"  rewrite ({at} ob {perm} {MethodPlan.RaisedOwner}) as ({at} {Obj} {perm} {MethodPlan.RaisedOwner});\n" +
              $"  fold ({invAt} s {Obj} {perm} {MethodPlan.RaisedOwner});\n"
            : null;
        body.Append(CallAndRestore(call, cleanup.ToString(), returnsValue, indexed.Raises is not null, raised));
        body.Append("}");
        parts.Code(sb.ToString(), "\n" + body);

        var rawIndexed = Names.DispatchAt(c.Name, Member(v)) + "_outcome";
        if (indexed.Raises is not null)
        {
            parts.Private($"let {rawIndexed}{tb.Explicit} " +
                $"{string.Join(" ", indexed.Binders.Where(b => !b.StartsWith("(#", StringComparison.Ordinal)))}" +
                $" (#{Obj}: erased {obj}) " +
                string.Join(" ", indexed.Binders.Where(b => b.StartsWith("(#", StringComparison.Ordinal))) +
                $"\n  : {Stt(v)} ({Effects}.outcome exn ({Types.Render(v.ReturnType)}))" +
                $" ({indexed.Requires}) ({OutcomePost(indexed)}) =\n" +
                $"  {Names.DispatchAt(c.Name, Member(v))}{tb.Arguments} s{args} #{Obj}{ghosts}");
        }

        // R9.10. The plain form is the indexed one composed with forgetting, so there is
        // one dispatching body per method and not two.
        var sb2 = new StringBuilder();
        sb2.AppendLine($"{Fn(v)} {Names.Dispatch(c.Name, Member(v))}{tb.Explicit} {string.Join(" ", plain.Binders)}");
        sb2.AppendLine($"  requires {plain.Requires}");
        sb2.Append(returns);
        sb2.Append($"  ensures  {plain.Ensures}");
        if (plain.Raises is not null) sb2.Append($"\n  raises {plain.Raises}");

        var body2 = new StringBuilder();
        body2.AppendLine("{");
        body2.AppendLine($"  unfold ({inv} s #{perm} {Model});");
        body2.AppendLine($"  with {Obj}. assert ({at}{tb.ImplicitArguments} {Obj} {perm} {Model});");
        body2.AppendLine($"  fold ({invAt} s (hide {Obj}) {perm} {Model});");
        var innerName = plain.Raises is null ? Names.DispatchAt(c.Name, Member(v)) : rawIndexed;
        if (plain.Raises is not null) body2.AppendLine($"  let invoke = {innerName}{tb.Arguments};");
        var inner = $"{(plain.Raises is null ? innerName + tb.Arguments : "invoke")} s{args} #(hide {Obj}){ghosts}";
        // R9.12b once more: forgetting is ghost and returns unit, so a value the indexed
        // form produced has to be carried across it in both branches.
        var cleanup2 = new StringBuilder();
        if (knot && v.LendsThis)
        {
            // D4. The indexed form gives the receiver back at its record; this one forgets
            // the record, under the trade's quantifier.
            var index = $"(hide {Names.Alt(Obj)})";
            cleanup2.AppendLine($"  with {Names.Alt(Obj)} w. assert ({indexed.LentWindowAt!("v", index).Replace(MethodPlan.LentWindow, "w")});");
            cleanup2.AppendLine($"  intro {plain.LentTrade!("v", index)}");
            cleanup2.AppendLine($"    #({indexed.LentTrade!("v", index)})");
            cleanup2.AppendLine($"    fn _ {MethodPlan.LentWindow} {{");
            cleanup2.AppendLine($"      Pulse.Lib.Forall.elim_forall #_ #(fun ({MethodPlan.LentWindow}: {indexed.LentWindowModel}) ->" +
                                $" Pulse.Lib.Trade.trade ({indexed.LentWindowAt("v", index)}) {indexed.LentBack}) {MethodPlan.LentWindow};");
            cleanup2.AppendLine($"      Pulse.Lib.Trade.elim_trade ({indexed.LentWindowAt("v", index)}) {indexed.LentBack};");
            cleanup2.AppendLine($"      with lo. assert ({invAt} s (hide {Obj}) 1.0R lo);");
            cleanup2.AppendLine($"      {Names.ClassForgetImpl(c.Name)} s (hide {Obj}) #1.0R #lo;");
            cleanup2.AppendLine("    };");
        }
        else if (moves)
        {
            cleanup2.AppendLine($"  with {PostModel}. assert ({invAt} s (hide {Obj}) {perm} {PostModel});");
            cleanup2.AppendLine($"  {Names.ClassForgetImpl(c.Name)} s (hide {Obj}) #{perm} #{PostModel};");
        }
        else
        {
            cleanup2.AppendLine($"  {Names.ClassForgetImpl(c.Name)} s (hide {Obj}) #{perm} #{Model};");
        }
        string? raised2 = knot && v.LendsThis && plain.Raises is not null
            ? $"  with {MethodPlan.RaisedOwner}. assert ({invAt} s (hide {Obj}) {perm} {MethodPlan.RaisedOwner});\n" +
              $"  {Names.ClassForgetImpl(c.Name)} s (hide {Obj}) #{perm} #{MethodPlan.RaisedOwner};\n"
            : null;
        body2.Append(CallAndRestore(inner, cleanup2.ToString(), returnsValue, plain.Raises is not null, raised2));
        body2.Append("}");
        parts.Code(sb2.ToString(), "\n" + body2);

        // R19.2a. A caller unwinding its own ownership on the exceptional path takes the
        // exception as data, as from a function's `__outcome` adapter (R19.2).
        if (plain.Raises is { } outcomeRaises)
        {
            var outcome = "call_outcome";
            var resultType = $"FStar.Pervasives.either ({Types.Render(v.ReturnType)}) exn";
            var settled = $"(match {outcome} with\n" +
                $"    | Inl {Names.Result} -> ({plain.Ensures})\n" +
                $"    | Inr {MethodPlan.Thrown} -> ({outcomeRaises} {MethodPlan.Thrown}))";
            var head = new StringBuilder();
            head.AppendLine($"{Fn(v)} {Names.DispatchOutcome(c.Name, Member(v))}{tb.Explicit} {string.Join(" ", plain.Binders)}");
            head.AppendLine($"  requires {plain.Requires}");
            head.AppendLine($"  returns {outcome}: {resultType}");
            head.Append($"  ensures {settled}");
            var arguments = plain.Binders.Select(b => b.StartsWith("{|", StringComparison.Ordinal)
                ? "#" + CodeEmitter.BinderName(b) : CodeEmitter.CallArgument(b));
            var adapter = new StringBuilder();
            adapter.AppendLine("{");
            adapter.AppendLine("  try");
            adapter.AppendLine($"    returns {outcome}: {resultType}");
            adapter.AppendLine($"    ensures {settled}");
            adapter.AppendLine($"    raises {outcomeRaises}");
            adapter.AppendLine("  {");
            adapter.AppendLine($"    let {Names.Result} = {Names.Dispatch(c.Name, Member(v))}{tb.Arguments} {string.Join(" ", arguments)};");
            adapter.AppendLine($"    Inl {Names.Result}");
            adapter.AppendLine("  } catch {");
            adapter.AppendLine($"    {MethodPlan.Thrown} -> {{ Inr {MethodPlan.Thrown} }}");
            adapter.AppendLine("  }");
            adapter.Append('}');
            parts.Code(head.ToString(), "\n" + adapter);
        }
    }

    /// <summary>R9.11. Dispatched sharing and gathering, both ghost.</summary>
    private static void EmitShareGather(Parts parts, IrClass c)
    {
        var tb = TypeBinders.Of(c);
        var model = tb.App(Names.ClassModel(c.Name));
        var self = tb.App(Names.ClassType(c.Name));
        var obj = tb.App(Names.ClassObj(c.Name));
        var at = Names.ClassAt(c.Name);
        var inv = Names.ClassInv(c.Name);
        var invAt = Names.ClassInvAt(c.Name);
        var alt = Names.Alt(Model);
        var half = $"({Perm} /. 2.0R)";

        parts.Code(
            $"ghost fn {Names.ClassInvShare(c.Name)}_at{tb.Implicit} (s: {self}) ({Obj}: erased {obj})" +
            $" (#{Perm}: perm) (#{Model}: erased {model})\n" +
            $"  requires {invAt} s {Obj} {Perm} {Model}\n" +
            $"  ensures  {invAt} s {Obj} {half} {Model} ** {invAt} s {Obj} {half} {Model}",
            "\n{\n" +
            $"  unfold ({invAt} s {Obj} {Perm} {Model});\n" +
            $"  unfold ({at} {Obj} {Perm} {Model});\n" +
            $"  let f = {Obj}.pkg.tbl.vshare;\n" +
            $"  f {Obj}.rep #{Perm} #{Model};\n" +
            $"  fold ({at} {Obj} {half} {Model});\n" +
            $"  fold ({at} {Obj} {half} {Model});\n" +
            $"  fold ({invAt} s {Obj} {half} {Model});\n" +
            $"  fold ({invAt} s {Obj} {half} {Model});\n" +
            "}");

        parts.Code(
            $"ghost fn {Names.ClassInvShare(c.Name)}{tb.Implicit} (s: {self})" +
            $" (#{Perm}: perm) (#{Model}: erased {model})\n" +
            $"  requires {inv} s #{Perm} {Model}\n" +
            $"  ensures  {inv} s #{half} {Model} ** {inv} s #{half} {Model}",
            "\n{\n" +
            $"  unfold ({inv} s #{Perm} {Model});\n" +
            $"  with {Obj}. assert ({at}{tb.ImplicitArguments} {Obj} {Perm} {Model});\n" +
            $"  fold ({invAt} s (hide {Obj}) {Perm} {Model});\n" +
            $"  {Names.ClassInvShare(c.Name)}_at s (hide {Obj}) #{Perm} #{Model};\n" +
            $"  {Names.ClassForgetImpl(c.Name)} s (hide {Obj}) #{half} #{Model};\n" +
            $"  {Names.ClassForgetImpl(c.Name)} s (hide {Obj}) #{half} #{Model};\n" +
            "}");

        // Only the *indexed* gather exists. The unindexed one is unprovable: two views of
        // one object unfold to separate witnesses related only through `mkdyn`, and
        // equating them is the injectivity `ShapeHierarchy.fst` §3 pins as unavailable.
        parts.Code(
            "[@@allow_ambiguous]\n" +
            $"ghost fn {Names.ClassInvGather(c.Name)}_at{tb.Implicit} (s: {self}) ({Obj}: erased {obj})" +
            $" ({Perm}: perm) (q: perm) (#{Model}: erased {model}) (#{alt}: erased {model})\n" +
            $"  requires {invAt} s {Obj} {Perm} {Model} ** {invAt} s {Obj} q {alt}\n" +
            $"  ensures  {invAt} s {Obj} ({Perm} +. q) {Model} **" +
            $" pure (reveal {Model} == reveal {alt})",
            "\n{\n" +
            $"  unfold ({invAt} s {Obj} {Perm} {Model});\n" +
            $"  unfold ({invAt} s {Obj} q {alt});\n" +
            $"  unfold ({at} {Obj} {Perm} {Model});\n" +
            $"  unfold ({at} {Obj} q {alt});\n" +
            $"  let g = {Obj}.pkg.tbl.vgather;\n" +
            $"  g {Obj}.rep {Perm} q #{Model} #{alt};\n" +
            $"  fold ({at} {Obj} ({Perm} +. q) {Model});\n" +
            $"  fold ({invAt} s {Obj} ({Perm} +. q) {Model});\n" +
            "}");
    }

    // =======================================================================
    // The leaf
    // =======================================================================

    /// <summary>
    /// R9.14. What a leaf adds to its M2 module: the forgetting function and its own
    /// invariant seen at the base's model. The vtable value comes later, in
    /// <see cref="EmitVtbl"/>, because it mentions the method modules.
    /// </summary>
    public string EmitLeafView(IrClass c, IrClass parent)
    {
        var tb = TypeBinders.Of(c);
        var sb = new StringBuilder();
        var pModule = Names.ClassModule(parent.Name);
        var pModel = ParentType(c, Names.ClassModel(parent.Name));
        var own = tb.App(Names.ClassModel(c.Name));

        // R9.6, shared verbatim with an intermediate class: a leaf is a refinement of its
        // parent for exactly the same reason, and by exactly the same declaration.
        sb.AppendLine();
        sb.AppendLine(Forget(c, parent));
        sb.AppendLine();

        // R9.14. The leaf's own invariant read at the base's model: this is what a vtable
        // slot's `inv` is instantiated to, and it is why an `override`'s body is checked
        // against the base's contract while still seeing its own fields.
        sb.AppendLine($"let {Names.ClassAsBase(c.Name, parent.Name)}{tb.Implicit} (this: {tb.App(Names.ClassType(c.Name))})" +
                      $" (#[T.exact (`{Full})] {Perm}: perm) ({Model}: {pModel}) : slprop =");
        sb.AppendLine($"  exists* (own: {own}). {Names.ClassInv(c.Name)} this #{Perm} own **" +
                      $" pure ({Model} == {Names.ClassForget(c.Name)} own)");
        return sb.ToString();
    }

    /// <summary>
    /// R9.14. The vtable <em>value</em>, the object record, and the two casts. It is a
    /// module of its own because it mentions every method module, and the constructor's
    /// module mentions it.
    ///
    /// <para>R9.17: what a client of the cast needs is the two casts and the index they
    /// are stated at; the vtable value that makes them work is this module's own business,
    /// and neither <c>FStar.Dyn</c> nor the recovery assumption appears here at all —
    /// <c>pack</c> and <c>unpack</c> are the base class's interface to its own encoding.
    /// </para>
    /// </summary>
    public (string Iface, string Impl) EmitVtbl(
        IrClass c, IrClass parent,
        ImmutableArray<IrMethod> virtuals, ImmutableArray<IrMethod> overrides)
    {
        var parts = new Parts();
        Header(parts.Iface, Names.VtblModule(c.Name));
        Header(parts.Impl, Names.VtblModule(c.Name));

        var tb = TypeBinders.Of(c);
        var mod = Names.ClassModule(c.Name);
        var self = tb.App($"{mod}.{Names.ClassType(c.Name)}");
        var pMod = Names.ClassModule(parent.Name);
        var asBase = $"{mod}.{Names.ClassAsBase(c.Name, parent.Name)}";
        var pModel = ParentType(c, Names.ClassModel(parent.Name));
        var pObj = ParentType(c, Names.ClassObj(parent.Name));
        var pSelf = ParentType(c, Names.ClassType(parent.Name));
        var defaults = IrHierarchy.VtableDefaults(c, overrides);
        var defaultBinders = string.Concat(defaults.Select(p =>
            $" {{| default_{Names.TypeParam(p)}: Pulse.Lib.CSharp.Inhabited.has_default {Names.TypeParam(p)} |}}"));
        var table = defaults.IsEmpty ? tb.App(Names.ClassVtblValue(c.Name)) :
            $"({Names.ClassVtblValue(c.Name)}{tb.Arguments}" +
            string.Concat(c.TypeParameters.Select(p => $" #equality_{Names.TypeParam(p)}")) +
            string.Concat(defaults.Select(p => $" #default_{Names.TypeParam(p)}")) + ")";

        // F33: F21's meta-argument-defaulted permission binder does not match a vtable
        // field type, so every slot is eta-expanded at the pack site.
        // R9.26. As at a derived package: the table is its own definition, at its own type.
        string Ref(string name) => defaults.IsEmpty ? tb.App(name) :
            $"({name}{tb.Arguments}" +
            string.Concat(c.TypeParameters.Select(p => $" #equality_{Names.TypeParam(p)}")) +
            string.Concat(defaults.Select(p => $" #default_{Names.TypeParam(p)}")) + ")";
        var vName = Names.ClassVtblValue(c.Name);
        var vtbl = new StringBuilder();
        vtbl.AppendLine($"unfold let {vName}_inv{tb.Explicit}{defaultBinders} : {self} -> perm -> {pModel} -> slprop =");
        vtbl.AppendLine($"  fun (x: {self}) ({Perm}: perm) ({Model}: {pModel}) -> {asBase} x #{Perm} {Model}");
        // R9.27. A knot slot's `up` makes objects of this class.
        var upBinder = $"({Names.Up}: {UpType(parent, c, self, Ref(vName + "_inv"))})";
        // D4. A knot slot owns its result through the root's record; the override owns it
        // at the root's invariant, so a wrapper converts, the restore trade under its
        // quantifier.
        foreach (var v in virtuals.Where(v => IsKnot(v) && v.DeclaringClass == parent.Name))
        {
            var o = overrides.FirstOrDefault(m => Member(m) == Member(v));
            if (o is null) continue;
            var own = SlotPlan(parent, v, "x", self, (p, m) => $"{asBase} x #{p} {m}", c);
            var knot = SlotPlan(parent, v, "x", self, (p, m) => $"{asBase} x #{p} {m}", c, KnotOf(parent, c));
            var pass = string.Concat(Value(v).Select(p => " " + Names.Local(p.Name)));
            var index = $"(hide {Names.Alt(Obj)})";
            vtbl.AppendLine($"divergent fn {KnotWrapperName(c, v)}{tb.Explicit}{defaultBinders} {upBinder} {string.Join(" ", knot.Binders)}");
            vtbl.AppendLine($"  requires {knot.Requires}");
            vtbl.AppendLine($"  returns {Ret}: {Types.Render(v.ReturnType)}");
            vtbl.AppendLine($"  ensures  {knot.Ensures}");
            if (knot.Raises is not null) vtbl.AppendLine($"  raises {knot.Raises}");
            vtbl.AppendLine("{");
            vtbl.AppendLine($"  let r = {Names.FunctionModule(o.Name)}.{Names.Function(o.Name)}{tb.Arguments} {Names.Up} x{pass}{GhostArguments(own)};");
            if (v.LendsThis)
            {
                var invAtR = $"{pMod}.{Names.ClassInvAt(parent.Name)} r {index} 1.0R w";
                vtbl.AppendLine($"  with {Names.Alt(Obj)} w. assert ({invAtR});");
                vtbl.AppendLine($"  {pMod}.{Names.ClassToRootAt(parent.Name)} r {index};");
                vtbl.AppendLine($"  intro {knot.LentTrade!("r", index)}");
                vtbl.AppendLine($"    #({own.LentTrade!("r", index)})");
                vtbl.AppendLine($"    fn _ {MethodPlan.LentWindow} {{");
                vtbl.AppendLine($"      Pulse.Lib.Forall.elim_forall #_ #(fun ({MethodPlan.LentWindow}: {own.LentWindowModel}) ->" +
                                $" Pulse.Lib.Trade.trade ({own.LentWindowAt!("r", index)}) {own.LentBack}) {MethodPlan.LentWindow};");
                vtbl.AppendLine($"      {pMod}.{Names.ClassOfRootAt(parent.Name)} r {index};");
                vtbl.AppendLine($"      Pulse.Lib.Trade.elim_trade ({own.LentWindowAt("r", index)}) {own.LentBack};");
                vtbl.AppendLine("    };");
            }
            else vtbl.AppendLine($"  {pMod}.{Names.ClassToRoot(parent.Name)} r;");
            vtbl.AppendLine("  r");
            vtbl.AppendLine("}");
            vtbl.AppendLine();
        }
        vtbl.AppendLine($"let {vName}_slots{tb.Explicit}{defaultBinders} :" +
                        $" {ParentType(c, Names.ClassSlots(parent.Name))} {self} {Ref(vName + "_inv")} =");
        vtbl.AppendLine($"  {ParentType(c, Names.ClassMkSlots(parent.Name))} {self} {Ref(vName + "_inv")}");
        foreach (var v in virtuals)
        {
            var o = overrides.FirstOrDefault(m => Member(m) == Member(v));
            if (o is null) continue;
            var plan = SlotPlan(parent, v, "x", self,
                (p, m) => $"{asBase} x #{p} {m}", c);
            var pass = string.Concat(Value(v).Select(p => " " + Names.Local(p.Name)));
            var isKnot = IsKnot(v) && v.DeclaringClass == parent.Name;
            vtbl.AppendLine($"  (fun {(isKnot ? upBinder + " " : "")}{string.Join(" ", plan.Binders)} ->");
            if (isKnot)
            {
                vtbl.AppendLine($"    {Ref(KnotWrapperName(c, v))} {Names.Up} x{pass}{GhostArguments(plan)})");
                continue;
            }
            // D2. A total override fills a divergent slot through `lift_stt_div`.
            var lift = v.Divergent && !o.Divergent;
            vtbl.AppendLine($"    {(lift ? "lift_stt_div (" : "")}{Names.FunctionModule(o.Name)}.{Names.Function(o.Name)}" +
                            $"{tb.Arguments} x{pass}{GhostArguments(plan)}{(lift ? ")" : "")})");
        }
        // R9.11. The leaf already has R3.10d's bodies; they are lifted to the base model by
        // the same `as_B` view every method goes through.
        if (HierarchyShares(parent))
        {
            vtbl.AppendLine($"  (fun (x: {self}) (#{Perm}: perm) (#{Model}: erased {pModel}) ->");
            vtbl.AppendLine($"    {mod}.{Names.ClassAsBase(c.Name, parent.Name)}_share x #{Perm} #{Model})");
            vtbl.AppendLine($"  (fun (x: {self}) ({Perm}: perm) (q: perm)" +
                            $" (#{Model}: erased {pModel}) (#{Names.Alt(Model)}: erased {pModel}) ->");
            vtbl.AppendLine($"    {mod}.{Names.ClassAsBase(c.Name, parent.Name)}_gather x {Perm} q" +
                            $" #{Model} #{Names.Alt(Model)})");
        }
        vtbl.AppendLine($"let {vName}{tb.Explicit}{defaultBinders} : {ParentType(c, Names.ClassVtbl(parent.Name))} =");
        vtbl.Append($"  {{ impl = {self}; inv = {Ref(vName + "_inv")}; tbl = {Ref(vName + "_slots")} }}");
        parts.Private(vtbl.ToString());

        // R9.8. The object record is built at the *base's* type: the reference is made once,
        // at the root, and an upcast is a change of invariant and not of value. A client
        // names this to say *which* object it is holding, and needs nothing of what is in it.
        var objOf = $"({Names.ClassObjOf(c.Name)} x)";
        parts.Public($"{Names.ClassObjOf(c.Name)}{tb.Implicit}{defaultBinders} (x: {self}) : {pObj}",
            $"let {Names.ClassObjOf(c.Name)}{tb.Implicit}{defaultBinders} (x: {self}) : {pObj} =\n" +
            $"  {{ pkg = {table}; rep = x; sub = Dn.mkdyn () }}");
        // R9.27. What a caller naming a knot override directly hands it as `up`.
        if (virtuals.Any(v => IsKnot(v) && v.DeclaringClass == parent.Name))
        {
            var upT = UpType(parent, c, self, $"(fun x p m -> {asBase} x #p m)");
            parts.Public($"{Names.ClassUpOf(c.Name)}{tb.Implicit}{defaultBinders} : {upT}",
                $"let {Names.ClassUpOf(c.Name)}{tb.Implicit}{defaultBinders} : {upT} =\n" +
                $"  fun y -> assert (({Names.ClassObjOf(c.Name)} y).pkg.inv ({Names.ClassObjOf(c.Name)} y).rep ==\n" +
                $"    (fun x p m -> {asBase} x #p m) y)\n" +
                // Only the record is unfolded: full normalization would also unfold the
                // invariant, whose recursive spec functions (a region's tree) need not stop.
                $"    by (T.norm [delta_only [`%{Names.ClassObjOf(c.Name)}; `%{Names.ClassVtblValue(c.Name)}; " +
                $"`%{Names.ClassVtblValue(c.Name)}_inv]; iota; zeta; primops]; T.trefl ()); {Names.ClassObjOf(c.Name)} y");
        }

        var pInvAt = $"{pMod}.{Names.ClassInvAt(parent.Name)}";

        // R9.15a. The upcast, as a value. A C# reference conversion produces a reference,
        // and the name it is bound to is the one every later resource must be attached to,
        // so the ghost step and the rebinding are one operation and not two. It keeps the
        // index: dropping it is one `forget_impl` wherever the plain form is wanted, and
        // nothing recovers it once dropped, so the informative resource is what to hand back.
        parts.Code(
            $"fn {Names.UpcastToAt(c.Name, parent.Name)}{tb.Implicit}{defaultBinders} (x: {self})" +
            $" (#{Perm}: perm) (#{Model}: erased {pModel})\n" +
            $"  requires {asBase} x #{Perm} {Model}\n" +
            $"  returns  s: {pSelf}\n" +
            $"  ensures  {pInvAt} s (hide {objOf}) {Perm} {Model}",
            "\n{\n" +
            $"  rewrite ({asBase} x #{Perm} {Model})" +
            $" as ({objOf}.pkg.inv {objOf}.rep {Perm} {Model});\n" +
            $"  {pMod}.{Names.ClassPack(parent.Name)} {objOf} #{Perm} #{Model}\n" +
            "}");

        // R9.16. The checked downcast. Its precondition *is* the knowledge C# would test
        // for at runtime: the index names the object record, so the recovery `unpack`
        // performs is given the equation it asks for. The cast therefore cannot fail, not
        // because a runtime test is proved to succeed, but because only the casts whose
        // test is redundant can be written at all.
        var cRep = $"({Names.ClassObjOf(c.Name)} (reveal {Witness}))";
        parts.Code(
            $"fn {Names.DowncastFrom(c.Name, parent.Name)}{tb.Implicit}{defaultBinders}" +
            $" (s: {pSelf}) (#{Witness}: erased {self})" +
            $" (#{Perm}: perm) (#{Model}: erased {pModel})\n" +
            $"  requires {pInvAt} s (hide {cRep}) {Perm} {Model}\n" +
            $"  returns  r: {self}\n" +
            $"  ensures  {asBase} r #{Perm} {Model} ** pure (r == reveal {Witness})",
            "\n{\n" +
            $"  let r = {pMod}.{Names.ClassUnpack(parent.Name)} {table}" +
            $" {Witness} (hide (Dn.mkdyn ())) s #{Perm} #{Model};\n" +
            $"  rewrite ({table}.inv r {Perm} {Model})" +
            $" as ({asBase} r #{Perm} {Model});\n" +
            "  r\n" +
            "}");

        // R9.25. The same recovery as a ghost step, for a reference already in hand: a
        // window's restore trade knows the record its reference denotes, and recovering
        // the leaf's invariant from it makes no new reference.
        var gRep = $"({Names.ClassObjOf(c.Name)} c)";
        parts.Code(
            $"ghost fn {Names.DowncastFromGhost(c.Name, parent.Name)}{tb.Implicit}{defaultBinders}" +
            $" (s: {pSelf}) (c: {self}) (#{Perm}: perm) (#{Model}: erased {pModel})\n" +
            $"  requires {pInvAt} s (hide {gRep}) {Perm} {Model}\n" +
            $"  ensures  {asBase} c #{Perm} {Model}",
            "\n{\n" +
            $"  {pMod}.{Names.ClassElimAt(parent.Name)} s (hide {gRep}) #{Perm} #{Model};\n" +
            $"  rewrite ({gRep}.pkg.inv {gRep}.rep {Perm} {Model}) as ({asBase} c #{Perm} {Model});\n" +
            "}");

        if (defaults.IsEmpty) EmitLeafTryCast(parts, c, parent);

        return (parts.Iface.ToString(), parts.Impl.ToString());
    }

    /// <summary>
    /// R9.22. The downcast that a runtime type test guards, for a leaf. Unlike R9.16 it
    /// takes the plain invariant: the object record is whatever the reference denotes, and
    /// <c>try_recover</c> is asked whether that record is one this leaf built. The question
    /// is posed at a refinement of <c>unit</c>, so the only thing a "yes" can carry is the
    /// refinement — and it is true exactly when the CLR says yes, because every record of
    /// this class seen at the parent is <c>obj_of x</c> (R9.14). A table with
    /// <c>has_default</c> binders is not fixed by the parent resource's type, so for it
    /// the refinement would name one instance among several and the test is not emitted.
    /// </summary>
    private static void EmitLeafTryCast(Parts parts, IrClass c, IrClass parent)
    {
        var tb = TypeBinders.Of(c);
        var mod = Names.ClassModule(c.Name);
        var self = tb.App($"{mod}.{Names.ClassType(c.Name)}");
        var model = tb.App($"{mod}.{Names.ClassModel(c.Name)}");
        var inv = $"{mod}.{Names.ClassInv(c.Name)}";
        var forget = $"{mod}.{Names.ClassForget(c.Name)}";
        var pMod = Names.ClassModule(parent.Name);
        var asBase = $"{mod}.{Names.ClassAsBase(c.Name, parent.Name)}";
        var pModel = ParentType(c, Names.ClassModel(parent.Name));
        var pObj = ParentType(c, Names.ClassObj(parent.Name));
        var pSelf = ParentType(c, Names.ClassType(parent.Name));
        var pInv = $"{pMod}.{Names.ClassInv(parent.Name)}";
        var pInvAt = $"{pMod}.{Names.ClassInvAt(parent.Name)}";
        var pIs = $"{pMod}.{Names.ClassIs(parent.Name)}";
        var objOf = Names.ClassObjOf(c.Name);
        var built = Names.TryDowncastFrom(c.Name, parent.Name) + "_is";
        var post = Names.TryDowncastPost(c.Name, parent.Name);
        var pa = $"{tb.ImplicitArguments}";

        parts.Shared(
            $"let {built}{tb.Implicit} (ob: {pObj}) : prop =\n" +
            $"  exists (x: {self}). ob == {objOf} x");

        var postSig = $"{post}{tb.Implicit} (s: {pSelf}) ({Perm}: perm) ({Model}: {pModel})" +
                      $" (r: option {self}) : slprop";
        parts.Shared(
            $"let {postSig} =\n" +
            "  match r with\n" +
            $"  | Some x -> exists* (own: {model}). {inv} x #{Perm} own **\n" +
            $"      pure ({Model} == {forget} own /\\ {pIs} s ({objOf} x))\n" +
            $"  | None -> {pInv} s #{Perm} {Model}");

        parts.Code(
            $"divergent fn {Names.TryDowncastFrom(c.Name, parent.Name)}{tb.Implicit} (s: {pSelf})" +
            $" (#{Perm}: perm) (#{Model}: erased {pModel})\n" +
            $"  requires {pInv} s #{Perm} {Model}\n" +
            $"  returns  r: option {self}\n" +
            $"  ensures  {post}{pa} s {Perm} (reveal {Model}) r",
            "\n{\n" +
            $"  {pMod}.{Names.ClassIndex(parent.Name)} s #{Perm} #{Model};\n" +
            $"  with {Obj}. assert ({pInvAt} s (hide {Obj}) {Perm} {Model});\n" +
            $"  {pMod}.{Names.ClassElimAt(parent.Name)} s (hide {Obj}) #{Perm} #{Model};\n" +
            $"  let ob = {pMod}.{Names.ClassObjAt(parent.Name)} s (hide {Obj});\n" +
            $"  {pMod}.{Names.ClassIntroAt(parent.Name)} s (hide {Obj}) #{Perm} #{Model};\n" +
            $"  let k = CAs.try_recover #(u: unit {{ {built}{pa} ob }}) #unit #(hide ()) (Dn.mkdyn ());\n" +
            "  match k {\n" +
            "    Some u -> {\n" +
            $"      let w = FStar.IndefiniteDescription.indefinite_description_tot ({self})\n" +
            $"                (fun x -> ob == {objOf} x);\n" +
            $"      rewrite ({pInvAt} s (hide {Obj}) {Perm} {Model})\n" +
            $"           as ({pInvAt} s (hide ({objOf} (reveal w))) {Perm} {Model});\n" +
            $"      let x = {Names.DowncastFrom(c.Name, parent.Name)} s #w #{Perm} #{Model};\n" +
            $"      unfold ({asBase} x #{Perm} {Model});\n" +
            $"      fold ({post}{pa} s {Perm} (reveal {Model}) (Some x));\n" +
            "      Some x\n" +
            "    }\n" +
            "    None -> {\n" +
            $"      {pMod}.{Names.ClassForgetImpl(parent.Name)} s (hide {Obj}) #{Perm} #{Model};\n" +
            $"      fold ({post}{pa} s {Perm} (reveal {Model}) None);\n" +
            $"      None #({self})\n" +
            "    }\n" +
            "  }\n" +
            "}");

        // R9.22. The way back, at the end of the branch the test guarded. It is R9.15a
        // with the reference already in hand, so it is ghost: no new reference is made.
        var fo = $"({forget} (reveal own))";
        var rec = $"({objOf} x)";
        parts.Code(
            $"ghost fn {Names.RestoreTo(c.Name, parent.Name)}{tb.Implicit} (s: {pSelf}) (x: {self})" +
            $" (#{Perm}: perm) (#own: erased {model})\n" +
            $"  requires {inv} x #{Perm} (reveal own) ** pure ({pIs} s {rec})\n" +
            $"  ensures  {pInv} s #{Perm} {fo}",
            "\n{\n" +
            $"  fold ({asBase} x #{Perm} {fo});\n" +
            $"  rewrite ({asBase} x #{Perm} {fo}) as ({rec}.pkg.inv {rec}.rep {Perm} {fo});\n" +
            $"  {pMod}.{Names.ClassIntroAt(parent.Name)} s (hide {rec}) #{Perm} #{fo};\n" +
            $"  {pMod}.{Names.ClassForgetImpl(parent.Name)} s (hide {rec}) #{Perm} #{fo};\n" +
            "}");
    }

    /// <summary>
    /// R9.11. The leaf's share and gather, lifted from its own model to the base's. They
    /// are what the vtable's <c>vshare</c> and <c>vgather</c> slots are filled with.
    /// </summary>
    public string EmitLeafShareGather(IrClass c, IrClass parent)
    {
        var tb = TypeBinders.Of(c);
        var sb = new StringBuilder();
        var self = tb.App(Names.ClassType(c.Name));
        var asBase = Names.ClassAsBase(c.Name, parent.Name);
        var pModel = ParentType(c, Names.ClassModel(parent.Name));
        var inv = Names.ClassInv(c.Name);
        var half = $"({Perm} /. 2.0R)";
        var alt = Names.Alt(Model);

        sb.AppendLine();
        sb.AppendLine($"ghost fn {asBase}_share{tb.Implicit} (this: {self}) (#{Perm}: perm) (#{Model}: erased {pModel})");
        sb.AppendLine($"  requires {asBase} this #{Perm} {Model}");
        sb.AppendLine($"  ensures  {asBase} this #{half} {Model} ** {asBase} this #{half} {Model}");
        sb.AppendLine("{");
        sb.AppendLine($"  unfold ({asBase} this #{Perm} {Model});");
        sb.AppendLine($"  with own. assert ({inv} this #{Perm} own);");
        sb.AppendLine($"  {Names.ClassInvShare(c.Name)} this #{Perm} #own;");
        sb.AppendLine($"  fold ({asBase} this #{half} {Model});");
        sb.AppendLine($"  fold ({asBase} this #{half} {Model});");
        sb.AppendLine("}");
        sb.AppendLine();
        sb.AppendLine("[@@allow_ambiguous]");
        sb.AppendLine($"ghost fn {asBase}_gather{tb.Implicit} (this: {self}) ({Perm}: perm) (q: perm)" +
                      $" (#{Model}: erased {pModel}) (#{alt}: erased {pModel})");
        sb.AppendLine($"  requires {asBase} this #{Perm} {Model} ** {asBase} this #q {alt}");
        sb.AppendLine($"  ensures  {asBase} this #({Perm} +. q) {Model} **" +
                      $" pure (reveal {Model} == reveal {alt})");
        sb.AppendLine("{");
        sb.AppendLine($"  unfold ({asBase} this #{Perm} {Model});");
        sb.AppendLine($"  with own. assert ({inv} this #{Perm} own);");
        sb.AppendLine($"  unfold ({asBase} this #q {alt});");
        sb.AppendLine($"  with own2. assert ({inv} this #q own2);");
        sb.AppendLine($"  {Names.ClassInvGatherGen(c.Name)} this {Perm} q #own #own2;");
        sb.AppendLine($"  fold ({asBase} this #({Perm} +. q) {Model});");
        sb.AppendLine("}");
        return sb.ToString();
    }

    // =======================================================================
    // Shared helpers
    // =======================================================================

    private const string PostModel = "post_this";

    /// <summary>R9.26. The library module every hierarchy's vtable and object record come from.</summary>
    private const string Dispatch = "Pulse.Lib.CSharp.Dispatch";

    /// <summary>
    /// R9.3-adjacent, without the diagnostic: whether a virtual method has a slot. A
    /// subclass asks this about its ancestors' methods, which have already been checked and
    /// reported on where they were declared.
    /// </summary>
    public static bool Admissible(IrMethod v) =>
        Value(v).All(ParameterSupported)
        && (v.ReturnType is IrPrim or IrTypeParamType or IrClassType ||
            v.ReturnType is IrArrayType a && ValueType(a.Element));

    private static bool ValueType(IrType type) =>
        type is IrPrim { IsMachineInt: true } or IrPrim { Kind: PrimKind.Bool } or IrTypeParamType;

    private static bool ParameterSupported(IrParam p) =>
        ValueType(p.Type) && p.Mode is ParamMode.Value or ParamMode.Ref or ParamMode.Out ||
        p.Mode == ParamMode.Value &&
        (p.Type is IrArrayType a && ValueType(a.Element) || p.Type is IrClassType);

    /// <summary>Refuse shapes not represented by the checked shared slot plan.</summary>
    public bool CheckVirtual(IrClass c, IrMethod v)
    {
        if (v.TypeParameters.Except(c.TypeParameters).Any())
        {
            diagnostics.Error("PALCS0545", v.Loc,
                $"`{c.Name}.{Member(v)}` declares method type parameters. Higher-rank generic " +
                "virtual slots are not yet translated; class type parameters are supported.");
            return false;
        }
        foreach (var p in Value(v))
        {
            if (ParameterSupported(p)) continue;
            diagnostics.Error("PALCS0545", p.Loc,
                $"`{c.Name}.{Member(v)}` takes `{p.Name}` with a shape not supported by the slot ABI. " +
                "Supported shapes are values, value-typed ref/out parameters, arrays of values, " +
                "and owned object references (doc/translation.md R40.9-R40.11).");
            return false;
        }
        if (v.ReturnType is IrClassType { Plain: false } own && own.Name == c.Name)
        {
            // D4. A slot returning its own class is a knot in the root's object record.
            string? why =
                c.BaseType is not null ? "only the root of a hierarchy declares one" :
                own.Nullable ? "its result must not be nullable" :
                !v.Divergent ? "the slot names the record it belongs to, which is admitted only " +
                               "as a divergent computation, so it must be `[Divergent]`" : null;
            if (why is null) return true;
            diagnostics.Error("PALCS0868", v.Loc,
                $"`{c.Name}.{Member(v)}` returns `{c.Name}` from a virtual slot, and {why} " +
                "(doc/divergence-plan.md D4).");
            return false;
        }
        // R40.11a. A `[Plain]` reference owns nothing (R12.1): what it points to is owned
        // by whatever spatial assertion names it, so a slot passes it as a value.
        if (v.ReturnType is IrPrim or IrTypeParamType or IrClassType ||
            v.ReturnType is IrArrayType array && ValueType(array.Element)) return true;
        diagnostics.Error("PALCS0545", v.Loc,
            $"`{c.Name}.{Member(v)}` returns `{v.ReturnType}`, whose ownership shape is not supported " +
            "by the slot ABI (doc/translation.md R40.9-R40.11).");
        return false;
    }

    /// <summary>
    /// The member's own name within the class that <em>declared</em> it. R9.18: an
    /// inherited virtual keeps the name it was declared with all the way down, so that a
    /// subclass three levels away fills the slot the root named.
    /// </summary>
    /// <summary>
    /// D2. A slot's effect is its declaration's: a <c>[Divergent]</c> virtual method is an
    /// <c>stt_div</c> slot, and everything that dispatches through it is divergent too.
    /// </summary>
    private static string Stt(IrMethod v) => v.Divergent ? "stt_div" : "stt";

    private static string Fn(IrMethod v) => v.Divergent ? "divergent fn" : "fn";

    private static string Member(IrMethod m) => Names.Member(m.Name, m.DeclaringClass!);

    /// <summary>The method's parameters other than the receiver.</summary>
    private static IEnumerable<IrParam> Value(IrMethod v) =>
        v.Parameters.Where(p => p.Name != Names.This);

    /// <summary>
    /// R9.7. The virtual method's contract, read at <paramref name="c"/>'s model. The
    /// receiver denotes the model binder, exactly as R4.10 makes it denote the model in an
    /// ordinary instance method's contract.
    /// </summary>
    /// <param name="c">The class whose model the contract is read at.</param>
    /// <param name="module">
    /// The class whose module the contract is being written into, when that is not
    /// <paramref name="c"/>. R9.18's derived slots state a *parent's* contract inside a
    /// *subclass's* module, and a name is qualified or not according to where it is
    /// written, not according to whose model it is about.
    /// </param>
    private MethodPlan SlotPlan(
        IrClass c, IrMethod v, string binder, string valueType,
        Func<string, string, string> owns, IrClass? module = null, MethodPlan.KnotResult? knot = null)
    {
        var type = module?.BaseType is { } inherited && inherited.Name == c.Name
            ? inherited : IrHierarchy.Self(c);
        var modelType = module is null
            ? TypeBinders.Of(c).App(Names.ClassModel(c.Name))
            : ParentType(module, Names.ClassModel(c.Name));
        var signature = v with
        {
            TypeParameters = [],
            DefaultedTypeParameters = [],
            DeclaringClass = c.Name,
            Overrides = null,
            Body = null,
            Parameters = [.. v.Parameters.Select(p => p.Name == Names.This ? p with { Type = type } : p)],
        };
        return new MethodPlan(signature, spec, diagnostics,
            receiverContract: new MethodPlan.ReceiverContract(
                binder, valueType, modelType, type, Model, Perm, (module ?? c).Name, owns, knot));
    }

    private static string GhostArguments(MethodPlan plan, string model = Model) =>
        string.Concat(plan.Binders.Where(b => b.StartsWith("(#", StringComparison.Ordinal))
            .Select(CodeEmitter.BinderName)
            .Select(name => " #" + (name == Model ? model : name)));

    internal static string InvokeName(IrClass c, IrMethod v) => Names.Dispatch(c.Name, Member(v)) + "_invoke";

    private static string OutcomePost(MethodPlan plan) => plan.Raises is null
        ? $"fun {Ret} -> {plan.Ensures}"
        : $"fun call_outcome -> {Effects}.exit_post (fun {Ret} -> {plan.Ensures}) {plan.Raises} call_outcome";

    private void EmitInvoke(Parts parts, IrClass c, IrMethod v)
    {
        var tb = TypeBinders.Of(c);
        var plan = SlotPlan(c, v, "x", "qp.impl", (p, m) => $"qp.inv x {p} {m}");
        var args = string.Concat(Value(v).Select(p => " " + Names.Local(p.Name)));
        parts.Private($"let {InvokeName(c, v)}{tb.Explicit} (qp: {tb.App(Names.ClassVtbl(c.Name))})" +
            $" {string.Join(" ", plan.Binders)}\n" +
            $"  : {Stt(v)} ({Effects}.outcome exn ({Types.Render(v.ReturnType)}))" +
            $" ({plan.Requires}) ({OutcomePost(plan)}) =\n" +
            $"  qp.tbl.{Names.VtblSlot(Member(v))} x{args}{GhostArguments(plan)}");
    }

    private static string CallAndRestore(string call, string cleanup, bool returnsValue, bool raises,
        string? raisedCleanup = null)
    {
        if (!raises) return (returnsValue ? $"  let v = {call};\n" : $"  {call};\n") +
            cleanup + (returnsValue ? "  v\n" : "");
        static string Nest(string text) => string.Concat(text.Split('\n').Where(line => line.Length > 0)
            .Select(line => "    " + line + "\n"));
        return $"  let outcome = {call};\n  match outcome {{\n" +
            $"    {Effects}.Normal v -> {{\n{Nest(cleanup)}" +
            (returnsValue ? "      v\n" : "") + "    }\n" +
            $"    {Effects}.Raised e -> {{\n{Nest(raisedCleanup ?? cleanup)}      raise e\n    }}\n  }}\n";
    }

    private static string ParentType(IrClass c, string head)
    {
        var parent = c.BaseType ?? throw new InvalidOperationException($"No parent for {c.Name}");
        return Types.Applied($"{Names.ClassModule(parent.Name)}.{head}", parent.TypeArguments, withEquality: true);
    }

    /// <summary>
    /// R3.9d. The refined model type. Shared with the M2 class emitter rather than copied,
    /// so that an abstract class and a leaf cannot drift apart on what a model is.
    /// </summary>
    public void EmitModelType(StringBuilder sb, IrClass c)
    {
        var modelScope = new SpecScope
        {
            ResultTerm = Model,
            ResultKind = MethodPlan.KindOf(c.ModelType),
            DefiningClass = c.Name,
        };
        var pred = c.ModelRefinements.Length == 0
            ? "True"
            : SpecEmitter.Conjunction(c.ModelRefinements.Select(r => spec.AsProp(spec.Emit(r, modelScope))));
        // R15.2. The refinement is a predicate on the model, so it takes the parameter
        // implicitly like every other non-type definition; the model type is a type
        // definition, so it takes it explicitly.
        var tb = TypeBinders.Of(c);
        sb.AppendLine($"let {Names.ClassModelPred(c.Name)}{tb.Implicit} " +
                      $"({Model}: {Types.Render(c.ModelType)}) : prop =");
        sb.AppendLine($"  {pred}");
        sb.AppendLine();
        sb.AppendLine($"type {Names.ClassModel(c.Name)}{tb.Explicit} = " +
                      $"{Model}: {Types.Render(c.ModelType)} {{ {Names.ClassModelPred(c.Name)}{tb.ImplicitArguments} {Model} }}");
        sb.AppendLine();
    }

    /// <summary>R3.9c. Each <c>[Spec]</c> member as a pure function of the model.</summary>
    public void EmitObservations(StringBuilder sb, IrClass c)
    {
        foreach (var o in c.Observations)
        {
            var obsScope = new SpecScope { DefiningClass = c.Name };
            obsScope.Bind(c.ModelMember, new Term(Model, MethodPlan.KindOf(c.ModelType), c.ModelType));
            var (ret, text) = o.ReturnType switch
            {
                IrPrim { Kind: PrimKind.Bool } => ("prop", spec.AsProp(spec.Emit(o.Body, obsScope))),
                IrPrim { IsMachineInt: true } => ("int", spec.Math(o.Body, obsScope)),
                _ => (Types.Render(o.ReturnType), spec.Emit(o.Body, obsScope).Text),
            };
            var tb = TypeBinders.Of(c);
            sb.AppendLine($"let {Names.Observation(c.Name, o.Name)}{tb.Implicit} " +
                          $"({Model}: {tb.App(Names.ClassModel(c.Name))}) : {ret} =");
            sb.AppendLine($"  {text}");
            sb.AppendLine();
        }
    }

    private static void Header(StringBuilder sb, string module)
    {
        sb.AppendLine($"module {module}");
        sb.AppendLine("#lang-pulse");
        sb.AppendLine();
        sb.AppendLine(Preamble.Opens);
        sb.AppendLine();
        sb.AppendLine(Preamble.Modules);
        sb.AppendLine();
        sb.AppendLine("module T = FStar.Tactics");
        sb.AppendLine("module Dn = FStar.Dyn");
        sb.AppendLine("module CAs = Pulse.Lib.CSharp.Assumptions");
        // R9.26. The vtable and object record fields are this module's.
        sb.AppendLine($"open {Dispatch}");
        sb.AppendLine();
    }
}
