module OpenWorldCastFacts

/// A design study for checked downcasts in an open class hierarchy (M3 of
/// doc/generic-dispatch-plan.md), written directly in Pulse before any emitter change.
///
/// `R9.13`'s `recover` returns an object only when its witness is already known, so a
/// base-typed reference `s : Base<T>` built by an unknown subclass cannot be cast to
/// `Leaf<T>` with it. Doing so needs a genuine runtime type test. The study adds one
/// trusted operation, `try_recover`, and shows that it gives:
///
///   * `s as Leaf<T>`, with ownership transfer and identity on success, and the original
///     ownership kept on failure;
///   * `s as Mid<T>` for *every* `Mid<T>` descendant, including ones defined later,
///     because each intermediate class presents one fixed parent-level package;
///   * a two-step cast `Base<T>` -> `Mid<T>` -> `MidLeaf<T>`;
///   * a client that casts, calls a leaf-only member, and gives the object back.
///
/// It also pins what the operation does *not* give (section 7).

open Pulse

module B = Pulse.Lib.Box
module C = Pulse.Lib.Core
module Dn = FStar.Dyn

#lang-pulse


// =================================================================================
// 1. The runtime type test
// =================================================================================

/// ```csharp
/// x is A y      // x's static type is B
/// ```
/// The CLR compares the runtime type stored in `d`'s object header with `a`. If they
/// agree it yields the same object at type `a`; otherwise it yields nothing.
///
/// `None -> True` is deliberate: a failed test says nothing in the logic, so F*'s
/// inability to refute type equality never becomes a false negative. The stronger
/// `None -> ~(a == b)` would need decidable type equality.
///
/// Faithfulness obligation on the caller (the emitter): `a` and `b` must be chosen so
/// that the CLR test succeeds only when `a == b`. Section 2 shows the choice used here:
/// a singleton type on the dispatch package, which is one fixed value per class
/// instantiation (the CLR keeps generic type arguments at runtime).
///
/// This breaks parametricity for code that performs type tests, as C#'s `is` does; F*'s
/// logic does not assume parametricity, so consistency is unaffected (`try_recover_never`
/// below is an implementation of the same signature).
assume
val try_recover (#a: Type u#a) (#b: Type u#a) (#x: erased b)
                (d: Dn.dyn { d == Dn.mkdyn (reveal x) })
  : stt_div (option a) emp (fun r -> pure (match r with
      | Some y -> a == b /\ y === reveal x
      | None -> True))

/// Consistency: the signature is inhabited, at every universe, by a computation that
/// never succeeds -- and terminates, lifted into `stt_div` by `lift_stt_div`. (Written with
/// the combinators because Pulse `fn`s cannot be universe-polymorphic.)
///
/// The test is in `stt_div` (doc/divergence-plan.md D3): it needs no witness at the target
/// type, so it ties a Landin knot through the heap (DivergenceFacts.fst §1), and in `stt` that
/// knot would be a "terminating" function that loops. Its callers are `divergent fn`s.
let try_recover_post (#a: Type u#a) (#b: Type u#a) (x: b) (r: option a) : prop =
  match r with
  | Some y -> a == b /\ y === x
  | None -> True

let try_recover_never (#a: Type u#a) (#b: Type u#a) (#x: erased b)
                      (d: Dn.dyn { d == Dn.mkdyn (reveal x) })
  : stt_div (option a) emp (fun r -> pure (try_recover_post (reveal x) r))
  = C.lift_stt_div (C.bind_stt
      (C.lift_atomic (C.lift_ghost_neutral (C.intro_pure (try_recover_post (reveal x) (None #a)) ())
                                           Pulse.Lib.NonInformative.non_informative_unit))
      (fun _ -> C.return_stt_noeq (None #a) (fun r -> pure (try_recover_post (reveal x) r))))

/// The existing `R9.13` axiom, restated so the study is self-contained.
assume
val recover (#a: Type u#a) (#x: erased a) (d: Dn.dyn { d == Dn.mkdyn (reveal x) })
  : stt a emp (fun y -> pure (y == reveal x))


// =================================================================================
// 2. The base class `Base<T>` and its exact-package test
// =================================================================================

/// ```csharp
/// public abstract class Base<T> { public abstract T Get(); }
/// ```
noeq
type vtbl (t: Type0) = {
  impl: Type0;
  inv: impl -> perm -> t -> slprop;
  get: (x: impl) -> (#p: perm) -> (#m: erased t) ->
       stt t (inv x p m) (fun r -> inv x p m ** pure (r == reveal m));
}

noeq
type obj (t: Type0) = { pkg: vtbl t; rep: pkg.impl }

let base (t: Type0) : Type0 = Dn.dyn

let base_at (#t: Type0) (o: obj t) (p: perm) (m: t) : slprop = o.pkg.inv o.rep p m

let base_inv (#t: Type0) (s: base t) (p: perm) (m: t) : slprop =
  exists* (o: obj t). pure (s == Dn.mkdyn o) ** base_at o p m

/// Virtual dispatch.
fn base_get (#t: Type0) (s: base t) (#p: perm) (#m: erased t)
  preserves base_inv s p m
  returns r: t
  ensures pure (r == reveal m)
{
  unfold (base_inv s p m);
  with o. assert (base_at #t o p m);
  let ob = recover #(obj t) #o s;
  rewrite (base_at o p m) as (ob.pkg.inv ob.rep p m);
  let f = ob.pkg.get;
  let r = f ob.rep #p #m;
  rewrite (ob.pkg.inv ob.rep p m) as (base_at ob p m);
  fold (base_inv s p m);
  r
}

/// "`o` is exactly a `C`", for a class whose package is `w`. Testing the *package*,
/// not the representation type, is what makes ownership transfer sound: two classes may
/// share a representation type, but each has its own package, and the package carries
/// the object invariant.
let is_pkg (#t: Type0) (w: vtbl t) (o: obj t) : Type u#4 = v: vtbl t { v == o.pkg }
let pkg_of (#t: Type0) (w: vtbl t) : Type u#4 = v: vtbl t { v == w }

/// The one emitted cast primitive: test `o.pkg` against a fixed package `w`.
divergent fn test_pkg (#t: Type0) (w: vtbl t) (o: obj t)
  returns ok: bool
  ensures pure (ok ==> o.pkg == w)
{
  let r = try_recover #(pkg_of w) #(is_pkg w o) #(hide (o.pkg <: is_pkg w o))
                      (Dn.mkdyn #(is_pkg w o) o.pkg);
  match r {
    Some y -> { true }
    None -> { false }
  }
}


// =================================================================================
// 3. A sealed leaf `Leaf<T>`
// =================================================================================

/// ```csharp
/// public sealed class Leaf<T> : Base<T> { T v; public override T Get() => v;
///                                          public void Set(T x) { v = x; } }
/// ```
let leaf (t: Type0) : Type0 = B.box t

let leaf_inv (#t: Type0) (r: leaf t) (p: perm) (m: t) : slprop = B.pts_to r #p m

fn leaf_get (#t: Type0) (r: leaf t) (#p: perm) (#m: erased t)
  requires leaf_inv r p m
  returns v: t
  ensures leaf_inv r p m ** pure (v == reveal m)
{
  unfold (leaf_inv r p m);
  let v = B.(!r);
  fold (leaf_inv r p m);
  v
}

fn leaf_set (#t: Type0) (r: leaf t) (x: t) (#m: erased t)
  requires leaf_inv r 1.0R m
  ensures leaf_inv r 1.0R x
{
  unfold (leaf_inv r 1.0R m);
  B.(r := x);
  fold (leaf_inv r 1.0R x);
}

/// One fixed package per instantiation `Leaf<T>`.
let leaf_vtbl (t: Type0) : vtbl t = { impl = leaf t; inv = leaf_inv; get = leaf_get }

let leaf_obj (#t: Type0) (r: leaf t) : obj t = { pkg = leaf_vtbl t; rep = r }

let leaf_up (#t: Type0) (r: leaf t) : base t = Dn.mkdyn (leaf_obj r)

ghost fn leaf_upcast (#t: Type0) (r: leaf t) (#p: perm) (#m: erased t)
  requires leaf_inv r p m
  ensures base_inv (leaf_up r) p m
{
  rewrite (leaf_inv r p m) as (base_at (leaf_obj r) p m);
  fold (base_inv (leaf_up r) p m);
}

fn new_leaf (#t: Type0) (x: t)
  returns s: base t
  ensures base_inv s 1.0R x
{
  let r = B.alloc x;
  fold (leaf_inv r 1.0R x);
  leaf_upcast r;
  leaf_up r
}

/// ```csharp
/// Leaf<T> l = s as Leaf<T>;
/// ```
/// On success the leaf's own invariant is handed over, and `s` is that leaf, upcast.
/// On failure nothing is learnt and `s` keeps its ownership.
let as_leaf_post (#t: Type0) (s: base t) (p: perm) (m: t) (r: option (leaf t)) : slprop =
  match r with
  | Some l -> leaf_inv l p m ** pure (s == leaf_up l)
  | None -> base_inv s p m

divergent fn base_as_leaf (#t: Type0) (s: base t) (#p: perm) (#m: erased t)
  requires base_inv s p m
  returns r: option (leaf t)
  ensures as_leaf_post s p m r
{
  unfold (base_inv s p m);
  with o. assert (base_at #t o p m);
  let ob = recover #(obj t) #o s;
  rewrite (base_at o p m) as (ob.pkg.inv ob.rep p m);
  let ok = test_pkg (leaf_vtbl t) ob;
  if ok {
    let l : leaf t = coerce_eq #ob.pkg.impl #(leaf t) () ob.rep;
    rewrite (ob.pkg.inv ob.rep p m) as (leaf_inv l p m);
    fold (as_leaf_post s p m (Some l));
    Some l
  } else {
    rewrite (ob.pkg.inv ob.rep p m) as (base_at ob p m);
    fold (base_inv s p m);
    fold (as_leaf_post s p m None);
    None #(leaf t)
  }
}


// =================================================================================
// 4. An intermediate class `Mid<T>` with a fixed parent-level package
// =================================================================================

/// ```csharp
/// public abstract class Mid<T> : Base<T> { public abstract int Extra(); }
/// ```
/// `Mid<T>`'s model refines `Base<T>`'s: it also knows an `int`, forgotten by `fst`.
let mmodel (t: Type0) = t & int

noeq
type mvtbl (t: Type0) = {
  mimpl: Type0;
  minv: mimpl -> perm -> mmodel t -> slprop;
  mget: (x: mimpl) -> (#p: perm) -> (#m: erased (mmodel t)) ->
        stt t (minv x p m) (fun r -> minv x p m ** pure (r == fst (reveal m)));
  mextra: (x: mimpl) -> (#p: perm) -> (#m: erased (mmodel t)) ->
          stt int (minv x p m) (fun r -> minv x p m ** pure (r == snd (reveal m)));
}

noeq
type mobj (t: Type0) = { mpkg: mvtbl t; mrep: mpkg.mimpl }

let mid (t: Type0) : Type0 = Dn.dyn

let mid_at (#t: Type0) (o: mobj t) (p: perm) (mm: mmodel t) : slprop = o.mpkg.minv o.mrep p mm

let mid_inv (#t: Type0) (d: mid t) (p: perm) (mm: mmodel t) : slprop =
  exists* (o: mobj t). pure (d == Dn.mkdyn o) ** mid_at o p mm

fn mid_get (#t: Type0) (d: mid t) (#p: perm) (#mm: erased (mmodel t))
  preserves mid_inv d p mm
  returns r: t
  ensures pure (r == fst (reveal mm))
{
  unfold (mid_inv d p mm);
  with o. assert (mid_at #t o p mm);
  let ob = recover #(mobj t) #o d;
  rewrite (mid_at o p mm) as (ob.mpkg.minv ob.mrep p mm);
  let f = ob.mpkg.mget;
  let r = f ob.mrep #p #mm;
  rewrite (ob.mpkg.minv ob.mrep p mm) as (mid_at ob p mm);
  fold (mid_inv d p mm);
  r
}

fn mid_extra (#t: Type0) (d: mid t) (#p: perm) (#mm: erased (mmodel t))
  preserves mid_inv d p mm
  returns r: int
  ensures pure (r == snd (reveal mm))
{
  unfold (mid_inv d p mm);
  with o. assert (mid_at #t o p mm);
  let ob = recover #(mobj t) #o d;
  rewrite (mid_at o p mm) as (ob.mpkg.minv ob.mrep p mm);
  let f = ob.mpkg.mextra;
  let r = f ob.mrep #p #mm;
  rewrite (ob.mpkg.minv ob.mrep p mm) as (mid_at ob p mm);
  fold (mid_inv d p mm);
  r
}

/// `Mid<T>` read at `Base<T>`'s model.
let mid_base_inv (#t: Type0) (d: mid t) (p: perm) (m: t) : slprop =
  exists* (mm: mmodel t). mid_inv d p mm ** pure (fst mm == m)

fn mid_base_get (#t: Type0) (d: mid t) (#p: perm) (#m: erased t)
  requires mid_base_inv d p m
  returns r: t
  ensures mid_base_inv d p m ** pure (r == reveal m)
{
  unfold (mid_base_inv d p m);
  let r = mid_get d;
  fold (mid_base_inv d p m);
  r
}

/// THE KEY DESIGN CHOICE. Every `Mid<T>` descendant presents *this one* package to
/// `Base<T>`: its `impl` is the `Mid<T>` reference and its `inv` is `Mid<T>`'s open
/// invariant, which dispatches through the descendant's own `mpkg`. So "is a `Mid<T>`"
/// is a single package test, whatever the descendant, including ones written later.
let mid_as_base_vtbl (t: Type0) : vtbl t =
  { impl = mid t; inv = mid_base_inv; get = mid_base_get }

let mid_obj (#t: Type0) (d: mid t) : obj t = { pkg = mid_as_base_vtbl t; rep = d }

let mid_up (#t: Type0) (d: mid t) : base t = Dn.mkdyn (mid_obj d)

ghost fn mid_upcast (#t: Type0) (d: mid t) (#p: perm) (#m: erased t)
  requires mid_base_inv d p m
  ensures base_inv (mid_up d) p m
{
  rewrite (mid_base_inv d p m) as (base_at (mid_obj d) p m);
  fold (base_inv (mid_up d) p m);
}

let as_mid_post (#t: Type0) (s: base t) (p: perm) (m: t) (r: option (mid t)) : slprop =
  match r with
  | Some d -> mid_base_inv d p m ** pure (s == mid_up d)
  | None -> base_inv s p m

/// ```csharp
/// Mid<T> d = s as Mid<T>;
/// ```
divergent fn base_as_mid (#t: Type0) (s: base t) (#p: perm) (#m: erased t)
  requires base_inv s p m
  returns r: option (mid t)
  ensures as_mid_post s p m r
{
  unfold (base_inv s p m);
  with o. assert (base_at #t o p m);
  let ob = recover #(obj t) #o s;
  rewrite (base_at o p m) as (ob.pkg.inv ob.rep p m);
  let ok = test_pkg (mid_as_base_vtbl t) ob;
  if ok {
    let d : mid t = coerce_eq #ob.pkg.impl #(mid t) () ob.rep;
    rewrite (ob.pkg.inv ob.rep p m) as (mid_base_inv d p m);
    fold (as_mid_post s p m (Some d));
    Some d
  } else {
    rewrite (ob.pkg.inv ob.rep p m) as (base_at ob p m);
    fold (base_inv s p m);
    fold (as_mid_post s p m None);
    None #(mid t)
  }
}


// =================================================================================
// 5. A leaf under `Mid<T>`, and the two-step cast
// =================================================================================

/// ```csharp
/// public sealed class MidLeaf<T> : Mid<T> { T v; int k; ... public void Bump() { k++; } }
/// ```
let midleaf (t: Type0) : Type0 = B.box (mmodel t)

let midleaf_inv (#t: Type0) (r: midleaf t) (p: perm) (mm: mmodel t) : slprop = B.pts_to r #p mm

fn midleaf_get (#t: Type0) (r: midleaf t) (#p: perm) (#mm: erased (mmodel t))
  requires midleaf_inv r p mm
  returns v: t
  ensures midleaf_inv r p mm ** pure (v == fst (reveal mm))
{
  unfold (midleaf_inv r p mm);
  let v = B.(!r);
  fold (midleaf_inv r p mm);
  fst v
}

fn midleaf_extra (#t: Type0) (r: midleaf t) (#p: perm) (#mm: erased (mmodel t))
  requires midleaf_inv r p mm
  returns v: int
  ensures midleaf_inv r p mm ** pure (v == snd (reveal mm))
{
  unfold (midleaf_inv r p mm);
  let v = B.(!r);
  fold (midleaf_inv r p mm);
  snd v
}

fn midleaf_bump (#t: Type0) (r: midleaf t) (#mm: erased (mmodel t))
  requires midleaf_inv r 1.0R mm
  ensures midleaf_inv r 1.0R (fst mm, snd mm + 1)
{
  unfold (midleaf_inv r 1.0R mm);
  let v = B.(!r);
  B.(r := (fst v, snd v + 1));
  fold (midleaf_inv r 1.0R (fst mm, snd mm + 1));
}

let midleaf_mvtbl (t: Type0) : mvtbl t =
  { mimpl = midleaf t; minv = midleaf_inv; mget = midleaf_get; mextra = midleaf_extra }

let midleaf_mobj (#t: Type0) (r: midleaf t) : mobj t = { mpkg = midleaf_mvtbl t; mrep = r }

let midleaf_up (#t: Type0) (r: midleaf t) : mid t = Dn.mkdyn (midleaf_mobj r)

ghost fn midleaf_upcast (#t: Type0) (r: midleaf t) (#p: perm) (#mm: erased (mmodel t))
  requires midleaf_inv r p mm
  ensures mid_inv (midleaf_up r) p mm
{
  rewrite (midleaf_inv r p mm) as (mid_at (midleaf_mobj r) p mm);
  fold (mid_inv (midleaf_up r) p mm);
}

fn new_midleaf (#t: Type0) (x: t) (k: int)
  returns s: base t
  ensures base_inv s 1.0R x
{
  let r = B.alloc (x, k);
  fold (midleaf_inv r 1.0R (x, k));
  midleaf_upcast r;
  fold (mid_base_inv (midleaf_up r) 1.0R x);
  mid_upcast (midleaf_up r);
  mid_up (midleaf_up r)
}

/// The exact test one level down, against `Mid<T>`'s package table.
divergent fn test_mpkg (#t: Type0) (w: mvtbl t) (o: mobj t)
  returns ok: bool
  ensures pure (ok ==> o.mpkg == w)
{
  let r = try_recover #(v: mvtbl t { v == w }) #(v: mvtbl t { v == o.mpkg })
                      #(hide (o.mpkg <: (v: mvtbl t { v == o.mpkg })))
                      (Dn.mkdyn #(v: mvtbl t { v == o.mpkg }) o.mpkg);
  match r {
    Some y -> { true }
    None -> { false }
  }
}

let as_midleaf_post (#t: Type0) (s: base t) (p: perm) (m: t) (r: option (midleaf t)) : slprop =
  match r with
  | Some l -> (exists* (mm: mmodel t). midleaf_inv l p mm ** pure (fst mm == m)) **
              pure (s == mid_up (midleaf_up l))
  | None -> base_inv s p m

/// ```csharp
/// MidLeaf<T> l = s as MidLeaf<T>;     // s : Base<T>, two levels up
/// ```
divergent fn base_as_midleaf (#t: Type0) (s: base t) (#p: perm) (#m: erased t)
  requires base_inv s p m
  returns r: option (midleaf t)
  ensures as_midleaf_post s p m r
{
  let od = base_as_mid s;
  match od {
    None -> {
      rewrite (as_mid_post s p m od) as (base_inv s p m);
      fold (as_midleaf_post s p m None);
      None #(midleaf t)
    }
    Some d -> {
      rewrite (as_mid_post s p m od) as (mid_base_inv d p m ** pure (s == mid_up d));
      unfold (mid_base_inv d p m);
      with mm. assert (mid_inv d p mm);
      unfold (mid_inv d p mm);
      with o. assert (mid_at #t o p mm);
      let ob = recover #(mobj t) #o d;
      rewrite (mid_at o p mm) as (ob.mpkg.minv ob.mrep p mm);
      let ok = test_mpkg (midleaf_mvtbl t) ob;
      if ok {
        let l : midleaf t = coerce_eq #ob.mpkg.mimpl #(midleaf t) () ob.mrep;
        rewrite (ob.mpkg.minv ob.mrep p mm) as (midleaf_inv l p mm);
        fold (as_midleaf_post s p m (Some l));
        Some l
      } else {
        rewrite (ob.mpkg.minv ob.mrep p mm) as (mid_at ob p mm);
        fold (mid_inv d p mm);
        fold (mid_base_inv d p m);
        mid_upcast d;
        rewrite (base_inv (mid_up d) p m) as (base_inv s p m);
        fold (as_midleaf_post s p m None);
        None #(midleaf t)
      }
    }
  }
}


// =================================================================================
// 6. Clients
// =================================================================================

/// A `Mid<T>` descendant written after `base_as_mid`: the cast still recognises it,
/// because it presents `mid_as_base_vtbl` like every other `Mid<T>`.
let late_inv (#t: Type0) (r: B.box t) (p: perm) (mm: mmodel t) : slprop =
  B.pts_to r #p (fst mm) ** pure (snd mm == 42)

fn late_get (#t: Type0) (r: B.box t) (#p: perm) (#mm: erased (mmodel t))
  requires late_inv r p mm
  returns v: t
  ensures late_inv r p mm ** pure (v == fst (reveal mm))
{
  unfold (late_inv r p mm);
  let v = B.(!r);
  fold (late_inv r p mm);
  v
}

fn late_extra (#t: Type0) (r: B.box t) (#p: perm) (#mm: erased (mmodel t))
  requires late_inv r p mm
  returns v: int
  ensures late_inv r p mm ** pure (v == snd (reveal mm))
{
  unfold (late_inv r p mm);
  fold (late_inv r p mm);
  42
}

let late_mvtbl (t: Type0) : mvtbl t =
  { mimpl = B.box t; minv = late_inv; mget = late_get; mextra = late_extra }

fn new_late (#t: Type0) (x: t)
  returns s: base t
  ensures base_inv s 1.0R x
{
  let r = B.alloc x;
  fold (late_inv r 1.0R (x, 42));
  let lo : mobj t = { mpkg = late_mvtbl t; mrep = r };
  rewrite (late_inv r 1.0R (x, 42)) as (mid_at lo 1.0R (x, 42));
  let d : mid t = Dn.mkdyn lo;
  fold (mid_inv d 1.0R (x, 42));
  fold (mid_base_inv d 1.0R x);
  mid_upcast d;
  mid_up d
}

/// ```csharp
/// static int ExtraOr0<T>(Base<T> s) => s is Mid<T> d ? d.Extra() : 0;
/// ```
/// Read-only, for any `Base<T>`: the cast either succeeds, letting a `Mid`-only member
/// be called, or fails and keeps the base ownership. Either way `s` is given back.
divergent fn extra_or_zero (#t: Type0) (s: base t) (#p: perm) (#m: erased t)
  preserves base_inv s p m
  returns r: int
{
  let od = base_as_mid s;
  match od {
    None -> {
      rewrite (as_mid_post s p m od) as (base_inv s p m);
      0
    }
    Some d -> {
      rewrite (as_mid_post s p m od) as (mid_base_inv d p m ** pure (s == mid_up d));
      unfold (mid_base_inv d p m);
      let k = mid_extra d;
      fold (mid_base_inv d p m);
      mid_upcast d;
      rewrite (base_inv (mid_up d) p m) as (base_inv s p m);
      k
    }
  }
}

/// ```csharp
/// static void Reset<T>(Base<T> s, T x) { if (s is Leaf<T> l) l.Set(x); }
/// ```
/// Mutating, through a leaf-only member. The postcondition is exact on both branches
/// and states which one happened only through the model, never through `None`.
divergent fn reset (#t: Type0) (s: base t) (x: t) (#m: erased t)
  requires base_inv s 1.0R m
  ensures exists* m'. base_inv s 1.0R m' ** pure (m' == x \/ m' == reveal m)
{
  let ol = base_as_leaf s;
  match ol {
    None -> {
      rewrite (as_leaf_post s 1.0R m ol) as (base_inv s 1.0R m);
    }
    Some l -> {
      rewrite (as_leaf_post s 1.0R m ol) as (leaf_inv l 1.0R m ** pure (s == leaf_up l));
      leaf_set l x;
      leaf_upcast l;
      rewrite (base_inv (leaf_up l) 1.0R x) as (base_inv s 1.0R x);
    }
  }
}

/// End to end: create a `Leaf`, a `MidLeaf` and a late `Mid` as `Base`, cast each, and
/// check the contents. Every claim follows from the models; none from a type test.
divergent fn client ()
  requires emp
  ensures emp
{
  let s1 = new_leaf #int 1;
  let s2 = new_midleaf #int 2 7;
  let s3 = new_late #int 3;

  reset s1 10;
  let v1 = base_get s1;
  assert (pure (v1 == 10 \/ v1 == 1));

  let e2 = extra_or_zero s2;
  let e3 = extra_or_zero s3;

  let ol = base_as_midleaf s2;
  match ol {
    None -> {
      rewrite (as_midleaf_post s2 1.0R 2 ol) as (base_inv s2 1.0R 2);
      let v2 = base_get s2;
      assert (pure (v2 == 2));
      drop_ (base_inv s1 1.0R _);
      drop_ (base_inv s2 1.0R 2);
      drop_ (base_inv s3 1.0R 3);
    }
    Some l -> {
      rewrite (as_midleaf_post s2 1.0R 2 ol) as (as_midleaf_post s2 1.0R 2 (Some l));
      unfold (as_midleaf_post s2 1.0R 2 (Some l));
      with mm. assert (midleaf_inv l 1.0R mm);
      midleaf_bump l;
      let k = midleaf_extra l;
      assert (pure (k == snd mm + 1));
      let v2 = midleaf_get l;
      assert (pure (v2 == 2));
      drop_ (base_inv s1 1.0R _);
      drop_ (midleaf_inv l 1.0R _);
      drop_ (base_inv s3 1.0R 3);
    }
  }
}


// =================================================================================
// 7. What the test does not give
// =================================================================================

/// A failed test is not a proof of "not a `Leaf<T>`".
[@@expect_failure]
divergent fn none_is_not_a_refutation (#t: Type0) (w: vtbl t) (o: obj t)
  requires emp
  ensures emp
{
  let ok = test_pkg w o;
  if ok { () } else { assert (pure (~(o.pkg == w))) }
}

/// A known `Leaf<T>` is not provably recognised: the test may always fail.
[@@expect_failure]
divergent fn known_leaf_is_not_forced (#t: Type0) (r: leaf t)
  requires emp
  returns ok: bool
  ensures pure (ok == true)
{
  test_pkg (leaf_vtbl t) (leaf_obj r)
}

/// No leaf ownership without a successful test: the representation cannot be retyped.
[@@expect_failure]
fn steal_leaf (#t: Type0) (s: base t) (#p: perm) (#m: erased t)
  requires base_inv s p m
  returns l: leaf t
  ensures leaf_inv l p m
{
  unfold (base_inv s p m);
  with o. assert (base_at #t o p m);
  let ob = recover #(obj t) #o s;
  let l : leaf t = coerce_eq #ob.pkg.impl #(leaf t) () ob.rep;
  rewrite (base_at o p m) as (leaf_inv l p m);
  l
}

/// Nor `Mid<T>` ownership: a class whose representation is a `Mid<T>` reference but
/// whose package is not `mid_as_base_vtbl` does not yield `mid_base_inv`.
[@@expect_failure]
fn steal_mid (#t: Type0) (s: base t) (o: erased (obj t)) (#p: perm) (#m: erased t)
  requires pure (s == Dn.mkdyn (reveal o) /\ (reveal o).pkg.impl == mid t) ** base_at o p m
  returns d: mid t
  ensures mid_base_inv d p m
{
  let ob = recover #(obj t) #o s;
  let d : mid t = coerce_eq #ob.pkg.impl #(mid t) () ob.rep;
  rewrite (base_at o p m) as (mid_base_inv d p m);
  d
}

/// Static disjointness is not available: F* cannot tell `Mid<T>`'s package from
/// `Leaf<T>`'s, because that needs type disequality (`dyn` vs `box t`). This is why the
/// test has to be dynamic.
[@@expect_failure]
let mid_is_not_leaf (t: Type0) : Lemma (~(mid_as_base_vtbl t == leaf_vtbl t)) = ()
