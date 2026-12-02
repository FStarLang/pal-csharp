module VirtualLendFacts
#lang-pulse

// M4, for `SortedSet<T>.GetViewBetween`. That method is `virtual`, and it returns
// a window at the base type. Its slot therefore has to promise the caller a base
// object, which is an `object` whose table is a `slots`. With today's encoding,
// that makes the table type mention itself under the binder of a postcondition.
// F* refuses this, rightly: the occurrence is not strictly positive. This file
// pins that refusal so that the design has to answer it, rather than
// rediscovering it.

open Pulse
module D = FStar.Dyn
module Runtime = Pulse.Lib.CSharp.Assumptions

[@@expect_failure [3]]
noeq type slots (a:Type0) =
  | Slots : impl: Type0 -> owns: (impl -> a -> slprop) ->
    view: (x:impl -> m:erased a ->
      stt D.dyn (owns x m) (fun r -> exists* (o: object a). pure (r == D.mkdyn o))) ->
    slots a
and object (a:Type0) =
  | Obj : impl: Type0 -> value: impl -> object a

// The way out: F*'s positivity check does not look under a `Dv` arrow. A slot can
// therefore quantify over the table type it belongs to. The base predicate is then an
// ordinary, non-recursive definition after the table, so the knot closes with no axiom.
// The cost is the effect. The slot's computation comes out of `Dv` only through
// `hide_div`, so dispatching through it is `stt_div`. Every caller is then a
// `divergent fn`: it has partial correctness only.
noeq type slots (a:Type0) (impl:Type0) (owns: impl -> a -> slprop) =
  | Slots :
    view: (x:impl -> m:erased a -> Dv (stt_div D.dyn (owns x m)
      (fun r -> exists* (o: (i:Type0 & ow:(i -> a -> slprop) & slots a i ow & i)) (m':a).
         pure (r == D.mkdyn o) ** Mkdtuple4?._2 o (Mkdtuple4?._4 o) m'))) ->
    slots a impl owns

// The base object, and what owning one means: no recursion left.
let object (a:Type0) = (i:Type0 & ow:(i -> a -> slprop) & slots a i ow & i)

let at (#a:Type0) (o: object a) (m:a) : slprop = Mkdtuple4?._2 o (Mkdtuple4?._4 o) m

let base_owns (a:Type0) (r:D.dyn) (m:a) : slprop =
  exists* (o: object a). pure (r == D.mkdyn o) ** at o m

let unview (#a #i:Type0) (#ow: i -> a -> slprop) (t: slots a i ow) (x:i) (m:erased a)
  : stt_div D.dyn (ow x m) (fun r -> exists* (o: object a) (m':a).
      pure (r == D.mkdyn o) ** at o m')
  = hide_div (fun () -> Slots?.view t x m)

// Dispatch returns a base object that can be dispatched on again.
divergent fn view (a:Type0) (i:Type0) (ow: i -> a -> slprop) (t: slots a i ow) (x:i) (m:erased a)
  requires ow x m
  returns r: D.dyn
  ensures exists* (m':a). base_owns a r m'
{
  let r = unview t x m;
  with o m'. _;
  fold (base_owns a r m');
  r
}

// A view of a view: the returned base object is dispatched on again, through the
// table it carries, with only R9.22's `recover`.
divergent fn view_again (a:Type0) (r:D.dyn) (#m:erased a)
  requires base_owns a r m
  returns r': D.dyn
  ensures exists* (m':a). base_owns a r' m'
{
  unfold (base_owns a r m);
  with (o: erased (object a)). _;
  let actual = Runtime.recover #(object a) #o r;
  rewrite (at (reveal o) (reveal m)) as (at actual (reveal m));
  unfold (at actual (reveal m));
  view a (Mkdtuple4?._1 actual) (Mkdtuple4?._2 actual) (Mkdtuple4?._3 actual) (Mkdtuple4?._4 actual) m
}

// A terminating caller cannot use it.
[@@expect_failure]
fn view_total (a:Type0) (i:Type0) (ow: i -> a -> slprop) (t: slots a i ow) (x:i) (m:erased a)
  requires ow x m
  returns r: D.dyn
  ensures exists* (m':a). base_owns a r m'
{
  view a i ow t x m
}
