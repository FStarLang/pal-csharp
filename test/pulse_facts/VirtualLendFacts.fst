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

[@@expect_failure [3]]
noeq type slots (a:Type0) =
  | Slots : impl: Type0 -> owns: (impl -> a -> slprop) ->
    view: (x:impl -> m:erased a ->
      stt D.dyn (owns x m) (fun r -> exists* (o: object a). pure (r == D.mkdyn o))) ->
    slots a
and object (a:Type0) =
  | Obj : impl: Type0 -> value: impl -> object a

// Parameterising the table by the predicate a returned object satisfies is
// accepted, because the predicate is a value and not the type being defined. The
// open question is the fixpoint `self == owns`. Pulse has no guarded fixpoint for
// slprops, and every non-recursive definition of `owns` reached so far mentions
// `owns` again.
noeq type pslots (a:Type0) (self: D.dyn -> a -> slprop) = {
  impl: Type0;
  owns: impl -> a -> slprop;
  view: (x:impl -> m:erased a ->
    stt D.dyn (owns x m) (fun r -> exists* (m':a). self r m'));
}
