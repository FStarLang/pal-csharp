module NoDvSttPositivity
// Would `stt`'s [@@@strictly_positive] annotations (stt-strictly-positive.patch) still
// check if `stt` were defined without `Dv`? Today `stt = unit -> Dv (Sem.m …)`, and
// `Sem.m`'s `Act` continuation is also `Dv`. This file models Dv-free candidates over
// an abstract `pred` (standing for slprop). Run with plain F*; ./check.sh does.
//
// - S1: today's tree with total continuations. Rejected: `a` is an index, and `Par`
//   instantiates it non-uniformly (`raise_t unit`).
// - S2: a and post as parameters (no Par). Accepted, and so is the slot knot.
// - S3: a state-passing denotation. Accepted, provided slprop's interpretation is
//   itself positive in its slprop argument (here: plain application).
// - S4/S5: a result or post used negatively (e.g. a CPS/WP encoding). Rejected.
// - S6: S2 plus `Par`, with forked threads in their own unit-result layer, so that
//   a stays uniform. Accepted, with the slot knot.
// Without Dv, stt can no longer be Type0: it lives in max(slprop's universe, a).
module F = FStar.FunctionalExtensionality
open FStar.FunctionalExtensionality

assume val pred : Type u#2
assume val star : pred -> pred -> pred
assume val emp : pred
assume val pre_of : Type u#2 -> pred
noeq type action (b:Type u#0) = { pre: pred; post: b -> pred }
let post (a:Type u#a) = a ^-> pred

(* S1: Sem.m with Act's continuation total; a and post are indices *)
noeq type m1 : (a:Type u#a) -> pred -> post a -> Type u#(max 2 (a+1)) =
  | Ret1 : #a:Type u#a -> #p:post a -> x:a -> m1 a (p x) p
  | Act1 : #a:Type u#a -> #p:post a -> #b:Type0 -> f:action b ->
           k:(x:b -> m1 a (f.post x) p) -> m1 a f.pre p
  | Par1 : #pre0:pred -> m0:m1 (FStar.Universe.raise_t unit) pre0 (F.on_dom _ (fun _ -> emp)) ->
           #a:Type u#a -> #pre:pred -> #p:post a -> k:m1 a pre p -> m1 a (star pre0 pre) p
[@@expect_failure [3]]
let stt1 ([@@@strictly_positive] a:Type u#a) (pre:pred) ([@@@strictly_positive] p:a -> pred) =
  m1 a pre (F.on_dom a p)

(* S2: same tree with a and post as parameters (no Par: it changes the result type) *)
noeq type m2 ([@@@strictly_positive] a:Type u#a) ([@@@strictly_positive] p:post a) : pred -> Type u#(max 2 a) =
  | Ret2 : x:a -> m2 a p (p x)
  | Act2 : #b:Type0 -> f:action b -> k:(x:b -> m2 a p (f.post x)) -> m2 a p f.pre
let stt2 ([@@@strictly_positive] a:Type u#a) (pre:pred) ([@@@strictly_positive] p:a -> pred) =
  m2 a (F.on_dom a p) pre

(* S3: state-passing denotation *)
assume val heap : Type0
let pred3 = heap -> prop
let stt3 ([@@@strictly_positive] a:Type0) (pre:pred3) ([@@@strictly_positive] p:a -> pred3) =
  h:heap{pre h} -> (x:a & h':heap{p x h'})

(* Use S2 and S3 as a knot (the slot shape), and controls *)
noeq type o2 = | O2 : (unit -> stt2 o2 emp (fun (r:o2) -> emp)) -> o2
noeq type o3 = | O3 : (unit -> stt3 o3 (fun _ -> True) (fun (r:o3) -> (fun _ -> True))) -> o3
noeq type n2 : Type u#2 = | N2 : (unit -> stt2 unit (pre_of n2) (fun _ -> emp)) -> n2
(* S4: a denotation that consumes the result type negatively must be refused *)
[@@expect_failure [3]]
let stt4 ([@@@strictly_positive] a:Type0) (pre:pred3) ([@@@strictly_positive] p:a -> pred3) =
  (a -> heap) -> heap

(* S5: post used negatively (as a hypothesis on the caller's continuation) must be refused *)
[@@expect_failure [3]]
let stt5 ([@@@strictly_positive] a:Type0) (pre:pred3) ([@@@strictly_positive] p:a -> pred3) =
  (x:a -> h:heap{p x h} -> unit) -> unit

(* The real slot shape over S2: object_of plus a match in the post *)
noeq type object_of ([@@@strictly_positive] s: (i:Type0) -> (i -> pred) -> Type u#2) =
  | Obj : j:Type0 -> jw:(j -> pred) -> sl:s j jw -> v:j -> object_of s
noeq type slots (i:Type0) (ow: i -> pred) : Type u#2 = {
  view : x:i -> stt2 (object_of slots) (ow x) (fun r -> match r with | Obj _ jw _ v -> jw v)
}

(* S6: keep Par, but give forked threads their own unit-result layer so a stays uniform *)
noeq type mu : pred -> Type u#2 =
  | RetU : p:pred -> mu p
  | ActU : #b:Type0 -> f:action b -> #q:(b -> pred) -> k:(x:b -> mu (f.post x)) -> mu f.pre
  | ParU : #p0:pred -> mu p0 -> #p:pred -> mu p -> mu (star p0 p)
noeq type m6 ([@@@strictly_positive] a:Type u#a) ([@@@strictly_positive] p:post a) : pred -> Type u#(max 2 a) =
  | Ret6 : x:a -> m6 a p (p x)
  | Act6 : #b:Type0 -> f:action b -> k:(x:b -> m6 a p (f.post x)) -> m6 a p f.pre
  | Par6 : #pre0:pred -> m0:mu pre0 -> #pre:pred -> k:m6 a p pre -> m6 a p (star pre0 pre)
let stt6 ([@@@strictly_positive] a:Type u#a) (pre:pred) ([@@@strictly_positive] q:a -> pred) =
  m6 a (F.on_dom a q) pre
noeq type slots6 (i:Type0) (ow: i -> pred) : Type u#2 = {
  view6 : x:i -> stt6 (object_of slots6) (ow x) (fun r -> match r with | Obj _ jw _ v -> jw v)
}
