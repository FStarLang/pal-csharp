module TotalVirtualLendFacts
#lang-pulse
open Pulse.Lib.Core
open Pulse.Main

// A total alternative to VirtualLendFacts' `Dv` knot. It needs the upstream Pulse
// change in stt-strictly-positive.patch, which marks `stt`'s result type and
// postcondition `[@@@strictly_positive]`. F* checks that annotation against the
// definition (`PulseCore.InstantiatedSemantics.stt`); it is not trusted. Without the
// patch, `slots` below fails with Error 3. Run ./check.sh to check this file both ways.
//
// What the annotation does and does not allow:
// - an object type may occur in a slot's result, and in its post, including by `match`
//   on the returned object;
// - it may not occur in the precondition, in an argument, or negatively anywhere
//   (the expected failures below);
// - projections in a post must be `match`, not projectors or helper functions: those
//   take the table type as an ordinary argument, which is not strictly positive.
//
// A slot returns either a new value of the receiver's own class (`Same`) or an object
// of any class (`Other`). The table therefore never mentions itself, so it is an
// ordinary value, and dispatch is a terminating `fn`.

noeq type object_of (a:Type0) ([@@@strictly_positive] s: (i:Type0) -> (i -> a -> slprop) -> Type0) =
  | Obj : j:Type0 -> jw:(j -> a -> slprop) -> sl:s j jw -> v:j -> object_of a s

[@@expect_failure [3]]
noeq type in_pre (a:Type0) (i:Type0) (ow: i -> a -> slprop) = {
  bad_pre : x:i -> m:a -> stt unit (ow x m ** pure (forall (o: object_of a (in_pre a)). True)) (fun _ -> emp)
}

[@@expect_failure [3]]
noeq type in_arg = | InArg : (in_arg -> stt unit emp (fun _ -> emp)) -> in_arg

[@@expect_failure [3]]
noeq type neg_post (a:Type0) (i:Type0) (ow: i -> a -> slprop) = {
  bad_post : x:i -> m:a -> stt (object_of a (neg_post a)) (ow x m)
    (fun r -> match r with | Obj j jw _ v -> pure (forall (f: neg_post a j jw -> bool). True))
}

[@@expect_failure [3]]
noeq type by_projector (a:Type0) (i:Type0) (ow: i -> a -> slprop) = {
  bad_proj : x:i -> m:a -> stt (object_of a (by_projector a)) (ow x m) (fun r -> Obj?.jw r (Obj?.v r) m)
}

noeq type res (a:Type0) (i:Type0) (ow: i -> a -> slprop) (o:Type u#4) =
  | Same : i -> res a i ow o
  | Other : o -> res a i ow o

noeq type slots (a:Type0) (i:Type0) (ow: i -> a -> slprop) = {
  view : x:i -> m:a -> stt (res a i ow (object_of a (slots a))) (ow x m)
           (fun r -> match r with
                     | Same y -> ow y m
                     | Other o -> (match o with | Obj j jw _ v -> jw v m))
}

let obj a = object_of a (slots a)
let owns (#a:Type0) (o: obj a) (m:a) : slprop = match o with | Obj _ jw _ v -> jw v m

let res_owns (#a:Type0) (#i:Type0) (#ow: i -> a -> slprop) (r: res a i ow (obj a)) (m:a) : slprop =
  match r with | Same y -> ow y m | Other o -> owns o m

let rebuild (#a:Type0) (#i:Type0) (#ow: i -> a -> slprop) (tbl: slots a i ow) (r: res a i ow (obj a)) : obj a =
  match r with | Same y -> Obj i ow tbl y | Other o -> o

ghost fn rebuild_owns (#a:Type0) (#i:Type0) (#ow: i -> a -> slprop) (tbl: slots a i ow) (r: res a i ow (obj a)) (m:a)
  requires res_owns r m
  ensures owns (rebuild tbl r) m
{
  match r {
    Same y -> { unfold res_owns; rewrite (ow y m) as (owns (rebuild tbl r) m) }
    Other o -> { unfold res_owns; rewrite (owns o m) as (owns (rebuild tbl r) m) }
  }
}

(* Dispatch: an ordinary terminating fn *)
fn call (#a:Type0) (o: obj a) (m:a)
  requires owns o m
  returns r: obj a
  ensures owns r m
{
  match o {
    Obj i ow tbl x -> {
      rewrite (owns o m) as (ow x m);
      let r = tbl.view x m;
      rewrite (match r with
               | Same y -> ow y m
               | Other o -> (match o with | Obj j jw _ v -> jw v m))
           as (res_owns #a #i #ow r m);
      rebuild_owns tbl r m;
      rebuild tbl r
    }
  }
}

(* Dispatch again on the returned base object: still terminating *)
fn view_twice (#a:Type0) (o: obj a) (m:a)
  requires owns o m
  returns r: obj a
  ensures owns r m
{
  let o1 = call o m;
  call o1 m
}

(* A concrete class whose view returns its own class: the table is not recursive *)
let leaf_ow (x:unit) (m:int) : slprop = emp
fn leaf_view (x:unit) (m:int)
  requires leaf_ow x m
  returns r: res int unit leaf_ow (obj int)
  ensures (match r with
           | Same y -> leaf_ow y m
           | Other o -> (match o with | Obj j jw _ v -> jw v m))
{
  rewrite (leaf_ow x m) as (leaf_ow () m);
  let r : res int unit leaf_ow (obj int) = Same ();
  rewrite (leaf_ow () m) as (match r with
           | Same y -> leaf_ow y m
           | Other o -> (match o with | Obj j jw _ v -> jw v m));
  r
}
let leaf_tbl : slots int unit leaf_ow = { view = leaf_view }

(* A second class whose view returns a leaf (another class) *)
let wrap_ow (x:bool) (m:int) : slprop = emp
fn wrap_view (x:bool) (m:int)
  requires wrap_ow x m
  returns r: res int bool wrap_ow (obj int)
  ensures (match r with
           | Same y -> wrap_ow y m
           | Other o -> (match o with | Obj j jw _ v -> jw v m))
{
  rewrite (wrap_ow x m) as emp;
  let o : obj int = Obj unit leaf_ow leaf_tbl ();
  let r : res int bool wrap_ow (obj int) = Other o;
  rewrite emp as (match r with
           | Same y -> wrap_ow y m
           | Other o -> (match o with | Obj j jw _ v -> jw v m));
  r
}
let wrap_tbl : slots int bool wrap_ow = { view = wrap_view }

fn client ()
  requires emp
  ensures emp
{
  let o : obj int = Obj bool wrap_ow wrap_tbl true;
  rewrite emp as (owns o 0);
  let r = view_twice o 0;
  match r { Obj _ jw _ v -> { rewrite (owns r 0) as (jw v 0); drop_ (jw v 0) } }
}
