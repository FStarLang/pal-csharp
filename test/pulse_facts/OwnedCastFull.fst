module OwnedCastFull

/// `OwnedCastFacts.fst` with the cast demanding full ownership. The knot still closes:
/// code read out of an owned object is a duplicable value. `self_apply` reads the slot out
/// of `K`'s field, closes `K` again whole, and calls the slot on a fresh, wholly owned
/// receiver that holds the same code. Ownership of the tested object constrains data, not
/// the code reachable from it.
#lang-pulse
open Pulse
module B = Pulse.Lib.Box
module Dn = FStar.Dyn

noeq type desc = { t: Type0; inv: t -> perm -> slprop }

let owns_obj (o: Dn.dyn) (q: perm) : slprop =
  exists* (d: desc) (x: d.t). pure (o == Dn.mkdyn #d.t x) ** d.inv x q

/// The candidate primitive, now demanding full ownership of what it tests.
assume
val owned_cast (target: desc) (o: Dn.dyn)
  : stt (option target.t) (owns_obj o 1.0R)
      (fun r -> match r with
        | Some y -> target.inv y 1.0R ** pure (o == Dn.mkdyn #target.t y)
        | None -> owns_obj o 1.0R)

let fn_t = (this: Dn.dyn) -> (o: Dn.dyn) ->
  stt unit (owns_obj this 1.0R ** owns_obj o 1.0R) (fun _ -> emp)

let d_inv (d: B.box fn_t) (p: perm) : slprop = exists* f. B.pts_to d #p f
let d_desc : desc = { t = B.box fn_t; inv = d_inv }

let k_inv (k: B.box (B.box fn_t)) (p: perm) : slprop =
  exists* dd. B.pts_to k #p dd ** d_inv dd p
let k_desc : desc = { t = B.box (B.box fn_t); inv = k_inv }

ghost fn fold_owns (d: desc) (x: d.t) (q: perm)
  requires d.inv x q
  ensures owns_obj (Dn.mkdyn #d.t x) q
{ fold (owns_obj (Dn.mkdyn #d.t x) q) }

/// Reads the slot out of `K`'s field, closes `K` again whole, and calls the slot on a
/// fresh, wholly owned receiver holding the same code.
fn self_apply (this: Dn.dyn) (o: Dn.dyn)
  requires owns_obj this 1.0R ** owns_obj o 1.0R
  ensures emp
{
  drop_ (owns_obj this 1.0R);
  let r = owned_cast k_desc o;
  match r {
    None -> { drop_ (owns_obj o 1.0R) }
    Some k -> {
      rewrite (k_desc.inv k 1.0R) as (k_inv k 1.0R);
      unfold (k_inv k 1.0R);
      with dd. assert (B.pts_to k dd);
      unfold (d_inv dd 1.0R);
      let dd' = B.op_Bang k;
      let f = B.op_Bang dd';
      fold (d_inv dd' 1.0R);
      fold (k_inv k 1.0R);
      rewrite (k_inv k 1.0R) as (k_desc.inv k 1.0R);
      fold_owns k_desc k 1.0R;
      rewrite (owns_obj (Dn.mkdyn #k_desc.t k) 1.0R) as (owns_obj o 1.0R);
      let fresh = B.alloc #fn_t f;
      fold (d_inv fresh 1.0R);
      rewrite (d_inv fresh 1.0R) as (d_desc.inv fresh 1.0R);
      fold_owns d_desc fresh 1.0R;
      f (Dn.mkdyn #d_desc.t fresh) o
    }
  }
}

fn knot (_: unit)
  requires emp
  ensures emp
{
  let dd = B.alloc #fn_t self_apply;
  let k = B.alloc dd;
  fold (d_inv dd 1.0R);
  fold (k_inv k 1.0R);
  rewrite (k_inv k 1.0R) as (k_desc.inv k 1.0R);
  fold_owns k_desc k 1.0R;
  let r = B.alloc #fn_t self_apply;
  fold (d_inv r 1.0R);
  rewrite (d_inv r 1.0R) as (d_desc.inv r 1.0R);
  fold_owns d_desc r 1.0R;
  self_apply (Dn.mkdyn #d_desc.t r) (Dn.mkdyn #k_desc.t k)
}
