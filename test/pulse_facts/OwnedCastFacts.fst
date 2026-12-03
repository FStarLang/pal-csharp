module OwnedCastFacts

/// Can a runtime type test be total if it demands ownership of what it tests? No
/// (doc/divergence-plan.md, "Ownership does not make the type test total").
///
/// The candidate `owned_cast` takes the tested object's ownership at its root type and,
/// on success, hands it back at the recovered class. A knot still closes. `K` holds a `D`
/// whose slot is `self_apply`. `self_apply` casts its argument to `K`, splits `K` in half,
/// and calls the slot found in `K`'s field on that field, with the other half of `K`.
/// Fractions halve forever and never run out, so `knot` is a terminating `fn` whose run
/// never returns. `OwnedCastFull.fst` is the same with full ownership demanded.
#lang-pulse
open Pulse
module B = Pulse.Lib.Box
module Dn = FStar.Dyn

noeq type desc = { t: Type0; inv: t -> perm -> slprop }

let owns_obj (o: Dn.dyn) (q: perm) : slprop =
  exists* (d: desc) (x: d.t). pure (o == Dn.mkdyn #d.t x) ** d.inv x q

/// The candidate primitive: a type test that requires and passes on ownership.
assume
val owned_cast (target: desc) (o: Dn.dyn) (q: perm)
  : stt (option target.t) (owns_obj o q)
      (fun r -> match r with
        | Some y -> target.inv y q ** pure (o == Dn.mkdyn #target.t y)
        | None -> owns_obj o q)

/// A virtual method's slot: it needs its receiver's ownership and its argument's.
let fn_t = (this: Dn.dyn) -> (p: perm) -> (o: Dn.dyn) -> (q: perm) ->
  stt unit (owns_obj this p ** owns_obj o q) (fun _ -> emp)

let d_inv (d: B.box fn_t) (p: perm) : slprop = exists* f. B.pts_to d #p f
let d_desc : desc = { t = B.box fn_t; inv = d_inv }

let k_inv (k: B.box (B.box fn_t)) (p: perm) : slprop =
  exists* dd. B.pts_to k #p dd ** d_inv dd p
let k_desc : desc = { t = B.box (B.box fn_t); inv = k_inv }

ghost fn fold_owns (d: desc) (x: d.t) (q: perm)
  requires d.inv x q
  ensures owns_obj (Dn.mkdyn #d.t x) q
{ fold (owns_obj (Dn.mkdyn #d.t x) q) }

/// Casts its argument to `K`, splits `K` in half, and calls the slot stored in `K`'s
/// field, on that field, with the other half of `K`. Total, and no recursion in sight.
fn self_apply (this: Dn.dyn) (p: perm) (o: Dn.dyn) (q: perm)
  requires owns_obj this p ** owns_obj o q
  ensures emp
{
  drop_ (owns_obj this p);
  let r = owned_cast k_desc o q;
  match r {
    None -> { drop_ (owns_obj o q) }
    Some k -> {
      rewrite (k_desc.inv k q) as (k_inv k q);
      unfold (k_inv k q);
      with dd. assert (B.pts_to k #q dd);
      unfold (d_inv dd q);
      let dd' = B.op_Bang k;
      let f = B.op_Bang dd';
      B.share dd';
      B.share k;
      fold (d_inv dd' (q /. 2.0R));
      fold (d_inv dd' (q /. 2.0R));
      fold (k_inv k (q /. 2.0R));
      drop_ (B.pts_to k #(q /. 2.0R) dd');
      rewrite (d_inv dd' (q /. 2.0R)) as (d_desc.inv dd' (q /. 2.0R));
      fold_owns d_desc dd' (q /. 2.0R);
      rewrite (k_inv k (q /. 2.0R)) as (k_desc.inv k (q /. 2.0R));
      fold_owns k_desc k (q /. 2.0R);
      rewrite (owns_obj (Dn.mkdyn #k_desc.t k) (q /. 2.0R)) as (owns_obj o (q /. 2.0R));
      f (Dn.mkdyn #d_desc.t dd') (q /. 2.0R) o (q /. 2.0R)
    }
  }
}

/// Typed as terminating; it never returns, because the slot it reaches is itself.
fn knot (_: unit)
  requires emp
  ensures emp
{
  let dd = B.alloc #fn_t self_apply;
  B.share dd;
  let k = B.alloc dd;
  fold (d_inv dd 0.5R);
  fold (d_inv dd 0.5R);
  rewrite (d_inv dd 0.5R) as (d_desc.inv dd 0.5R);
  fold_owns d_desc dd 0.5R;
  B.share k;
  drop_ (B.pts_to k #0.5R dd);
  fold (k_inv k 0.5R);
  rewrite (k_inv k 0.5R) as (k_desc.inv k 0.5R);
  fold_owns k_desc k 0.5R;
  self_apply (Dn.mkdyn #d_desc.t dd) 0.5R (Dn.mkdyn #k_desc.t k) 0.5R
}
