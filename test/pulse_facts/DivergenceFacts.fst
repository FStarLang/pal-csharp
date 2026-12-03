module DivergenceFacts

/// Why a runtime type test belongs in `stt_div`, and how Palcs code with and without
/// divergence composes (doc/divergence-plan.md, D0).
///
/// Section 1 is the gap R9.22 had before D3, kept as the reason for it. The section
/// restates the old axiom locally: `try_recover` in `stt`, which claims the test terminates.
/// It does, but it needs no witness at the recovered type, so it rebuilds Landin's knot
/// through the heap. `knot_today` is a terminating `fn` whose run never returns: the CLR
/// test succeeds every time. The logic stays consistent (the axiom is inhabited by an
/// always-`None` computation); what fails is the claim that `stt` code terminates, which
/// becomes a real claim once `stt` is made total. R9.22 is now in `stt_div`.
///
/// Section 2 is the discipline. Stated in `stt_div`, the test costs nothing in the logic,
/// since a computation that never returns inhabits it. The knot is still expressible, but
/// only as `divergent fn`. Divergent code calls total code freely; DivergenceControl.fst is
/// the converse, rejected. Nothing here relies on `stt` and `stt_div` sharing a
/// representation, so it carries over unchanged to a Pulse whose `stt` is total.

#lang-pulse
open Pulse
module B = Pulse.Lib.Box
module Dn = FStar.Dyn

let packed = (b: Type0 & b)
let owns (r: B.box Dn.dyn) : slprop =
  exists* (bx: packed). B.pts_to r (Dn.mkdyn #(dfst bx) (dsnd bx))


// =================================================================================
// 1. The gap: R9.22 as stated before D3, in stt
// =================================================================================

assume
val try_recover_stt (#a #b: Type0) (#x: erased b) (d: Dn.dyn { d == Dn.mkdyn (reveal x) })
  : stt (option a) emp (fun r -> pure (match r with
      | Some y -> a == b /\ y === reveal x
      | None -> True))

let g_t = (r: B.box Dn.dyn) -> stt unit (owns r) (fun _ -> owns r)

/// Reads a function out of the cell, type-tests it back to its own type, and calls it on
/// the same cell.
fn self_apply_today (r: B.box Dn.dyn)
  requires owns r
  ensures owns r
{
  unfold owns r;
  with bx. _;
  let d : Dn.dyn = B.op_Bang r;
  fold owns r;
  let o = try_recover_stt #g_t #(dfst bx) #(hide (dsnd bx)) d;
  match o {
    Some h -> { h r }
    None -> { () }
  }
}

let pk_today : packed = (| g_t, self_apply_today |)

/// Typed as terminating; on the CLR it never returns.
fn knot_today (_: unit)
  requires emp
  ensures emp
{
  let r = B.alloc #Dn.dyn (Dn.mkdyn #g_t self_apply_today);
  rewrite (B.pts_to r (Dn.mkdyn #g_t self_apply_today))
       as (B.pts_to r (Dn.mkdyn #(dfst pk_today) (dsnd pk_today)));
  fold owns r;
  self_apply_today r;
  unfold owns r;
  B.free r
}


/// The restricted form Palcs emits, a type test at a refinement of `unit`, is no safer:
/// together with R9.13's `recover` it rebuilds the same knot.
assume
val recover (#a: Type0) (#x: erased a) (d: Dn.dyn { d == Dn.mkdyn (reveal x) })
  : stt a emp (fun y -> pure (y == reveal x))

let as_g (bx: packed { dfst bx == g_t }) : g_t = coerce_eq () (dsnd bx)

fn self_apply_oracle (r: B.box Dn.dyn)
  requires owns r
  ensures owns r
{
  unfold owns r;
  with bx. _;
  let d : Dn.dyn = B.op_Bang r;
  fold owns r;
  let k = try_recover_stt #(u: unit { dfst bx == g_t }) #unit #(hide ()) (Dn.mkdyn ());
  match k {
    Some u -> {
      let h = recover #g_t #(hide (as_g bx)) d;
      h r
    }
    None -> { () }
  }
}


// =================================================================================
// 2. The discipline: the type test in stt_div
// =================================================================================

let tr_post (#a #b: Type0) (x: b) (r: option a) : prop =
  match r with
  | Some y -> a == b /\ y === x
  | None -> True

/// The runtime type test, in stt_div.
assume
val try_recover (#a #b: Type0) (#x: erased b) (d: Dn.dyn { d == Dn.mkdyn (reveal x) })
  : stt_div (option a) emp (fun r -> pure (tr_post (reveal x) r))

/// It costs nothing in the logic: a computation that never returns inhabits it.
divergent fn rec hang (#a: Type0) (#q: a -> slprop) (_: unit)
  requires emp
  returns r: a
  ensures q r
{ hang #a #q () }

divergent fn try_recover_never (#a #b: Type0) (#x: erased b) (d: Dn.dyn { d == Dn.mkdyn (reveal x) })
  requires emp
  returns r: option a
  ensures pure (tr_post (reveal x) r)
{ hang #(option a) #(fun r -> pure (tr_post (reveal x) r)) () }

/// The knot of DynKnot.fst, now legitimately divergent.
let f_t = (r: B.box Dn.dyn) -> stt_div unit (owns r) (fun _ -> owns r)

divergent fn self_apply (r: B.box Dn.dyn)
  requires owns r
  ensures owns r
{
  unfold owns r;
  with bx. _;
  let d : Dn.dyn = B.op_Bang r;
  fold owns r;
  let o = try_recover #f_t #(dfst bx) #(hide (dsnd bx)) d;
  match o {
    Some h -> { h r }
    None -> { () }
  }
}

/// A total helper that a divergent function may call.
fn total_step (r: B.box Dn.dyn)
  requires owns r
  ensures owns r
{ () }

divergent fn caller (r: B.box Dn.dyn)
  requires owns r
  ensures owns r
{
  total_step r;
  self_apply r
}
