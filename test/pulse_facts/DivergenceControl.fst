module DivergenceControl

/// The converse of DivergenceFacts.fst section 2, and expected to be REJECTED: a total
/// `fn` cannot perform a type test stated in `stt_div` ("Cannot compose computations in
/// this divergent block"). The Makefile checks the rejection.
#lang-pulse
open Pulse
module Dn = FStar.Dyn

assume
val try_recover (#a #b: Type0) (#x: erased b) (d: Dn.dyn { d == Dn.mkdyn (reveal x) })
  : stt_div (option a) emp (fun r -> pure (match r with Some y -> a == b /\ y === reveal x | None -> True))

/// Control: a total fn may not perform the type test.
fn total_uses_test (d: Dn.dyn { d == Dn.mkdyn () })
  requires emp
  ensures emp
{
  let o = try_recover #unit #unit #(hide ()) d;
  ()
}
