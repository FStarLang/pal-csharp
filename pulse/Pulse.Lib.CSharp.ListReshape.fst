module Pulse.Lib.CSharp.ListReshape
#lang-pulse

/// `reshape`: restate what a list-valued resource holds, as an equal list.
///
/// A method whose last writes leave a resource `p` holding `((c @ a) @ b)` often has a
/// contract that says `p` holds `c @ (a @ b)`, or `c @ f (x @ y)` where the writes were
/// `f x` then `f y`. The ghost statement that bridges the two is a `rewrite` plus the proof
/// that the lists are equal. `reshape` is that statement for any predicate over a list:
/// it proves the equality with `Pulse.Lib.CSharp.ListCanon.canon`, so no lemma about the
/// particular lists has to be written.
///
/// `names` are the laws and definitions `canon` is given. `target` is the content the
/// resource should hold; the current content `c` is bound by matching `p`, as for any
/// ghost function with an implicit argument. A wrong `target` is rejected.

open Pulse
module TE = FStar.Tactics.Effect
module LC = Pulse.Lib.CSharp.ListCanon

ghost fn reshape (#a: Type0) (p: list a -> slprop) (names: list string) (target: list a)
    (#c: list a)
  requires p c ** pure (TE.with_tactic (fun () -> LC.canon names) (c == target))
  ensures p target
{
  rewrite (p c) as (p target);
}
