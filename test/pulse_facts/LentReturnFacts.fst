module LentReturnFacts
#lang-pulse

// M4. A method returns, at the base type, a window that owns its receiver, as
// `SortedSet<T>.GetViewBetween` returns a view onto `this`. The caller cannot name
// the window's class, so it gets the receiver back by a trade the method proves
// where the class is known:
//
//   exists* o. indexed x o m ** (forall* m'. indexed x o m' @==> owner (rel m'))
//
// The erased implementation witness `o` scopes over both conjuncts, because
// `mkdyn` is not injective. The trade is ghost and used at most once. It needs no
// assumption, cast or exact-type annotation. The caller applies it at whatever
// model the window has reached through ordinary dispatch.

open Pulse
open Pulse.Lib.Trade
module B = Pulse.Lib.Box
module D = FStar.Dyn
module T = Pulse.Lib.Trade
module G = GenericDispatchFacts
module W = GenericBorrowedDispatchFacts

// What the caller of `view` holds: the window at base type, and the way back.
let lent (#a #b:Type0) (x:G.reference a b) (o:erased (G.object a b))
  (source:B.box (b & a)) (m:a & b) : slprop =
  W.indexed x o 1.0R m **
  (forall* (m':a & b). W.indexed x o 1.0R m' @==> B.pts_to source (snd m', fst m'))

// The window owns `source`; the class is known here, and nowhere after.
fn view (a b:Type0) (source:B.box (b & a)) (#m:erased (a & b))
  requires B.pts_to source (snd (reveal m), fst (reveal m))
  returns x:G.reference a b
  ensures exists* o. lent x o source m
{
  let cache = B.alloc (None #a);
  let w : W.window a b = { source; cache };
  rewrite (B.pts_to source (snd (reveal m), fst (reveal m))) as
    (B.pts_to w.source (snd (reveal m), fst (reveal m)));
  rewrite (B.pts_to cache (None #a)) as (B.pts_to w.cache (None #a));
  fold (W.owns w 1.0R m);
  let o : G.object a b = { G.table = W.table a b; value = w };
  rewrite (W.owns w 1.0R m) as (G.at o 1.0R m);
  let x = W.pack a b o;
  intro (forall* (m':a & b). W.indexed x (hide o) 1.0R m' @==> B.pts_to source (snd m', fst m'))
    #(pure (w.source == source))
    fn _ m' {
      unfold (W.indexed x (hide o) 1.0R m');
      rewrite (G.at (hide o) 1.0R m') as (W.owns w 1.0R m');
      unfold (W.owns w 1.0R m');
      rewrite (B.pts_to w.source (snd m', fst m')) as (B.pts_to source (snd m', fst m'));
      // The window's cache cell is unreachable once the lend ends; a GC reclaims it.
      drop_ (exists* c. B.pts_to w.cache c);
    };
  fold (lent x (hide o) source m);
  x
}

// A client that receives the window at base type, updates it through dispatch,
// and gets the owner back at the model the window reached.
fn client (a b:Type0) (source:B.box (b & a)) (value:a) (#m:erased (a & b))
  requires B.pts_to source (snd (reveal m), fst (reveal m))
  returns previous:a
  ensures B.pts_to source (snd (reveal m), value) ** pure (previous == fst (reveal m))
{
  let x = view a b source;
  with o. unfold (lent x o source m);
  let previous = W.client a b x value;
  elim_forall #_ #(fun (m':a & b) -> W.indexed x o 1.0R m' @==> B.pts_to source (snd m', fst m'))
    (value, snd (reveal m));
  T.elim_trade _ _;
  previous
}

// Negative: while the window is live the owner is not available.
[@@expect_failure]
fn use_while_lent (a b:Type0) (source:B.box (b & a)) (#m:erased (a & b))
  requires B.pts_to source (snd (reveal m), fst (reveal m))
  ensures emp
{
  let x = view a b source;
  let _ = B.op_Bang source;
  admit ()
}

// Negative: the trade gives the owner back at the window's model, not at the
// model it was lent at.
[@@expect_failure]
fn restore_at_old_model (a b:Type0) (source:B.box (b & a)) (value:a) (#m:erased (a & b))
  requires B.pts_to source (snd (reveal m), fst (reveal m))
  requires pure (~(value == fst (reveal m)))
  ensures B.pts_to source (snd (reveal m), fst (reveal m))
{
  let x = view a b source;
  with o. unfold (lent x o source m);
  let _ = W.client a b x value;
  elim_forall #_ #(fun (m':a & b) -> W.indexed x o 1.0R m' @==> B.pts_to source (snd m', fst m'))
    (reveal m);
  T.elim_trade _ _;
}

// Negative: the trade is used once; a second restore has nothing to give.
[@@expect_failure]
fn restore_twice (a b:Type0) (source:B.box (b & a)) (#m:erased (a & b))
  requires B.pts_to source (snd (reveal m), fst (reveal m))
  ensures B.pts_to source (snd (reveal m), fst (reveal m)) ** B.pts_to source (snd (reveal m), fst (reveal m))
{
  let x = view a b source;
  with o. unfold (lent x o source m);
  elim_forall #_ #(fun (m':a & b) -> W.indexed x o 1.0R m' @==> B.pts_to source (snd m', fst m'))
    (reveal m);
  T.elim_trade _ _;
  elim_forall #_ #(fun (m':a & b) -> W.indexed x o 1.0R m' @==> B.pts_to source (snd m', fst m'))
    (reveal m);
  T.elim_trade _ _;
}
