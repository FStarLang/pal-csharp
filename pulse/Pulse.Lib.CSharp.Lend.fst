module Pulse.Lib.CSharp.Lend
#lang-pulse

// R9.24/R9.25. Giving back what a window was lent. A window's trade is quantified over
// the model the window is given back at; several windows may be live at once (a view of
// a view), so the one being ended is named by its own resource, `p`, and the trade is
// found by that, not by its position in the context.

open Pulse.Lib.Pervasives
module T = Pulse.Lib.Trade

ghost fn give_back (#a: Type0) (p: a -> slprop) (#q: a -> slprop) (x: a)
  requires p x ** (forall* (y: a). T.trade (p y) (q y))
  ensures  q x
{
  Pulse.Lib.Forall.elim_forall #a #(fun y -> T.trade (p y) (q y)) x;
  T.elim_trade (p x) (q x);
}
