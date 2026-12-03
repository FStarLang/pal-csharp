module SpatialLease
#lang-pulse

open Pulse.Lib.Pervasives
module B = Pulse.Lib.Box
module L = Class_ASet__impl
module SC = SpatialCells

unfold let set_inv (o: L.class_ASet__impl) (m: L.class_ASet__impl__model) (p: perm) : slprop =
  L.class_ASet__impl__inv o #p m

let matches (m: L.class_ASet__impl__model) (c: Class_SCell.class_SCell__opt) (v: int) : prop =
  fst m == c /\ snd m == v

let rest (o: L.class_ASet__impl) (m: L.class_ASet__impl__model) (p: perm) : slprop =
  exists* (r: L.class_ASet__impl__raw).
    B.pts_to o #p r ** pure (m == Mktuple2 r.L.fld_cell (SC.value r.L.fld_state))

ghost fn open_set (o: L.class_ASet__impl) (m: L.class_ASet__impl__model)
    (c: Class_SCell.class_SCell__opt) (v: int) (p: perm)
  requires set_inv o m p ** pure (matches m c v)
  ensures SC.holds c v p ** rest o m p
{
  unfold (set_inv o m p);
  unfold (L.class_ASet__impl__inv o #p m);
  with r. assert (B.pts_to o #p r);
  rewrite (SC.holds r.L.fld_cell (SC.value r.L.fld_state) p) as (SC.holds c v p);
  fold (rest o m p);
}

ghost fn close_set (o: L.class_ASet__impl) (m: L.class_ASet__impl__model)
    (c: Class_SCell.class_SCell__opt) (v: int) (p: perm)
  requires SC.holds c v p ** rest o m p ** pure (matches m c v)
  ensures set_inv o m p
{
  unfold (rest o m p);
  with r. assert (B.pts_to o #p r);
  rewrite (SC.holds c v p) as (SC.holds r.L.fld_cell (SC.value r.L.fld_state) p);
  fold (L.class_ASet__impl__inv o #p m);
  fold (set_inv o m p);
}
