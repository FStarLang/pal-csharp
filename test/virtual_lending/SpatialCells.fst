module SpatialCells
#lang-pulse

open Pulse.Lib.Pervasives
module B = Pulse.Lib.Box
module C = Class_SCell
module I = FStar.Int32
module F = Pulse.Lib.CSharp.Ownership

let state = int
let make (v: I.t) : state = I.v v
let value (s: state) : int = s

unfold let fresh (c: C.class_SCell) (v: int) : slprop =
  exists* (x: I.t). B.pts_to c { C.fld_value = x } ** pure (I.v x == v)

let holds (c: C.class_SCell__opt) (v: int) (p: perm) : slprop =
  if B.is_null c then pure (v == 0)
  else exists* (x: I.t). B.pts_to c #p { C.fld_value = x } ** pure (I.v x == v)

unfold let opened (c: C.class_SCell) (v: int) (p: perm) : slprop =
  exists* (x: I.t). B.pts_to c #p { C.fld_value = x } ** pure (I.v x == v)

ghost fn empty (p: perm)
  requires emp
  ensures holds B.null 0 p
{
  rewrite (pure (0 == 0)) as (holds B.null 0 p);
}

ghost fn close_fresh (c: C.class_SCell) (v: I.t)
  requires fresh c (I.v v)
  ensures holds c (I.v v) 1.0R
{
  B.pts_to_not_null c;
  rewrite (opened c (I.v v) 1.0R) as (holds c (I.v v) 1.0R);
}

ghost fn null_value (c: C.class_SCell__opt) (v: int) (p: perm)
  requires holds c v p ** pure (c == B.null)
  ensures holds c v p ** pure (v == 0)
{
  rewrite (holds c v p) as (pure (v == 0));
  rewrite (pure (v == 0)) as (holds c v p);
}

ghost fn open_cell (c: C.class_SCell) (v: int) (p: perm)
  requires holds c v p
  ensures opened c v p
{
  rewrite (holds c v p) as (opened c v p);
}

ghost fn close_cell (c: C.class_SCell) (v: int) (p: perm)
  requires opened c v p
  ensures holds c v p
{
  B.pts_to_not_null c;
  rewrite (opened c v p) as (holds c v p);
}

ghost fn release (c: C.class_SCell__opt) (v: int)
  requires holds c v 1.0R
  ensures emp
{
  drop_ (holds c v 1.0R);
}

ghost fn share (c: C.class_SCell__opt) (v: int) (p: perm) ()
  requires holds c v p
  ensures holds c v (p /. 2.0R) ** holds c v (p /. 2.0R)
{
  if (B.is_null c) {
    rewrite (holds c v p) as (pure (v == 0));
    rewrite (pure (v == 0)) as (holds c v (p /. 2.0R));
    rewrite (pure (v == 0)) as (holds c v (p /. 2.0R));
  } else {
    rewrite (holds c v p) as (opened c v p);
    B.share c;
    B.pts_to_not_null c;
    rewrite (opened c v (p /. 2.0R)) as (holds c v (p /. 2.0R));
    rewrite (opened c v (p /. 2.0R)) as (holds c v (p /. 2.0R));
  }
}

ghost fn gather (c: C.class_SCell__opt) (v: int) (p q: perm) ()
  requires holds c v p ** holds c v q
  ensures holds c v (p +. q)
{
  if (B.is_null c) {
    rewrite (holds c v p) as (pure (v == 0));
    rewrite (holds c v q) as (pure (v == 0));
    rewrite (pure (v == 0)) as (holds c v (p +. q));
  } else {
    rewrite (holds c v p) as (opened c v p);
    rewrite (holds c v q) as (opened c v q);
    B.gather c;
    B.pts_to_not_null c;
    rewrite (opened c v (p +. q)) as (holds c v (p +. q));
  }
}

instance fractional_holds (c: C.class_SCell__opt) (v: int)
  : F.fractional (fun p -> holds c v p) =
  F.Mkfractional #(fun p -> holds c v p)
    (fun p () -> share c v p ())
    (fun p q () -> gather c v p q ())
