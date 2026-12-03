module GenericIteratorDispatchFacts
#lang-pulse

open Pulse
module B = Pulse.Lib.Box
module I32 = FStar.Int32
module G = GenericDispatchFacts
module W = GenericBorrowedDispatchFacts

type position = p:nat{p <= 2}
let step (p:position) : position = if p = 0 then 1 else 2

noeq type iterator (a b i:Type0) (owns:i -> perm -> (a & b) -> slprop) = {
  cursor:Type0;
  held:i -> cursor -> (a & b) -> position -> slprop;
  start:(x:i -> #m:erased (a & b) ->
    stt cursor (owns x 1.0R m) (fun h -> held x h m 0));
  next:(x:i -> h:cursor -> #m:erased (a & b) -> #p:erased position ->
    stt bool (held x h m p)
      (fun result -> held x h m (step p) ** pure (result == (reveal p == 0))));
  current:(x:i -> h:cursor -> #m:erased (a & b) ->
    stt a (held x h m 1)
      (fun result -> held x h m 1 ** pure (result == fst (reveal m))));
  release:(x:i -> h:cursor -> #m:erased (a & b) -> #p:erased position ->
    stt unit (held x h m p) (fun _ -> owns x 1.0R m));
}

let held (#a #b:Type0) (v:G.slots a b) (x:v.impl)
  (h:B.box (v.impl & I32.t)) (m:a & b) (p:position) : slprop =
  exists* seen. B.pts_to h (x, seen) ** v.owns x 1.0R m **
    pure (I32.v seen == p)

fn start (a b:Type0) (v:G.slots a b) (x:v.impl) (#m:erased (a & b))
  requires v.owns x 1.0R m
  returns h:B.box (v.impl & I32.t)
  ensures held v x h m 0
{
  let h = B.alloc (x, 0l);
  fold (held v x h m 0);
  h
}

fn next (a b:Type0) (v:G.slots a b) (x:v.impl)
  (h:B.box (v.impl & I32.t)) (#m:erased (a & b)) (#p:erased position)
  requires held v x h m p
  returns result:bool
  ensures held v x h m (step p) ** pure (result == (reveal p == 0))
{
  unfold (held v x h m p);
  let state = B.op_Bang h;
  if (I32.eq (snd state) 0l) {
    B.op_Colon_Equals h (x, 1l);
    fold (held v x h m (step p));
    true
  } else {
    B.op_Colon_Equals h (x, 2l);
    fold (held v x h m (step p));
    false
  }
}

fn current (a b:Type0) (v:G.slots a b) (x:v.impl)
  (h:B.box (v.impl & I32.t)) (#m:erased (a & b))
  preserves held v x h m 1
  returns result:a
  ensures pure (result == fst (reveal m))
{
  unfold (held v x h m 1);
  let read = v.read;
  let result = read x #m;
  fold (held v x h m 1);
  result
}

fn release (a b:Type0) (v:G.slots a b) (x:v.impl)
  (h:B.box (v.impl & I32.t)) (#m:erased (a & b)) (#p:erased position)
  requires held v x h m p
  ensures v.owns x 1.0R m
{
  unfold (held v x h m p);
  B.free h;
}

let enumeration (a b:Type0) (v:G.slots a b) : iterator a b v.impl v.owns = {
  cursor = B.box (v.impl & I32.t);
  held = held v;
  start = (fun x #m -> start a b v x #m);
  next = (fun x h #m #p -> next a b v x h #m #p);
  current = (fun x h #m -> current a b v x h #m);
  release = (fun x h #m #p -> release a b v x h #m #p);
}

noeq type table (a b:Type0) = {
  core:G.slots a b;
  enumerate:iterator a b core.impl core.owns;
}

let ordinary (a b:Type0) : table a b =
  { core = G.cell_table a b; enumerate = enumeration a b (G.cell_table a b) }

let borrowed (a b:Type0) : table a b =
  { core = W.table a b; enumerate = enumeration a b (W.table a b) }

// Neither the cursor representation nor the source implementation is known here.
fn client (a b:Type0) (v:table a b) (x:v.core.impl) (#m:erased (a & b))
  preserves v.core.owns x 1.0R m
  returns result:a
  ensures pure (result == fst (reveal m))
{
  let factory = v.enumerate.start;
  let advance = v.enumerate.next;
  let current = v.enumerate.current;
  let release = v.enumerate.release;
  let h = factory x;
  let first = advance x h;
  assert (pure first);
  let result = current x h;
  let exhausted = advance x h;
  assert (pure (~exhausted));
  release x h;
  result
}

fn partial_client (a b:Type0) (v:table a b) (x:v.core.impl) (#m:erased (a & b))
  preserves v.core.owns x 1.0R m
{
  let factory = v.enumerate.start;
  let release = v.enumerate.release;
  let h = factory x;
  release x h;
}

fn ordinary_client (a b:Type0) (source:B.box (a & b)) (#m:erased (a & b))
  preserves B.pts_to source m
  returns result:a
  ensures pure (result == fst (reveal m))
{
  let v = ordinary a b;
  rewrite (B.pts_to source m) as (v.core.owns source 1.0R m);
  let result = client a b v source #m;
  rewrite (v.core.owns source 1.0R m) as (B.pts_to source m);
  result
}

fn borrowed_client (a b:Type0) (source:W.window a b) (#m:erased (a & b))
  preserves W.owns source 1.0R m
  returns result:a
  ensures pure (result == fst (reveal m))
{
  let v = borrowed a b;
  rewrite (W.owns source 1.0R m) as (v.core.owns source 1.0R m);
  let result = client a b v source #m;
  rewrite (v.core.owns source 1.0R m) as (W.owns source 1.0R m);
  result
}

[@@expect_failure [228]]
fn current_before_move (a b:Type0) (v:table a b) (x:v.core.impl)
  (#m:erased (a & b))
  requires v.core.owns x 1.0R m
  returns result:a
  ensures v.core.owns x 1.0R m
{
  let factory = v.enumerate.start;
  let current = v.enumerate.current;
  let release = v.enumerate.release;
  let h = factory x;
  let result = current x h;
  release x h;
  result
}

[@@expect_failure [228]]
fn source_is_not_duplicated (a b:Type0) (v:table a b) (x:v.core.impl)
  (#m:erased (a & b))
  requires v.core.owns x 1.0R m
  ensures v.core.owns x 1.0R m
{
  let factory = v.enumerate.start;
  let release = v.enumerate.release;
  let first = factory x;
  let second = factory x;
  release x first;
  release x second;
}
