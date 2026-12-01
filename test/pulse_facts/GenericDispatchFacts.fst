module GenericDispatchFacts
#lang-pulse

open Pulse
module B = Pulse.Lib.Box
module A = Pulse.Lib.CSharp.Array
module D = FStar.Dyn
module Runtime = Pulse.Lib.CSharp.Assumptions
module Seq = FStar.Seq

let copied (#a:Type0) (contents:Seq.seq a) (value:a) : Seq.seq a =
  if Seq.length contents = 1 then Seq.upd contents 0 value else contents

// Parameterized contracts, not concrete representation types, determine slots.
noeq type slots (a b: Type0) = {
  impl: Type0;
  owns: impl -> perm -> (a & b) -> slprop;
  read: (x:impl -> #m:erased (a & b) ->
    stt a (owns x 1.0R m)
      (fun result -> owns x 1.0R m ** pure (result == fst (reveal m))));
  replace: (x:impl -> value:a -> #m:erased (a & b) ->
    stt a (owns x 1.0R m)
      (fun result -> owns x 1.0R (value, snd (reveal m)) **
        pure (result == fst (reveal m))));
  copy: (x:impl -> target:A.array a -> #m:erased (a & b) ->
    #contents:erased (Seq.seq a) ->
    stt unit (owns x 1.0R m ** A.pts_to target contents **
      pure (Seq.length contents == 1))
      (fun _ -> owns x 1.0R m **
        A.pts_to target (copied contents (fst (reveal m)))));
  clone: (x:impl -> #m:erased (a & b) ->
    stt (B.box a) (owns x 1.0R m)
      (fun result -> owns x 1.0R m ** B.pts_to result (fst (reveal m))));
}

noeq type object (a b:Type0) = { table:slots a b; value:table.impl }

let reference (a b:Type0) : Type0 = D.dyn
let at (#a #b:Type0) (o:object a b) (p:perm) (m:a & b) : slprop =
  o.table.owns o.value p m
let owns (#a #b:Type0) (x:reference a b) (p:perm) (m:a & b) : slprop =
  exists* (o:object a b). pure (x == D.mkdyn o) ** at o p m

fn pack (a b:Type0) (o:object a b) (#m:erased (a & b))
  requires at o 1.0R m
  returns x:reference a b
  ensures owns x 1.0R m
{
  let x = D.mkdyn o;
  fold (owns x 1.0R m);
  x
}

fn read (a b:Type0) (x:reference a b) (#m:erased (a & b))
  preserves owns x 1.0R m
  returns result:a
  ensures pure (result == fst (reveal m))
{
  unfold (owns x 1.0R m);
  with o. assert (at o 1.0R m);
  let actual = Runtime.recover #(object a b) #o x;
  rewrite (at o 1.0R m) as (at actual 1.0R m);
  unfold (at actual 1.0R m);
  let operation = actual.table.read;
  let result = operation actual.value #m;
  fold (at actual 1.0R m);
  rewrite (at actual 1.0R m) as (at o 1.0R m);
  fold (owns x 1.0R m);
  result
}

fn replace (a b:Type0) (x:reference a b) (value:a) (#m:erased (a & b))
  requires owns x 1.0R m
  returns result:a
  ensures owns x 1.0R (value, snd (reveal m)) ** pure (result == fst (reveal m))
{
  unfold (owns x 1.0R m);
  with o. assert (at o 1.0R m);
  let actual = Runtime.recover #(object a b) #o x;
  rewrite (at o 1.0R m) as (at actual 1.0R m);
  unfold (at actual 1.0R m);
  let operation = actual.table.replace;
  let result = operation actual.value value #m;
  fold (at actual 1.0R (value, snd (reveal m)));
  rewrite (at actual 1.0R (value, snd (reveal m))) as
    (at o 1.0R (value, snd (reveal m)));
  fold (owns x 1.0R (value, snd (reveal m)));
  result
}

fn copy (a b:Type0) (x:reference a b) (target:A.array a)
  (#m:erased (a & b)) (#contents:erased (Seq.seq a))
  requires owns x 1.0R m ** A.pts_to target contents **
    pure (Seq.length contents == 1)
  ensures owns x 1.0R m ** A.pts_to target (copied contents (fst (reveal m)))
{
  unfold (owns x 1.0R m);
  with o. assert (at o 1.0R m);
  let actual = Runtime.recover #(object a b) #o x;
  rewrite (at o 1.0R m) as (at actual 1.0R m);
  unfold (at actual 1.0R m);
  let operation = actual.table.copy;
  operation actual.value target #m #contents;
  fold (at actual 1.0R m);
  rewrite (at actual 1.0R m) as (at o 1.0R m);
  fold (owns x 1.0R m);
}

fn clone (a b:Type0) (x:reference a b) (#m:erased (a & b))
  preserves owns x 1.0R m
  returns result:B.box a
  ensures B.pts_to result (fst (reveal m))
{
  unfold (owns x 1.0R m);
  with o. assert (at o 1.0R m);
  let actual = Runtime.recover #(object a b) #o x;
  rewrite (at o 1.0R m) as (at actual 1.0R m);
  unfold (at actual 1.0R m);
  let operation = actual.table.clone;
  let result = operation actual.value #m;
  fold (at actual 1.0R m);
  rewrite (at actual 1.0R m) as (at o 1.0R m);
  fold (owns x 1.0R m);
  result
}

fn cell_read (a b:Type0) (x:B.box (a & b)) (#m:erased (a & b))
  preserves B.pts_to x m
  returns result:a
  ensures pure (result == fst (reveal m))
{
  let pair = B.op_Bang x;
  fst pair
}

fn cell_replace (a b:Type0) (x:B.box (a & b)) (value:a) (#m:erased (a & b))
  requires B.pts_to x m
  returns result:a
  ensures B.pts_to x (value, snd (reveal m)) ** pure (result == fst (reveal m))
{
  let pair = B.op_Bang x;
  B.op_Colon_Equals x (value, snd pair);
  fst pair
}

// A shared base body invokes its virtual slot while framing an array resource.
fn copy_using_read (a b:Type0) (v:slots a b) (x:v.impl) (target:A.array a)
  (#m:erased (a & b)) (#contents:erased (Seq.seq a))
  requires v.owns x 1.0R m ** A.pts_to target contents ** pure (Seq.length contents == 1)
  ensures v.owns x 1.0R m ** A.pts_to target (copied contents (fst (reveal m)))
{
  let operation = v.read;
  let value = operation x #m;
  A.write target 0l value;
}

fn cell_copy (a b:Type0) (x:B.box (a & b)) (target:A.array a)
  (#m:erased (a & b)) (#contents:erased (Seq.seq a))
  requires B.pts_to x m ** A.pts_to target contents ** pure (Seq.length contents == 1)
  ensures B.pts_to x m ** A.pts_to target (copied contents (fst (reveal m)))
{
  let value = cell_read a b x;
  A.write target 0l value;
}

fn cell_clone (a b:Type0) (x:B.box (a & b)) (#m:erased (a & b))
  preserves B.pts_to x m
  returns result:B.box a
  ensures B.pts_to result (fst (reveal m))
{
  let value = cell_read a b x;
  B.alloc value
}

let cell_table (a b:Type0) : slots a b = {
  impl = B.box (a & b);
  owns = (fun x p m -> B.pts_to x #p m);
  read = (fun x #m -> cell_read a b x #m);
  replace = (fun x value #m -> cell_replace a b x value #m);
  copy = (fun x target #m #contents -> cell_copy a b x target #m #contents);
  clone = (fun x #m -> cell_clone a b x #m);
}

fn create (a b:Type0) (value:a) (tag:b)
  returns x:reference a b
  ensures owns x 1.0R (value, tag)
{
  let cell = B.alloc (value, tag);
  let o = { table = cell_table a b; value = cell };
  rewrite (B.pts_to cell (value, tag)) as (at o 1.0R (value, tag));
  pack a b o
}

// This client is checked once, without a case split over implementations.
fn client (a b:Type0) (x:reference a b) (value:a) (target:A.array a)
  (#m:erased (a & b)) (#contents:erased (Seq.seq a))
  requires owns x 1.0R m ** A.pts_to target contents ** pure (Seq.length contents == 1)
  returns previous:a
  ensures owns x 1.0R (value, snd (reveal m)) **
    A.pts_to target (copied contents value) ** pure (previous == fst (reveal m))
{
  let previous = replace a b x value;
  let current = read a b x;
  assert (pure (current == value));
  copy a b x target;
  let duplicate = clone a b x;
  let copied = B.op_Bang duplicate;
  assert (pure (copied == value));
  B.free duplicate;
  previous
}

[@@expect_failure [228]]
fn mutation_requires_full_ownership (a b:Type0) (x:reference a b) (value:a)
  (#m:erased (a & b))
  requires owns x 0.5R m
  ensures owns x 0.5R (value, snd (reveal m))
{
  let _ = replace a b x value;
  ()
}

[@@expect_failure [228]]
fn output_ownership_is_not_duplicated (a b:Type0) (x:reference a b)
  (#m:erased (a & b))
  requires owns x 1.0R m
  returns result:B.box a
  ensures owns x 1.0R m ** B.pts_to result (fst (reveal m)) **
    B.pts_to result (fst (reveal m))
{
  clone a b x
}
