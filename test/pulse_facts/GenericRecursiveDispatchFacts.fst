module GenericRecursiveDispatchFacts
#lang-pulse

open Pulse
module B = Pulse.Lib.Box
module A = Pulse.Lib.CSharp.Array
module Seq = FStar.Seq
module N = GenericClassFacts
module G = GenericDispatchFacts
module H = GenericBorrowedDispatchFacts

let owns (#a:Type0) (x:N.class_Node a) (p:perm) (m:a & list a) : slprop =
  N.class_Node__inv x #p (fst m :: snd m)

fn read (a:Type0) (x:N.class_Node a) (#m:erased (a & list a))
  preserves owns x 1.0R m
  returns result:a
  ensures pure (result == fst (reveal m))
{
  unfold (owns x 1.0R m);
  N.class_Node__as_opt x;
  N.class_Node__elim_cons (Some x);
  let r = B.op_Bang x;
  assert (pure (r.fld_value == fst (reveal m)));
  N.class_Node__intro x #1.0R #r #(snd (reveal m));
  rewrite (N.class_Node__inv x (r.fld_value :: snd (reveal m))) as
    (N.class_Node__inv x (fst (reveal m) :: snd (reveal m)));
  fold (owns x 1.0R m);
  r.fld_value
}

fn replace (a:Type0) (x:N.class_Node a) (value:a) (#m:erased (a & list a))
  requires owns x 1.0R m
  returns result:a
  ensures owns x 1.0R (value, snd (reveal m)) **
    pure (result == fst (reveal m))
{
  unfold (owns x 1.0R m);
  N.class_Node__as_opt x;
  N.class_Node__elim_cons (Some x);
  with old rest. assert (B.pts_to x old ** N.class_Node__inv_opt old.fld_next 1.0R rest);
  let r = B.op_Bang x;
  assert (pure (r.fld_value == fst (reveal m)));
  let updated = { r with fld_value = value };
  B.op_Colon_Equals x updated;
  rewrite (N.class_Node__inv_opt old.fld_next 1.0R rest) as
    (N.class_Node__inv_opt updated.fld_next 1.0R (snd (reveal m)));
  N.class_Node__intro x #1.0R #updated #(snd (reveal m));
  rewrite (N.class_Node__inv x (updated.fld_value :: snd (reveal m))) as
    (N.class_Node__inv x (value :: snd (reveal m)));
  fold (owns x 1.0R (value, snd (reveal m)));
  r.fld_value
}

fn copy (a:Type0) (x:N.class_Node a) (target:A.array a)
  (#m:erased (a & list a)) (#contents:erased (Seq.seq a))
  requires owns x 1.0R m ** A.pts_to target contents **
    pure (Seq.length contents == 1)
  ensures owns x 1.0R m ** A.pts_to target (G.copied contents (fst (reveal m)))
{
  let value = read a x;
  A.write target 0l value;
}

fn clone (a:Type0) (x:N.class_Node a) (#m:erased (a & list a))
  preserves owns x 1.0R m
  returns result:B.box a
  ensures B.pts_to result (fst (reveal m))
{
  let value = read a x;
  B.alloc value
}

let table (a:Type0) : G.slots a (list a) = {
  impl = N.class_Node a;
  owns = owns;
  read = (fun x #m -> read a x #m);
  replace = (fun x value #m -> replace a x value #m);
  copy = (fun x target #m #contents -> copy a x target #m #contents);
  clone = (fun x #m -> clone a x #m);
}

fn create (a:Type0) (first second:a)
  returns x:N.class_Node a
  ensures owns x 1.0R (first, [second])
{
  let tail_raw = { N.fld_value = second; fld_next = None };
  let tail = B.alloc tail_raw;
  N.class_Node__intro_nil (None #(N.class_Node a)) 1.0R;
  rewrite (N.class_Node__inv_opt (None #(N.class_Node a)) 1.0R []) as
    (N.class_Node__inv_opt tail_raw.fld_next 1.0R []);
  N.class_Node__intro tail #1.0R #tail_raw #[];
  rewrite (N.class_Node__inv tail [tail_raw.fld_value]) as
    (N.class_Node__inv tail [second]);
  N.class_Node__as_opt tail;
  let head_raw = { N.fld_value = first; fld_next = Some tail };
  let head = B.alloc head_raw;
  rewrite (N.class_Node__inv_opt (Some tail) 1.0R [second]) as
    (N.class_Node__inv_opt head_raw.fld_next 1.0R [second]);
  N.class_Node__intro head #1.0R #head_raw #[second];
  rewrite (N.class_Node__inv head [head_raw.fld_value; second]) as
    (N.class_Node__inv head [first; second]);
  fold (owns head 1.0R (first, [second]));
  head
}

fn client (a:Type0) (x:N.class_Node a) (value:a) (#m:erased (a & list a))
  requires owns x 1.0R m
  returns previous:a
  ensures owns x 1.0R (value, snd (reveal m)) **
    pure (previous == fst (reveal m))
{
  let o = { G.table = table a; value = x };
  rewrite (owns x 1.0R m) as (G.at o 1.0R m);
  let base = H.pack a (list a) o;
  let previous = H.client a (list a) base value;
  unfold (H.indexed base (hide o) 1.0R (value, snd (reveal m)));
  rewrite (G.at o 1.0R (value, snd (reveal m))) as
    (owns x 1.0R (value, snd (reveal m)));
  previous
}

[@@expect_failure [228]]
ghost fn missing_tail_cannot_be_packaged (a:Type0) (x:N.class_Node a)
  (#r:erased (N.class_Node__raw a)) (#tail:erased (list a))
  requires B.pts_to x r
  ensures owns x 1.0R ((reveal r).fld_value, reveal tail)
{
  N.class_Node__intro x;
  fold (owns x 1.0R ((reveal r).fld_value, reveal tail));
}
