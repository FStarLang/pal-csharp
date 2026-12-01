module GenericBorrowedDispatchFacts
#lang-pulse

open Pulse
module B = Pulse.Lib.Box
module A = Pulse.Lib.CSharp.Array
module D = FStar.Dyn
module Runtime = Pulse.Lib.CSharp.Assumptions
module Seq = FStar.Seq
module G = GenericDispatchFacts

// Keep the erased implementation witness through a call. Recovering it after
// existential forgetting would require the invalid injectivity of mkdyn.
let indexed (#a #b:Type0) (x:G.reference a b) (o:erased (G.object a b))
  (p:perm) (m:a & b) : slprop =
  pure (x == D.mkdyn (reveal o)) ** G.at o p m

fn pack (a b:Type0) (o:G.object a b) (#m:erased (a & b))
  requires G.at o 1.0R m
  returns x:G.reference a b
  ensures indexed x (hide o) 1.0R m
{
  let x = D.mkdyn o;
  fold (indexed x (hide o) 1.0R m);
  x
}

fn read (a b:Type0) (x:G.reference a b)
  (#o:erased (G.object a b)) (#m:erased (a & b))
  preserves indexed x o 1.0R m
  returns result:a
  ensures pure (result == fst (reveal m))
{
  unfold (indexed x o 1.0R m);
  let actual = Runtime.recover #(G.object a b) #o x;
  rewrite (G.at o 1.0R m) as (G.at actual 1.0R m);
  unfold (G.at actual 1.0R m);
  let operation = actual.table.read;
  let result = operation actual.value #m;
  fold (G.at actual 1.0R m);
  rewrite (G.at actual 1.0R m) as (G.at o 1.0R m);
  fold (indexed x o 1.0R m);
  result
}

fn replace (a b:Type0) (x:G.reference a b) (value:a)
  (#o:erased (G.object a b)) (#m:erased (a & b))
  requires indexed x o 1.0R m
  returns result:a
  ensures indexed x o 1.0R (value, snd (reveal m)) **
    pure (result == fst (reveal m))
{
  unfold (indexed x o 1.0R m);
  let actual = Runtime.recover #(G.object a b) #o x;
  rewrite (G.at o 1.0R m) as (G.at actual 1.0R m);
  unfold (G.at actual 1.0R m);
  let operation = actual.table.replace;
  let result = operation actual.value value #m;
  fold (G.at actual 1.0R (value, snd (reveal m)));
  rewrite (G.at actual 1.0R (value, snd (reveal m))) as
    (G.at o 1.0R (value, snd (reveal m)));
  fold (indexed x o 1.0R (value, snd (reveal m)));
  result
}

fn client (a b:Type0) (x:G.reference a b) (value:a)
  (#o:erased (G.object a b)) (#m:erased (a & b))
  requires indexed x o 1.0R m
  returns previous:a
  ensures indexed x o 1.0R (value, snd (reveal m)) **
    pure (previous == fst (reveal m))
{
  let before = read a b x;
  let previous = replace a b x value;
  let after = read a b x;
  assert (pure (before == previous /\ after == value));
  previous
}

noeq type window (a b:Type0) = {
  source:B.box (b & a);
  cache:B.box (option a);
}

let owns (#a #b:Type0) (w:window a b) (p:perm) (m:a & b) : slprop =
  exists* cached.
    B.pts_to w.source #p (snd m, fst m) ** B.pts_to w.cache #p cached **
    pure (match cached with None -> True | Some value -> value == fst m)

fn window_read (a b:Type0) (w:window a b) (#m:erased (a & b))
  preserves owns w 1.0R m
  returns result:a
  ensures pure (result == fst (reveal m))
{
  unfold (owns w 1.0R m);
  with cached. assert (B.pts_to w.cache cached);
  let snapshot = B.op_Bang w.cache;
  match snapshot {
    Some value -> {
      fold (owns w 1.0R m);
      value
    }
    None -> {
      let pair = B.op_Bang w.source;
      let value = snd pair;
      B.op_Colon_Equals w.cache (Some value);
      fold (owns w 1.0R m);
      value
    }
  }
}

fn window_replace (a b:Type0) (w:window a b) (value:a)
  (#m:erased (a & b))
  requires owns w 1.0R m
  returns result:a
  ensures owns w 1.0R (value, snd (reveal m)) ** pure (result == fst (reveal m))
{
  unfold (owns w 1.0R m);
  let pair = B.op_Bang w.source;
  B.op_Colon_Equals w.source (fst pair, value);
  B.op_Colon_Equals w.cache (None #a);
  fold (owns w 1.0R (value, snd (reveal m)));
  snd pair
}

fn window_copy (a b:Type0) (w:window a b) (target:A.array a)
  (#m:erased (a & b)) (#contents:erased (Seq.seq a))
  requires owns w 1.0R m ** A.pts_to target contents ** pure (Seq.length contents == 1)
  ensures owns w 1.0R m ** A.pts_to target (G.copied contents (fst (reveal m)))
{
  let value = window_read a b w;
  A.write target 0l value;
}

fn window_clone (a b:Type0) (w:window a b) (#m:erased (a & b))
  preserves owns w 1.0R m
  returns result:B.box a
  ensures B.pts_to result (fst (reveal m))
{
  let value = window_read a b w;
  B.alloc value
}

let table (a b:Type0) : G.slots a b = {
  impl = window a b;
  owns = owns;
  read = (fun w #m -> window_read a b w #m);
  replace = (fun w value #m -> window_replace a b w value #m);
  copy = (fun w target #m #contents -> window_copy a b w target #m #contents);
  clone = (fun w #m -> window_clone a b w #m);
}

fn borrow_and_restore (a b:Type0) (source:B.box (b & a)) (value:a)
  (#m:erased (a & b))
  requires B.pts_to source (snd (reveal m), fst (reveal m))
  returns previous:a
  ensures B.pts_to source (snd (reveal m), value) **
    pure (previous == fst (reveal m))
{
  let cache = B.alloc (None #a);
  let w = { source; cache };
  rewrite (B.pts_to source (snd (reveal m), fst (reveal m))) as
    (B.pts_to w.source (snd (reveal m), fst (reveal m)));
  rewrite (B.pts_to cache (None #a)) as (B.pts_to w.cache (None #a));
  fold (owns w 1.0R m);
  let o = { G.table = table a b; value = w };
  rewrite (owns w 1.0R m) as (G.at o 1.0R m);
  let x = pack a b o;
  let previous = client a b x value;
  unfold (indexed x (hide o) 1.0R (value, snd (reveal m)));
  rewrite (G.at o 1.0R (value, snd (reveal m))) as
    (owns w 1.0R (value, snd (reveal m)));
  unfold (owns w 1.0R (value, snd (reveal m)));
  B.free w.cache;
  rewrite (B.pts_to w.source (snd (reveal m), value)) as
    (B.pts_to source (snd (reveal m), value));
  previous
}

fn ordinary_client (a b:Type0) (source:B.box (a & b)) (value:a)
  (#m:erased (a & b))
  requires B.pts_to source m
  returns previous:a
  ensures B.pts_to source (value, snd (reveal m)) **
    pure (previous == fst (reveal m))
{
  let o = { G.table = G.cell_table a b; value = source };
  rewrite (B.pts_to source m) as (G.at o 1.0R m);
  let x = pack a b o;
  let previous = client a b x value;
  unfold (indexed x (hide o) 1.0R (value, snd (reveal m)));
  rewrite (G.at o 1.0R (value, snd (reveal m))) as
    (B.pts_to source (value, snd (reveal m)));
  previous
}

[@@expect_failure [228]]
fn cache_write_is_not_a_fractional_read (a b:Type0) (w:window a b)
  (#m:erased (a & b))
  preserves owns w 0.5R m
  returns result:a
  ensures pure (result == fst (reveal m))
{
  window_read a b w
}

[@@expect_failure [19]]
fn borrowed_mutation_does_not_restore_old_value (a b:Type0)
  (source:B.box (b & a)) (value:a) (#m:erased (a & b))
  requires B.pts_to source (snd (reveal m), fst (reveal m)) **
    pure (value =!= fst (reveal m))
  ensures B.pts_to source (snd (reveal m), fst (reveal m))
{
  let _ = borrow_and_restore a b source value;
  ()
}
