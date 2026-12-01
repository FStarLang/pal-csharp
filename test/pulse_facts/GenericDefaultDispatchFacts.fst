module GenericDefaultDispatchFacts
#lang-pulse

open Pulse
module B = Pulse.Lib.Box
module A = Pulse.Lib.CSharp.Array
module I = Pulse.Lib.CSharp.Inhabited
module Seq = FStar.Seq

noeq type slots (a:Type0) = {
  impl:Type0;
  owns:impl -> a -> slprop;
  snapshot:(x:impl -> #m:erased a ->
    stt (A.array a) (owns x m)
      (fun result -> exists* values.
        owns x m ** A.pts_to result values **
        pure (Seq.length values == 1 /\ Seq.index values 0 == reveal m)));
}

fn snapshot (a:Type0) {| d:I.has_default a |} (x:B.box a) (#m:erased a)
  requires B.pts_to x m
  returns result:A.array a
  ensures exists* values.
    B.pts_to x m ** A.pts_to result values **
    pure (Seq.length values == 1 /\ Seq.index values 0 == reveal m)
{
  let value = B.op_Bang x;
  let result = A.alloc 1l d.default_value;
  A.write result 0l value;
  result
}

let table (a:Type0) {| d:I.has_default a |} : slots a = {
  impl = B.box a;
  owns = (fun x m -> B.pts_to x m);
  snapshot = (fun x #m -> snapshot a #d x #m);
}

fn client (a:Type0) (v:slots a) (x:v.impl) (#m:erased a)
  requires v.owns x m
  returns result:A.array a
  ensures exists* values.
    v.owns x m ** A.pts_to result values **
    pure (Seq.length values == 1 /\ Seq.index values 0 == reveal m)
{
  let f = v.snapshot;
  f x #m
}

fn installed_client (a:Type0) {| d:I.has_default a |} (x:B.box a) (#m:erased a)
  requires B.pts_to x m
  returns result:A.array a
  ensures exists* values.
    B.pts_to x m ** A.pts_to result values **
    pure (Seq.length values == 1 /\ Seq.index values 0 == reveal m)
{
  let v = table a #d;
  rewrite (B.pts_to x m) as (v.owns x (reveal m));
  let result = client a v x #m;
  rewrite (v.owns x (reveal m)) as (B.pts_to x m);
  result
}
