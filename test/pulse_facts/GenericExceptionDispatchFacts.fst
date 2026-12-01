module GenericExceptionDispatchFacts
#lang-pulse

open Pulse
module B = Pulse.Lib.Box
module R = Pulse.Lib.Reference
module D = FStar.Dyn
module Runtime = Pulse.Lib.CSharp.Assumptions
module E = Pulse.Lib.Effects.Rules

exception Rejected

let is_rejected (e:exn) : bool = match e with Rejected -> true | _ -> false

noeq type slots (a:Type0) = {
  impl:Type0;
  owns:impl -> a -> slprop;
  update:(x:impl -> value:a -> fail:bool -> #m:erased a ->
    stt (E.native_outcome exn unit) (owns x m)
      (fun outcome -> E.exit_post
        (fun _ -> owns x value ** pure (~fail))
        (fun e -> owns x value ** pure (is_rejected e /\ fail)) outcome));
}

noeq type object (a:Type0) = { table:slots a; value:table.impl }

let at (#a:Type0) (o:object a) (m:a) : slprop = o.table.owns o.value m
let indexed (#a:Type0) (x:D.dyn) (o:erased (object a)) (m:a) : slprop =
  pure (x == D.mkdyn (reveal o)) ** at o m

// Expose the two exits as data while restoring the abstract receiver invariant.
let invoke (a:Type0) (table:slots a) (x:table.impl) (value:a) (fail:bool)
  (#m:erased a)
  : stt (E.outcome exn unit) (table.owns x m)
      (fun outcome -> E.exit_post
        (fun _ -> table.owns x value ** pure (~fail))
        (fun e -> table.owns x value ** pure (is_rejected e /\ fail)) outcome)
  = table.update x value fail #m

fn update (a:Type0) (x:D.dyn) (value:a) (fail:bool)
  (#o:erased (object a)) (#m:erased a)
  requires indexed x o m
  ensures indexed x o value ** pure (~fail)
  raises (fun e -> indexed x o value ** pure (is_rejected e /\ fail))
{
  unfold (indexed x o m);
  let actual = Runtime.recover #(object a) #o x;
  rewrite (at o m) as (at actual m);
  unfold (at actual m);
  let outcome = invoke a actual.table actual.value value fail #m;
  match outcome {
    E.Normal _ -> {
      fold (at actual value);
      rewrite (at actual value) as (at o value);
      fold (indexed x o value);
    }
    E.Raised e -> {
      fold (at actual value);
      rewrite (at actual value) as (at o value);
      fold (indexed x o value);
      raise e
    }
  }
}

fn caught_update (a:Type0) (x:D.dyn) (value:a) (fail:bool)
  (#o:erased (object a)) (#m:erased a)
  requires indexed x o m
  returns result:bool
  ensures indexed x o value ** pure (result == fail)
{
  let mut caught = false;
  try
    ensures indexed x o value ** R.pts_to caught fail
    raises (fun e -> indexed x o value ** R.pts_to caught false **
      pure (is_rejected e /\ fail))
  {
    update a x value fail;
  }
  catch {
    e -> {
      if (is_rejected e) {
        caught := true;
      } else {
        raise e
      }
    }
  };
  !caught
}

fn cell_update (a:Type0) (x:B.box a) (value:a) (fail:bool) (#m:erased a)
  requires B.pts_to x m
  ensures B.pts_to x value ** pure (~fail)
  raises (fun e -> B.pts_to x value ** pure (is_rejected e /\ fail))
{
  B.op_Colon_Equals x value;
  if fail { raise Rejected } else { () };
}

let table (a:Type0) : slots a = {
  impl = B.box a;
  owns = (fun x m -> B.pts_to x m);
  update = (fun x value fail #m -> cell_update a x value fail #m);
}

fn client (a:Type0) (x:B.box a) (value:a) (fail:bool) (#m:erased a)
  requires B.pts_to x m
  returns result:bool
  ensures B.pts_to x value ** pure (result == fail)
{
  let o:object a = { table = table a; value = x };
  let base = D.mkdyn o;
  rewrite (B.pts_to x m) as (at #a o (reveal m));
  fold (indexed #a base (hide o) (reveal m));
  let result = caught_update a base value fail;
  unfold (indexed #a base (hide o) value);
  rewrite (at #a o value) as (B.pts_to x value);
  result
}

[@@expect_failure [19]]
fn exception_does_not_restore_old_value (a:Type0) (x:B.box a) (value:a)
  (#m:erased a)
  requires B.pts_to x m ** pure (value =!= reveal m)
  ensures B.pts_to x m
{
  let caught = client a x value true;
  assert (pure caught);
}
