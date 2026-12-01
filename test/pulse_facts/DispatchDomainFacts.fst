module DispatchDomainFacts
#lang-pulse

open Pulse
module B = Pulse.Lib.Box
module I32 = FStar.Int32
module E = Pulse.Lib.Effects.Rules
module R = Pulse.Lib.Reference

exception OutOfRange
let is_range_error (e:exn) : bool = match e with OutOfRange -> true | _ -> false
type bounds = option (I32.t & I32.t)
type model = I32.t & bounds

let accepts (range:bounds) (value:I32.t) : bool =
  match range with
  | None -> true
  | Some (lo, hi) -> I32.lte lo value && I32.lte value hi

noeq type slots = {
  impl:Type0;
  owns:impl -> model -> slprop;
  put:(x:impl -> value:I32.t -> #m:erased model ->
    stt (E.native_outcome exn unit) (owns x m)
      (fun result -> E.exit_post
        (fun _ -> owns x (value, snd (reveal m)) **
          pure (accepts (snd (reveal m)) value))
        (fun e -> owns x m **
          pure (is_range_error e /\ ~(accepts (snd (reveal m)) value))) result));
}

// The domain is public model information, not an extra override precondition.
fn client (v:slots) (x:v.impl) (value:I32.t) (#m:erased model)
  requires v.owns x m ** pure (accepts (snd (reveal m)) value)
  ensures v.owns x (value, snd (reveal m))
{
  let operation = v.put;
  operation x value #m;
}

fn rejected_client (v:slots) (x:v.impl) (value:I32.t) (#m:erased model)
  requires v.owns x m ** pure (~(accepts (snd (reveal m)) value))
  returns result:bool
  ensures v.owns x m ** pure result
{
  let mut caught = false;
  try
    ensures v.owns x m ** R.pts_to caught true
    raises (fun e -> v.owns x m ** R.pts_to caught false ** pure (is_range_error e))
  {
    let operation = v.put;
    operation x value #m;
    unreachable ();
  }
  catch {
    e -> {
      if (is_range_error e) {
        caught := true;
      } else {
        raise e
      }
    }
  };
  !caught
}

let ordinary_owns (x:B.box I32.t) (m:model) : slprop =
  B.pts_to x (fst m) ** pure (snd m == None)

fn ordinary_put (x:B.box I32.t) (value:I32.t) (#m:erased model)
  requires ordinary_owns x m
  ensures ordinary_owns x (value, snd (reveal m)) **
    pure (accepts (snd (reveal m)) value)
  raises (fun e -> ordinary_owns x m **
    pure (is_range_error e /\ ~(accepts (snd (reveal m)) value)))
{
  unfold (ordinary_owns x m);
  B.op_Colon_Equals x value;
  fold (ordinary_owns x (value, snd (reveal m)));
}

let ordinary:slots = {
  impl = B.box I32.t;
  owns = ordinary_owns;
  put = (fun x value #m -> ordinary_put x value #m);
}

fn bounded_put (x:B.box model) (value:I32.t) (#m:erased model)
  requires B.pts_to x m
  ensures B.pts_to x (value, snd (reveal m)) **
    pure (accepts (snd (reveal m)) value)
  raises (fun e -> B.pts_to x m **
    pure (is_range_error e /\ ~(accepts (snd (reveal m)) value)))
{
  let before = B.op_Bang x;
  if (accepts (snd before) value) {
    B.op_Colon_Equals x (value, snd before);
  } else {
    raise OutOfRange
  };
}

let bounded:slots = {
  impl = B.box model;
  owns = (fun x m -> B.pts_to x m);
  put = (fun x value #m -> bounded_put x value #m);
}

fn ordinary_client (x:B.box I32.t) (value:I32.t) (#old:erased I32.t)
  requires B.pts_to x old
  ensures B.pts_to x value
{
  fold (ordinary_owns x (reveal old, None));
  rewrite (ordinary_owns x (reveal old, None)) as
    (ordinary.owns x (reveal old, None));
  client ordinary x value #(hide (reveal old, None));
  rewrite (ordinary.owns x (value, None)) as (ordinary_owns x (value, None));
  unfold (ordinary_owns x (value, None));
}

fn bounded_client (x:B.box model)
  requires B.pts_to x (2l, Some (0l, 5l))
  ensures B.pts_to x (3l, Some (0l, 5l))
{
  rewrite (B.pts_to x (2l, Some (0l, 5l))) as
    (bounded.owns x (2l, Some (0l, 5l)));
  client bounded x 3l #(hide (2l, Some (0l, 5l)));
  rewrite (bounded.owns x (3l, Some (0l, 5l))) as
    (B.pts_to x (3l, Some (0l, 5l)));
}

fn stronger_put (x:B.box model) (value:I32.t) (#m:erased model)
  requires B.pts_to x m ** pure (I32.v value > 0)
  ensures B.pts_to x (value, snd (reveal m)) **
    pure (accepts (snd (reveal m)) value)
  raises (fun e -> B.pts_to x m **
    pure (is_range_error e /\ ~(accepts (snd (reveal m)) value)))
{
  bounded_put x value;
}

[@@expect_failure [19]]
let cannot_strengthen_override_precondition : slots = {
  impl = B.box model;
  owns = (fun x m -> B.pts_to x m);
  put = (fun x value #m -> stronger_put x value #m);
}

fn weaker_put (x:B.box model) (value:I32.t) (#m:erased model)
  requires B.pts_to x m
  ensures B.pts_to x m
  raises (fun (_:exn) -> pure False)
{
  ()
}

[@@expect_failure [19]]
let cannot_weaken_override_postcondition : slots = {
  impl = B.box model;
  owns = (fun x m -> B.pts_to x m);
  put = (fun x value #m -> weaker_put x value #m);
}

[@@expect_failure [19]]
fn rejected_value_is_not_a_normal_return (x:B.box model)
  requires B.pts_to x (2l, Some (0l, 5l))
  ensures B.pts_to x (9l, Some (0l, 5l))
{
  rewrite (B.pts_to x (2l, Some (0l, 5l))) as
    (bounded.owns x (2l, Some (0l, 5l)));
  client bounded x 9l #(hide (2l, Some (0l, 5l)));
}
