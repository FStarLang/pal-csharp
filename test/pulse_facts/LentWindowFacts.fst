module LentWindowFacts
#lang-pulse

// M4. A window whose reference is an immutable record: the lent owner is a pure
// projection of the reference, so the lender's identity fact survives any call that
// receives the window, and the window's mutable state lives in a cell of its own.
// Ending the lend returns the owner and parks the cell; lending again re-checks the
// window's invariant against the owner as it now is.

open Pulse
module B = Pulse.Lib.Box

noeq type window (a:Type0) = {
  source: B.box a;
  cell: B.box (option a);
}

let cache_ok (#a:Type0) (cached:option a) (m:a) : prop =
  match cached with None -> True | Some v -> v == m

let inv (#a:Type0) (w:window a) (m:a) : slprop =
  exists* cached. B.pts_to w.source m ** B.pts_to w.cell cached ** pure (cache_ok cached m)

// What the window keeps while its owner is back with the lender.
let parked (#a:Type0) (w:window a) : slprop =
  exists* cached. B.pts_to w.cell cached

fn lend (#a:Type0) (s:B.box a) (#m:erased a)
  requires B.pts_to s m
  returns w:window a
  ensures inv w m ** pure (w.source == s)
{
  let cell = B.alloc (None #a);
  let w = { source = s; cell };
  rewrite (B.pts_to s m) as (B.pts_to w.source m);
  rewrite (B.pts_to cell None) as (B.pts_to w.cell None);
  fold (inv w m);
  w
}

fn read (#a:Type0) (w:window a) (#m:erased a)
  preserves inv w m
  returns r:a
  ensures pure (r == reveal m)
{
  unfold (inv w m);
  let c = B.op_Bang w.cell;
  match c {
    Some v -> { fold (inv w m); v }
    None -> {
      let v = B.op_Bang w.source;
      B.op_Colon_Equals w.cell (Some v);
      fold (inv w m);
      v
    }
  }
}

fn write (#a:Type0) (w:window a) (v:a) (#m:erased a)
  requires inv w m
  ensures inv w v
{
  unfold (inv w m);
  B.op_Colon_Equals w.source v;
  B.op_Colon_Equals w.cell (None #a);
  fold (inv w v)
}

ghost fn restore (#a:Type0) (w:window a) (#m:erased a)
  requires inv w m
  ensures B.pts_to w.source m ** parked w
{
  unfold (inv w m);
  fold (parked w)
}

// Lending again is checked, not assumed: the cache must agree with the owner now.
ghost fn relend (#a:Type0) (w:window a) (#m:erased a)
  requires B.pts_to w.source m ** parked w
  requires pure (forall (c:option a). cache_ok c m)
  ensures inv w m
{
  unfold (parked w);
  fold (inv w m)
}

// A cache that may be stale is cleared before lending again; that is a write the
// window's own code makes, not a proof step.
fn invalidate_and_relend (#a:Type0) (w:window a) (#m:erased a)
  requires B.pts_to w.source m ** parked w
  ensures inv w m
{
  unfold (parked w);
  B.op_Colon_Equals w.cell (None #a);
  fold (inv w m)
}

// The lender's identity fact is about the reference value, so it holds after any
// sequence of calls on the window, and the owner comes back at the window's model.
fn client (#a:Type0) (s:B.box a) (v1 v2:a) (#m:erased a)
  requires B.pts_to s m
  ensures B.pts_to s v2
{
  let w = lend s;
  let _ = read w;
  write w v1;
  restore w;
  rewrite (B.pts_to w.source v1) as (B.pts_to s v1);
  B.op_Colon_Equals s v2;
  rewrite (B.pts_to s v2) as (B.pts_to w.source v2);
  invalidate_and_relend w;
  let r = read w;
  assert (pure (r == v2));
  restore w;
  rewrite (B.pts_to w.source v2) as (B.pts_to s v2);
  drop_ (parked w)
}

// Negative: a parked cache is not known to agree with a changed owner.
[@@expect_failure]
ghost fn stale_relend (#a:Type0) (w:window a) (#m:erased a)
  requires B.pts_to w.source m ** parked w
  ensures inv w m
{
  unfold (parked w);
  fold (inv w m)
}

// Negative: the lender does not get the owner back while the window is live.
[@@expect_failure]
fn use_while_lent (#a:Type0) (s:B.box a) (#m:erased a)
  requires B.pts_to s m
  ensures emp
{
  let w = lend s;
  let _ = B.op_Bang s;
  drop_ (inv w m)
}
