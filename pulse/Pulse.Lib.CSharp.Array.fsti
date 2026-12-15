module Pulse.Lib.CSharp.Array
#lang-pulse

/// The C# array type, `T[]`.
///
/// A CLR array is a *fully initialized* object that carries its own length in
/// its object header. That is simpler than a C array in two ways, and pal-csharp
/// exploits both:
///
///   * There is no partially-initialized state, so the mask/`MaybeUninit`
///     machinery `Pulse.Lib.C.Array` needs has no analogue here. The resource
///     for `T[] a` is `pts_to a #p (s: Seq.seq t)`, lifted from the raw array.
///   * The length is a runtime value, obtained with `length_i32`, whereas
///     `Pulse.Lib.Array.Core.length` is ghost.
///
/// The one thing that is *harder* than C is indexing: `System.Array.Length` and
/// every C# subscript are signed `int`, while Pulse arrays are `size_t`-indexed.
/// The translation scheme (doc/translation.md, R3.3) crosses that boundary in
/// exactly one place, `Pulse.Lib.CSharp.Casts.idx`, and this module supplies the
/// `int`-indexed read and write built on it.

include Pulse.Lib.CSharp.Array.Base

open Pulse
open Pulse.Lib.CSharp.Assumptions
open Pulse.Lib.CSharp.Casts
open Pulse.Lib.CSharp.Inhabited
open Pulse.Lib.SmallType
open Pulse.Lib.CSharp.Array.Base

module A = Pulse.Lib.CSharp.Array.Base
module I32 = FStar.Int32
module I64 = FStar.Int64
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module SZ = FStar.SizeT
module Seq = FStar.Seq
module CS = Pulse.Lib.CSharp.Seq

/// The immutable runtime length stored alongside the underlying Pulse array.
/// Its agreement with the storage and its bound are representation invariants,
/// not axioms about arbitrary Pulse arrays.
val arr_length (#t: Type0) (a: array t) : I32.t

val arr_length_v (#t: Type0) (a: array t)
  : Lemma (I32.v (arr_length a) == A.length a)
          [SMTPat (I32.v (arr_length a))]

/// The same bound, stated about the *length* rather than about the value read for
/// it. `arr_length_v` only fires where a program has actually read `a.Length`, so a
/// loop that walks an array by an offset it never compares against the length --
/// which is what `Update` does, having been handed a count instead -- would have no
/// bound on its index at all.
val arr_length_bound (#t: Type0) (a: array t)
  : Lemma (A.length a < pow2 31)
          [SMTPat (A.length a)]

/// `System.Array.Length`.
///
/// The `rewrites_to` is load-bearing rather than cosmetic: without it the value
/// returned here is an opaque existential, and a loop guard that mentions
/// `a.Length` -- which is every counted `for` over an array -- cannot be given
/// a postcondition. With it, `length_i32 a` is definitionally `arr_length a`,
/// and the guard is an ordinary pure comparison.
fn length_i32 (#t: Type0) (a: array t) (#p: perm) (#s: Ghost.erased (Seq.seq t))
  preserves A.pts_to a #p s
  returns  n : I32.t
  ensures  rewrites_to n (arr_length a)
  ensures  pure (I32.v n == Seq.length s)

/// `a[i]`, at a C# `int` index.
///
/// The caller owes `0 <= i` and `i < a.Length`; the emitter generates both as
/// proof obligations at every subscript (doc/translation.md, R6.4).
fn read (#t: Type0) (a: array t) (i: I32.t)
        (#p: perm)
        (#s: Ghost.erased (Seq.seq t) { I32.v i >= 0 /\ I32.v i < Seq.length s })
  preserves A.pts_to a #p s
  returns  x : t
  ensures  rewrites_to x (Seq.index s (I32.v i))

/// `a[i] = x`, at a C# `int` index.
fn write (#t: Type0) (a: array t) (i: I32.t) (x: t)
         (#s: Ghost.erased (Seq.seq t) { I32.v i >= 0 /\ I32.v i < Seq.length s })
  requires A.pts_to a s
  ensures  A.pts_to a (Seq.upd s (I32.v i) x)

/// `a[i]` and `a[i] = x` at a `long`, `ulong` or `uint` index (R24.16). C# indexes by
/// the index's value, so the obligation is the same bounds check as at an `int` index,
/// stated at the index's own type: `a[2^32]` throws rather than reading `a[0]`. That the
/// index then fits in an `int` follows from the array's length bound, inside these.
fn read_i64 (#t: Type0) (a: array t) (i: I64.t)
        (#p: perm)
        (#s: Ghost.erased (Seq.seq t) { I64.v i >= 0 /\ I64.v i < Seq.length s })
  preserves A.pts_to a #p s
  returns  x : t
  ensures  rewrites_to x (Seq.index s (I64.v i))

fn write_i64 (#t: Type0) (a: array t) (i: I64.t) (x: t)
         (#s: Ghost.erased (Seq.seq t) { I64.v i >= 0 /\ I64.v i < Seq.length s })
  requires A.pts_to a s
  ensures  A.pts_to a (Seq.upd s (I64.v i) x)

fn read_u64 (#t: Type0) (a: array t) (i: U64.t)
        (#p: perm)
        (#s: Ghost.erased (Seq.seq t) { U64.v i < Seq.length s })
  preserves A.pts_to a #p s
  returns  x : t
  ensures  rewrites_to x (Seq.index s (U64.v i))

fn write_u64 (#t: Type0) (a: array t) (i: U64.t) (x: t)
         (#s: Ghost.erased (Seq.seq t) { U64.v i < Seq.length s })
  requires A.pts_to a s
  ensures  A.pts_to a (Seq.upd s (U64.v i) x)

fn read_u32 (#t: Type0) (a: array t) (i: U32.t)
        (#p: perm)
        (#s: Ghost.erased (Seq.seq t) { U32.v i < Seq.length s })
  preserves A.pts_to a #p s
  returns  x : t
  ensures  rewrites_to x (Seq.index s (U32.v i))

fn write_u32 (#t: Type0) (a: array t) (i: U32.t) (x: t)
         (#s: Ghost.erased (Seq.seq t) { U32.v i < Seq.length s })
  requires A.pts_to a s
  ensures  A.pts_to a (Seq.upd s (U32.v i) x)

/// `new T[n]`, which the CLR zero-fills with `default(T)`.
///
/// Implemented with `Pulse.Lib.Vec.alloc`, transferring its ownership to the
/// underlying array. As elsewhere in this model, resource exhaustion is excluded
/// and unreachable allocations are reclaimed by the target's garbage collector.
fn alloc (#t: Type0) (n: I32.t { I32.v n >= 0 }) (init: t)
  requires emp
  returns  a : array t
  ensures  A.pts_to a (Seq.create (I32.v n) init)

/// `new T[0]`, which needs no `default(T)` because it has no cells to fill.
///
/// REMAINING MODELING ASSUMPTION. It is stated separately because a zero-length
/// array exists at every element type, inhabited or not -- which is what lets a
/// generic class read its shared empty array (doc/translation.md R22.8) without
/// asking its caller for a default value it does not use.
fn alloc_empty (#t: Type0) (_: unit)
  requires emp
  returns  a : array t
  ensures  A.pts_to a (Seq.empty #t)

/// The contents of `dst` after its first `len` cells are overwritten with `src`'s.
let copied (#t: Type0) (s d: Seq.seq t) (len: nat { len <= Seq.length s /\ len <= Seq.length d })
  : Seq.seq t
  = Seq.append (Seq.slice s 0 len) (Seq.slice d len (Seq.length d))

/// `Array.Copy(src, dst, len)`, between distinct arrays: the first `len` cells of
/// `dst` become those of `src`, and the rest are unchanged.
///
/// The CLR throws when `len` is negative or exceeds either length; here those are
/// the caller's obligations (doc/translation.md R22.20). That the two arrays are
/// distinct is what the separate `pts_to`s say; a copy within one array is not
/// this function.
fn copy (#t: Type0) (src dst: array t) (len: I32.t)
        (#p: perm)
        (#s: Ghost.erased (Seq.seq t))
        (#d: Ghost.erased (Seq.seq t)
              { I32.v len >= 0 /\ I32.v len <= Seq.length s /\ I32.v len <= Seq.length d })
  requires A.pts_to src #p s ** A.pts_to dst d
  ensures  A.pts_to src #p s **
           A.pts_to dst (copied s d (I32.v len)) **
           pure (Seq.length (copied s d (I32.v len)) == Seq.length d /\
                 Seq.slice (copied s d (I32.v len)) 0 (I32.v len) == Seq.slice s 0 (I32.v len) /\
                 Seq.slice (copied s d (I32.v len)) (I32.v len) (Seq.length d) ==
                   Seq.slice d (I32.v len) (Seq.length d))

/// `Array.Copy(src, si, dst, di, len)` between distinct arrays (R22.20). The CLR
/// throws on a bad range; here the range is the caller's obligation.
fn copy_at (#t: Type0) (src: array t) (si: I32.t) (dst: array t) (di: I32.t) (len: I32.t)
  (#p: perm) (#s: Ghost.erased (Seq.seq t))
  (#d: Ghost.erased (Seq.seq t) {
     I32.v si >= 0 /\ I32.v di >= 0 /\ I32.v len >= 0 /\
     I32.v si + I32.v len <= Seq.length s /\ I32.v di + I32.v len <= Seq.length d })
  requires A.pts_to src #p s ** A.pts_to dst d
  ensures  A.pts_to src #p s ** A.pts_to dst (CS.copied_at s (I32.v si) d (I32.v di) (I32.v len))

/// `Array.Copy(a, si, a, di, len)`, within one array: as if through a temporary.
fn move (#t: Type0) (a: array t) (si: I32.t) (di: I32.t) (len: I32.t)
  (#s: Ghost.erased (Seq.seq t) {
     I32.v si >= 0 /\ I32.v di >= 0 /\ I32.v len >= 0 /\
     I32.v si + I32.v len <= Seq.length s /\ I32.v di + I32.v len <= Seq.length s })
  requires A.pts_to a s
  ensures  A.pts_to a (CS.copied_at s (I32.v si) s (I32.v di) (I32.v len))

/// `Array.Clear(a, i, n)` with the default given explicitly.
fn clear_with (#t: Type0) (z: t) (a: array t) (i: I32.t) (n: I32.t)
  (#s: Ghost.erased (Seq.seq t) { I32.v i >= 0 /\ I32.v n >= 0 /\ I32.v i + I32.v n <= Seq.length s })
  requires A.pts_to a s
  ensures  A.pts_to a (CS.cleared z s (I32.v i) (I32.v n))

/// `Array.Reverse(a, i, n)`.
fn reverse (#t: Type0) (a: array t) (i: I32.t) (n: I32.t)
  (#s: Ghost.erased (Seq.seq t) { I32.v i >= 0 /\ I32.v n >= 0 /\ I32.v i + I32.v n <= Seq.length s })
  requires A.pts_to a s
  ensures  A.pts_to a (CS.reversed s (I32.v i) (I32.v n))

/// `Array.IndexOf(a, x, i, n)`, by `EqualityComparer<T>.Default` (R22.25).
fn index_of (#t: Type0) (a: array t) (x: t) (i: I32.t) (n: I32.t)
  (#p: perm)
  (#s: Ghost.erased (Seq.seq t) { I32.v i >= 0 /\ I32.v n >= 0 /\ I32.v i + I32.v n <= Seq.length s })
  preserves A.pts_to a #p s
  returns  r: I32.t
  ensures  pure (I32.v r == CS.index_of s x (I32.v i) (I32.v n))

/// `Array.LastIndexOf(a, x, index, count)` searches `[index-count+1, index]`; here it
/// is given the bottom of that range, `lo`, and its size.
fn last_index_of_lo (#t: Type0) (a: array t) (x: t) (lo: I32.t) (n: I32.t)
  (#p: perm)
  (#s: Ghost.erased (Seq.seq t) { I32.v lo >= 0 /\ I32.v n >= 0 /\ I32.v lo + I32.v n <= Seq.length s })
  preserves A.pts_to a #p s
  returns  r: I32.t
  ensures  pure (I32.v r == CS.last_index_of s x (I32.v lo) (I32.v n))

/// `Array.Clear(a, i, n)`: the cells become `default(T)` (R22.25).
fn clear (#t: Type0) {| d: has_default t |} (a: array t) (i: I32.t) (n: I32.t)
  (#s: Ghost.erased (Seq.seq t) { I32.v i >= 0 /\ I32.v n >= 0 /\ I32.v i + I32.v n <= Seq.length s })
  requires A.pts_to a s
  ensures  A.pts_to a (CS.cleared (default_of t) s (I32.v i) (I32.v n))

/// `Array.LastIndexOf(a, x, index, count)`: the last match in `[index-count+1, index]`.
fn last_index_of (#t: Type0) (a: array t) (x: t) (index: I32.t) (count: I32.t)
  (#p: perm)
  (#s: Ghost.erased (Seq.seq t) {
     I32.v count >= 0 /\ I32.v index - I32.v count + 1 >= 0 /\ I32.v index < Seq.length s })
  preserves A.pts_to a #p s
  returns  r: I32.t
  ensures  pure (I32.v r == CS.last_index_of s x (I32.v index - I32.v count + 1) (I32.v count))
