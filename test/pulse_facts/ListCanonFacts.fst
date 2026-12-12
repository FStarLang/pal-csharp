module ListCanonFacts
#lang-pulse

/// Probe for `Pulse.Lib.CSharp.ListCanon` and `Pulse.Lib.CSharp.ListReshape`.
///
/// A ghost statement that re-brackets list contents (the writes `(c @ enc k) @ enc v`
/// against a contract `c @ enc (k @ v)`) is a proof about append and about a function that
/// distributes over it. `canon` proves such an equation by computing both sides to a normal
/// form, with no SMT query and no lemma about the particular lists, and `reshape` applies
/// it to the content of any list-valued resource.
///
/// What is pinned here:
///
///   1. the laws the library ships (`map_append`, `flatMap_append`) need no client code;
///   2. a client function opts in with one lemma, tagged `[@@canon_law]` or named at the
///      call, and no instance or interface is implemented;
///   3. a function defined through `concatMap` is pushed through append once unfolded;
///   4. an equation that is false, or that needs a law that was not given, is *rejected*,
///      and so is a lemma that is not an append law. `canon` is a decision procedure for
///      equality up to associativity, the empty list and the given laws, not a tactic
///      that closes goals;
///   5. `reshape` works on any predicate over a list, and rejects a wrong target.
///
/// Each negative case is a tactic failure (error 228), not a solver failure: `canon`
/// issues no query, so nothing here can be proved or disproved by timing out.

open Pulse
module L = FStar.List.Tot.Base
module R = Pulse.Lib.Reference
module LC = Pulse.Lib.CSharp.ListCanon
module LR = Pulse.Lib.CSharp.ListReshape
open FStar.List.Tot.Base

type ch = FStar.Char.char

(* ------------------------------------------------------------------------ *)
(* the laws the library ships                                                *)
(* ------------------------------------------------------------------------ *)

let assoc_only (p x y z: list int) =
  assert ((((p @ x) @ y) @ z) == p @ (x @ (y @ z))) by (LC.canon [])

let empty_list (g: int -> list int) (x: list int) =
  assert ((L.concatMap g [] @ x) @ [] == x) by (LC.canon [])

let map_through (g: int -> int) (p x y: list int) =
  assert (p @ L.map g (x @ y) == (p @ L.map g x) @ L.map g y) by (LC.canon [])

let flatmap_through (g: int -> list int) (x y z: list int) =
  assert (L.concatMap g (x @ (y @ z)) == (L.concatMap g x @ L.concatMap g y) @ L.concatMap g z)
    by (LC.canon [])

// Each atom keeps its own stack of functions.
let nested (g: int -> int) (k: int -> list int) (x y: list int) =
  assert (L.map g (L.concatMap k (x @ y)) == L.map g (L.concatMap k x) @ L.map g (L.concatMap k y))
    by (LC.canon [])

(* ------------------------------------------------------------------------ *)
(* a client function, as the encoders of a writer are                        *)
(* ------------------------------------------------------------------------ *)

let unit_enc (c: ch) : list ch = if c = '<' then ['&'; 'l'; 't'; ';'] else [c]

/// One encoder stage is a `concatMap`; this is the whole of what the client states.
let enc (xs: list ch) : list ch = L.concatMap unit_enc xs

[@@LC.canon_law]
let enc_append (x y: list ch) : Lemma (enc (x @ y) == enc x @ enc y) =
  LC.flatMap_append unit_enc x y

/// The text a write appends in one piece: `"key:value`, encoded as a whole.
let member (k v: list ch) : list ch = enc (['"'] @ (k @ ([':'] @ v)))

// The encoding of the whole is the encodings of the parts. `member` is unfolded; `enc_append`
// is tagged, so nothing else is named.
let member_split (k v: list ch) =
  assert (member k v == enc ['"'] @ (enc k @ (enc [':'] @ enc v))) by (LC.canon [`%member])

// The four writes against the one-piece contract.
let member_assoc (prior k v: list ch) =
  assert ((((prior @ enc ['"']) @ enc k) @ enc [':']) @ enc v == prior @ member k v)
    by (LC.canon [`%member])

(* A law used for one call only, and a definition unfolded to reach the shipped law. *)

let twice (xs: list int) : list int = L.concatMap (fun v -> [v; v]) xs

let twice_append (x y: list int) : Lemma (twice (x @ y) == twice x @ twice y) =
  LC.flatMap_append (fun v -> [v; v]) x y

let call_site_law (p x y: list int) =
  assert (p @ twice (x @ y) == (p @ twice x) @ twice y) by (LC.canon [`%twice_append])

let unfold_def (p x y: list int) =
  assert (p @ twice (x @ y) == (p @ twice x) @ twice y) by (LC.canon [`%twice])

(* ------------------------------------------------------------------------ *)
(* what is rejected                                                          *)
(* ------------------------------------------------------------------------ *)

// Append is not commutative.
[@@expect_failure [228]]
let swapped (x y: list int) =
  assert (x @ y == y @ x) by (LC.canon [])

// Without the law, `twice` is an opaque atom and is not pushed through append.
[@@expect_failure [228]]
let not_opted_in (p x y: list int) =
  assert (p @ twice (x @ y) == (p @ twice x) @ twice y) by (LC.canon [])

// A spec with its parts exchanged is a different list.
[@@expect_failure [228]]
let member_exchanged (prior k v: list ch) =
  assert ((((prior @ enc ['"']) @ enc k) @ enc [':']) @ enc v == prior @ member v k)
    by (LC.canon [`%member])

// A lemma that is not of the form `f .. (x @ y) == f .. x @ f .. y` is refused by name.
[@@expect_failure [228]]
let not_a_law (x y: list int) =
  assert (x @ y == x @ y) by (LC.canon [`%FStar.List.Tot.Properties.append_assoc])

(* ------------------------------------------------------------------------ *)
(* reshape, on a resource that holds a list                                  *)
(* ------------------------------------------------------------------------ *)

/// Any function from the list to an `slprop` will do, `pts_to` itself included.
ghost fn rebracket_pts_to (r: R.ref (list int)) (p x y: list int)
  requires R.pts_to r ((p @ x) @ y)
  ensures R.pts_to r (p @ (x @ y))
{
  LR.reshape (R.pts_to r) [] (p @ (x @ y));
}

/// A predicate in the shape of a writer's: the resource is the key Pulse matches on, so
/// two facts about it are matched by proving their contents equal.
let holds ([@@@mkey] r: R.ref (list int)) (c: list int) : slprop = R.pts_to r c

ghost fn rebracket (r: R.ref (list int)) (p x y z: list int)
  requires holds r (((p @ x) @ y) @ z)
  ensures holds r (p @ (x @ (y @ z)))
{
  LR.reshape (holds r) [] (p @ (x @ (y @ z)));
}

ghost fn through_map (r: R.ref (list int)) (g: int -> int) (p x y: list int)
  requires holds r ((p @ L.map g x) @ L.map g y)
  ensures holds r (p @ L.map g (x @ y))
{
  LR.reshape (holds r) [] (p @ L.map g (x @ y));
}

// A wrong target is rejected, not assumed. Pulse reports the failed tactic as a failed
// pure property (error 17).
[@@expect_failure [17]]
ghost fn wrong_target (r: R.ref (list int)) (p x y: list int)
  requires holds r ((p @ x) @ y)
  ensures holds r (p @ (y @ x))
{
  LR.reshape (holds r) [] (p @ (y @ x));
}
