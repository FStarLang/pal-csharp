module Pulse.Lib.CSharp.ListCanon

/// `canon`: prove an equation between lists that holds by associativity of append, the
/// empty list, and functions that distribute over append.
///
/// This is the proof step behind a ghost statement that re-bracket or re-split list
/// contents. A method that appends `encode k`, then `encode v`, to a list-valued resource
/// ends with `(((p @ encode k) @ encode v)`, while its contract says `p @ encode (k @ v)`.
/// The two are equal, and the SMT solver can prove them equal given the right instances of
/// `append_assoc` and of the distributing lemma, but it must find those instances among
/// every term in the context. The cost of that search grows quickly with the number of
/// parts, and an `append_assoc` pattern that fires on its own output does not terminate.
/// `canon` replaces the search with a computation: both sides are reduced to a normal form
/// by a function whose correctness is proved once, below, and the sides are equal when the
/// normal forms are. It issues no SMT query. This is the technique of
/// `FStar.Tactics.CanonMonoid`, with a node (`Hom`) for functions that distribute over
/// append, which `canon_monoid` has no place for; see `doc/list-canon.md`.
///
/// Nothing here is specific to a predicate, a writer or an encoding. A client opts in:
///
///   * `[@@canon_law]` on a lemma `f .. (x @ y) == f .. x @ f .. y` makes every later
///     `canon` call use it, the way Lean marks a lemma `@[simp]`;
///   * `canon [`%law]` uses that lemma for one call (Lean's `simp [law]`);
///   * `canon [`%def]` unfolds a definition first (Lean's `simp [def]`).
///
/// Two laws ship, with the names Lean uses: `map_append` and `flatMap_append`. A function
/// defined by `L.map` or `L.concatMap` is pushed through append only once it is unfolded,
/// because a law applies where its function is the head symbol of the term, as it does in
/// `simp`.
///
/// What is decided: `lhs == rhs` where each side is built from `@`, `[]`, the functions
/// that have a law, and atoms (any other term). Atoms are compared as terms, so
/// `x @ y == y @ x` is rejected: append is not commutative. Not covered: laws with
/// premises, laws on functions that change the element type, and equations between
/// literals such as `['a'] @ ['b'] == ['a'; 'b']`.
///
/// The tactic is used from a `by` clause, or through `Pulse.Lib.CSharp.ListReshape` for a
/// resource that holds a list.

module L = FStar.List.Tot.Base
module LP = FStar.List.Tot.Properties
open FStar.Ghost
open FStar.Tactics.V2

/// The attribute that opts a lemma in for every `canon` call.
irreducible let canon_law : unit = ()

/// `f` distributes over append.
unfold let distributes (#a: Type0) (f: list a -> list a) : prop =
  forall (x y: list a). f (L.append x y) == L.append (f x) (f y)

(* ------------------------------------------------------------------------ *)
(* laws the library ships                                                    *)
(* ------------------------------------------------------------------------ *)

[@@canon_law]
let map_append (#a: Type0) (g: a -> a) (x y: list a)
  : Lemma (L.map g (L.append x y) == L.append (L.map g x) (L.map g y)) =
  LP.map_append g x y

/// Lean's `flatMap_append`.
[@@canon_law]
let rec flatMap_append (#a: Type0) (g: a -> list a) (x y: list a)
  : Lemma (ensures L.concatMap g (L.append x y) == L.append (L.concatMap g x) (L.concatMap g y))
          (decreases x) =
  match x with
  | [] -> ()
  | h :: t ->
    flatMap_append g t y;
    LP.append_assoc (g h) (L.concatMap g t) (L.concatMap g y)

(* ------------------------------------------------------------------------ *)
(* reflected syntax                                                          *)
(* ------------------------------------------------------------------------ *)

/// The terms `canon` reads off a goal. Atoms are erased so that ghost values can appear.
noeq type exp (a: Type0) =
  | Empty : exp a
  | Atom : erased (list a) -> exp a
  | App : exp a -> exp a -> exp a
  | Hom : f: (list a -> list a) -> exp a -> exp a

let rec denote (#a: Type0) (e: exp a) : GTot (list a) =
  match e with
  | Empty -> []
  | Atom x -> reveal x
  | App e1 e2 -> L.append (denote e1) (denote e2)
  | Hom f e1 -> f (denote e1)

/// Every function the term pushes through append distributes. The tactic proves this side
/// condition with the laws. It is not carried in the term: a proof inside a term is
/// re-checked by the solver whenever the term is checked again.
let rec homs_ok (#a: Type0) (e: exp a) : prop =
  match e with
  | Empty -> True
  | Atom _ -> True
  | App e1 e2 -> homs_ok e1 /\ homs_ok e2
  | Hom f e1 -> distributes f /\ homs_ok e1

(* ------------------------------------------------------------------------ *)
(* normal form                                                               *)
(* ------------------------------------------------------------------------ *)

/// A flat list of leaves. A leaf is one atom under the functions applied to it, outermost
/// first.
let rec apply_all (#a: Type0) (fs: list (list a -> list a)) (x: list a)
  : Tot (list a) (decreases fs) =
  match fs with
  | [] -> x
  | f :: rest -> f (apply_all rest x)

let leaf_denote (#a: Type0) (l: list (list a -> list a) & erased (list a)) : GTot (list a) =
  apply_all (fst l) (reveal (snd l))

let rec ldenote (#a: Type0) (ls: list (list (list a -> list a) & erased (list a)))
  : GTot (list a) =
  match ls with
  | [] -> []
  | l :: rest -> L.append (leaf_denote l) (ldenote rest)

let rec lapp (#t: Type) (xs ys: list t) : list t =
  match xs with
  | [] -> ys
  | x :: rest -> x :: lapp rest ys

let rec bump (#a: Type0) (f: list a -> list a)
    (ls: list (list (list a -> list a) & erased (list a)))
  : list (list (list a -> list a) & erased (list a)) =
  match ls with
  | [] -> []
  | (fs, x) :: rest -> (f :: fs, x) :: bump f rest

let rec flatten (#a: Type0) (e: exp a) : list (list (list a -> list a) & erased (list a)) =
  match e with
  | Empty -> []
  | Atom x -> [([], x)]
  | App e1 e2 -> lapp (flatten e1) (flatten e2)
  | Hom f e1 -> bump f (flatten e1)

(* ------------------------------------------------------------------------ *)
(* correctness, proved once for every client                                 *)
(* ------------------------------------------------------------------------ *)

/// A function that distributes maps `[]` to `[]`: `f [] == f [] @ f []`, so `f []` is empty.
/// A client never states this.
let nil_of_distributes (#a: Type0) (f: list a -> list a)
  : Lemma (requires distributes f) (ensures f [] == []) =
  LP.append_length (f []) (f []);
  assert (f (L.append [] []) == L.append (f []) (f []));
  match f [] with
  | [] -> ()
  | _ :: _ -> ()

let rec ldenote_lapp (#a: Type0) (xs ys: list (list (list a -> list a) & erased (list a)))
  : Lemma (ensures ldenote (lapp xs ys) == L.append (ldenote xs) (ldenote ys)) (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    ldenote_lapp rest ys;
    LP.append_assoc (leaf_denote x) (ldenote rest) (ldenote ys)

let rec ldenote_bump (#a: Type0) (f: list a -> list a)
    (xs: list (list (list a -> list a) & erased (list a)))
  : Lemma (requires distributes f) (ensures ldenote (bump f xs) == f (ldenote xs)) (decreases xs) =
  match xs with
  | [] -> nil_of_distributes f
  | x :: rest ->
    ldenote_bump f rest;
    assert (f (L.append (leaf_denote x) (ldenote rest)) ==
            L.append (f (leaf_denote x)) (f (ldenote rest)))

let rec flatten_correct (#a: Type0) (e: exp a)
  : Lemma (requires homs_ok e) (ensures denote e == ldenote (flatten e)) (decreases e) =
  match e with
  | Empty -> ()
  | Atom x -> LP.append_l_nil (reveal x)
  | App e1 e2 ->
    flatten_correct e1;
    flatten_correct e2;
    ldenote_lapp (flatten e1) (flatten e2)
  | Hom f e1 ->
    flatten_correct e1;
    ldenote_bump f (flatten e1)

/// Equal normal forms, and distributing functions, give equal terms.
let reflect (#a: Type0) (e1 e2: exp a)
    (_: squash (ldenote (flatten e1) == ldenote (flatten e2)))
    (_: squash (homs_ok e1 /\ homs_ok e2))
  : squash (denote e1 == denote e2) =
  flatten_correct e1;
  flatten_correct e2

(* ------------------------------------------------------------------------ *)
(* the tactic                                                                *)
(* ------------------------------------------------------------------------ *)

let head_name (t: term) : Tac string =
  match inspect t with
  | Tv_FVar fv -> implode_qn (inspect_fv fv)
  | Tv_UInst fv _ -> implode_qn (inspect_fv fv)
  | _ -> ""

let fv_term (name: string) : term = pack (Tv_FVar (pack_fv (explode_qn name)))

/// A lemma's statement. In this F*, a `Lemma` is `Tot` with result type `squash post`, and
/// the effect the user wrote is `source_effect_name`.
let lemma_post (law: term) : Tac (option term) =
  let _, c = collect_arr_ln_bs (tc (top_env ()) law) in
  let cv = inspect_comp c in
  let src = implode_qn cv.source_effect_name in
  if src <> "FStar.Pervasives.Lemma" && src <> "Prims.Lemma" then None
  else
    let post = match inspect cv.result_typ with
      | Tv_Refine _ r -> r
      | _ -> cv.result_typ in
    let hd, args = collect_app_ln post in
    if head_name hd = `%squash
    then (match args with [(p, _)] -> Some p | _ -> Some post)
    else Some post

let is_append (t: term) : Tac bool =
  let n = head_name (fst (collect_app_ln t)) in
  n = `%L.append || n = `%L.op_At

let rec last_explicit (args: list argv) : option term =
  match args with
  | [] -> None
  | [(x, Q_Explicit)] -> Some x
  | [_] -> None
  | _ :: rest -> last_explicit rest

let as_eq (t: term) : Tac (option (term & term)) =
  let hd, args = collect_app_ln t in
  if head_name hd = `%eq2
  then (match args with [_; (l, _); (r, _)] -> Some (l, r) | _ -> None)
  else None

/// The function symbol a law distributes, read from `f .. (x @ y) == _ @ _`; the empty
/// string if the statement has another shape.
let law_head (law: term) : Tac string =
  match lemma_post law with
  | Some post ->
    (match as_eq post with
     | Some (lhs, rhs) ->
       let hd, args = collect_app_ln lhs in
       let name = head_name hd in
       (match last_explicit args with
        | Some x ->
          if name <> "" && name <> `%L.append && name <> `%L.op_At && is_append x && is_append rhs
          then name else ""
        | None -> "")
     | _ -> "")
  | None -> ""

/// Splits the names a client passed into lemmas (laws) and definitions (to unfold).
let rec split_names (names: list string) : Tac (list term & list string) =
  match names with
  | [] -> ([], [])
  | n :: rest ->
    let laws, defs = split_names rest in
    let t = fv_term n in
    match lemma_post t with
    | Some _ -> (t :: laws, defs)
    | None -> (laws, n :: defs)

/// Proves the current goal `distributes f` with `law`; fails if the law does not apply.
let use_law (law: term) : Tac unit =
  focus (fun () ->
    norm [delta_only [`%distributes]];
    let _ = forall_intros () in
    apply_lemma law;
    match goals () with
    | [] -> ()
    | _ -> fail "law has premises")

/// Whether `law` proves `distributes f`. The proof state is restored either way.
let law_applies (a f law: term) : Tac bool =
  let gs = goals () in
  let sgs = smt_goals () in
  let r = catch (fun () ->
      let u = fresh_uvar (Some (`(squash (distributes #(`#a) (`#f))))) in
      unshelve u;
      use_law law) in
  set_goals gs;
  set_smt_goals sgs;
  Inr? r

let rec lookup_fn (f: term) (seen: list (term & term)) : Tac (option term) =
  match seen with
  | [] -> None
  | (g, law) :: rest -> if term_eq f g then Some law else lookup_fn f rest

/// The law that proves `f` distributes. Each distinct `f` is checked once per call.
let rec find_law (cache: tref (list (term & term))) (a f: term) (name: string)
    (laws: list (string & term)) : Tac (option term) =
  match lookup_fn f (read cache) with
  | Some law -> Some law
  | None ->
    match laws with
    | [] -> None
    | (h, law) :: rest ->
      if h = name && law_applies a f law
      then (write cache ((f, law) :: read cache); Some law)
      else find_law cache a f name rest

let rec init_last (#t: Type) (xs: list t) : option (list t & t) =
  match xs with
  | [] -> None
  | [x] -> Some ([], x)
  | x :: rest ->
    match init_last rest with
    | Some (i, l) -> Some (x :: i, l)
    | None -> None

let rec reify_exp (cache: tref (list (term & term))) (a: term) (laws: list (string & term))
    (t: term) : Tac term =
  let hd, args = collect_app_ln t in
  let name = head_name hd in
  let atom () = mk_e_app (`Atom) [mk_e_app (`hide) [t]] in
  if name = `%L.append then
    match args with
    | [_; (x, Q_Explicit); (y, Q_Explicit)] ->
      mk_e_app (`App) [reify_exp cache a laws x; reify_exp cache a laws y]
    | _ -> atom ()
  else if name = `%Prims.Nil then `Empty
  else
    match init_last args with
    | Some (init, (x, Q_Explicit)) ->
      let f = mk_app hd init in
      (match find_law cache a f name laws with
       | Some _ -> mk_e_app (`Hom) [f; reify_exp cache a laws x]
       | None -> atom ())
    | _ -> atom ()

/// Proves the unfolded `homs_ok e1 /\ homs_ok e2`. Each conjunct is a `distributes f`
/// already proved once, and is closed by that hypothesis.
let rec try_hyps (hyps: list binding) : Tac unit =
  match hyps with
  | [] -> fail "canon: a function was pushed through append without a law"
  | h :: rest -> or_else (fun () -> exact (binding_to_term h)) (fun () -> try_hyps rest)

let rec solve_homs (hyps: list binding) : Tac unit =
  match term_as_formula (cur_goal ()) with
  | And _ _ -> split (); solve_homs hyps; solve_homs hyps
  | True_ -> trivial ()
  | _ -> try_hyps hyps

let list_elem (ty: term) : Tac term =
  let ty = norm_term [delta; hnf; weak] ty in
  let hd, args = collect_app_ln ty in
  if head_name hd = `%Prims.list
  then (match args with [(a, _)] -> a | _ -> fail "canon: unexpected list type")
  else fail ("canon: not an equation between lists: " ^ term_to_string ty)

/// Proves the goal `lhs == rhs`, an equation between lists, by computation and the laws.
/// `names` are laws and definitions as described above; laws tagged `[@@canon_law]` are
/// always in effect. Fails if the normal forms differ.
let canon (names: list string) : Tac unit =
  let named_laws, defs = split_names names in
  let tagged = map (fun fv -> pack (Tv_FVar fv)) (lookup_attr (`canon_law) (top_env ())) in
  let laws = map (fun law -> (law_head law, law)) (L.append named_laws tagged) in
  iter (fun law ->
      if law_head law = ""
      then fail ("canon: " ^ term_to_string law ^
                 " is not of the form f .. (x @ y) == f .. x @ f .. y"))
    named_laws;
  norm [delta_only (`%L.op_At :: defs)];
  match term_as_formula (cur_goal ()) with
  | Comp (Eq (Some ty)) lhs rhs ->
    let a = list_elem ty in
    let cache = alloc [] in
    let e1 = reify_exp cache a laws lhs in
    let e2 = reify_exp cache a laws rhs in
    // One proof per distinct function pushed through append.
    let hyps = map (fun (f, law) ->
        let b = tcut (`(squash (distributes #(`#a) (`#f)))) in
        flip ();
        use_law law;
        b)
      (read cache) in
    let h = tcut (`(squash (denote #(`#a) (`#e1) == denote #(`#a) (`#e2)))) in
    norm_binding_type [delta_only [`%denote]; zeta; iota] h;
    exact (binding_to_term h);
    apply (`reflect);
    // The two sides have the same normal form.
    norm [delta_only [`%flatten; `%lapp; `%bump; `%ldenote; `%leaf_denote; `%apply_all;
                      `%fst; `%snd]; zeta; iota; primops];
    trefl ();
    // Every function pushed through append distributes.
    norm [delta_only [`%homs_ok]; zeta; iota; simplify];
    solve_homs hyps
  | _ -> fail "canon: goal is not an equality"
