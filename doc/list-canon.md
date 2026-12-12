# ListCanon: design notes

Why `Pulse.Lib.CSharp.ListCanon` and `ListReshape` are built the way they are, what they
cannot do, and what building them taught. To *use* them, read "Re-bracketing a list" in the
guide ([`ghost.rst`](ghost.rst)).

---

## 1. The problem, and what the fix costs

A ghost statement that restates what a list-valued resource holds often needs
`(c @ f x) @ f y == c @ f (x @ y)`: associativity of `@`, plus a function `f` that
distributes over it. The solver can prove this, but only by finding the right instances of
`append_assoc` and of `f`'s law among every term in context. In the case that motivated the
library, a method appending several encoded parts, that search timed out, and the way out
was a hand-written re-bracketing lemma tied to the implementation: change the method and
the lemma is re-written and re-verified.

`canon` replaces the search with a computation and issues no solver query. About 4 s for
64 appended parts, including about 0.65 s of F* start-up (section 3 has the numbers). The
normaliser is interpreted, so growth is faster than linear. More than 64 parts has not
been measured.

## 2. Design choices

- **Reflection, proved once.** `canon` reads each side into `exp` (`Empty`, `Atom`, `App`,
  `Hom`), flattens it to a list of leaves (an atom under the functions applied to it), and
  applies `reflect`: equal flattened forms give equal terms. `flatten_correct` is proved in
  the module, so no per-client proof is generated or re-verified. As for any F* tactic, the
  kernel checks the result: a bug in the tactic can make it fail, not prove a false goal.
- **No proof inside the term.** `Hom f e` carries only `f`: a `squash (distributes f)` carried
  in the reflected term was re-checked by the solver, and failed, whenever the term was
  checked again. `distributes f` is a side goal, proved once per distinct `f` and closed by
  `exact` on a hypothesis (`assumption` was slower: 6.6 s against 4.2 s at 64 parts).
- **Laws match by head symbol.** A law `f .. (x @ y) == f .. x @ f .. y` applies where `f`
  is the head symbol of the term, as in Lean's `simp`. Matching by unification can unfold
  definitions and apply a law the author never named. So a definition built on `L.map` or
  `L.concatMap` needs ``canon [`%def]`` to unfold it first.
- **Opt-in, no interface.** `[@@canon_law]` (Lean's `@[simp]`) enables a law for every call,
  ``canon [`%law]`` for one call (`simp [h]`). A name that is not a law fails loudly. A first
  version asked clients to implement a typeclass; it was dropped, as it forces a declaration
  on every function.
- **Ghost-safe.** Atoms are `erased` and `denote` is `GTot`, so ghost values can appear in a
  `with_tactic` inside a Pulse ghost statement (`reshape` is a `rewrite` guarded by
  `pure (with_tactic ...)`). `f [] == []` is derived (`nil_of_distributes`), not asked of
  the client.

## 3. Relation to F*'s own canonicalizers

`canon` is the technique of `FStar.Tactics.CanonMonoid` (reflect into `Unit | Var | Mult`,
flatten, prove correctness once) with one more node, `Hom`, for a function that distributes
over `@`. It is not built on `canon_monoid`, because that tactic could not do this job in
the pinned F*. The goal measured is `c @ enc x1 @ ... @ enc xn == c @ enc (x1 @ ... @ xn)`,
with `enc` a `concatMap` and its law; single runs, wall clock, F* nightly-2026-12-11:

| Approach | Result |
|---|---|
| `canon_monoid` alone | fails: `enc (x @ y)` is one opaque variable (tested at 2 parts) |
| `l_to_r [law]` once, then `canon_monoid` | 2 parts pass; fails from 3, as one pass rewrites only the outermost match |
| `l_to_r [law]` n times, then `canon_monoid` | 3, 6, 8, 12 parts: 1.0, 1.6, 2.1, 6.9 s; fails at 14 and 16 |
| `canon_monoid` on associativity alone, no function | 12 variables pass; fails at 14 and above |
| `canon` | 12, 16, 32, 64 parts: 1.0, 1.1, 1.7, 4.4 s |

On failure F* prints a goal where `@` has been unfolded into nested `match` terms inside one
`Var`: `reification` did not recognise `mult`, and the solver is left the equation. Why this
depends on size was not traced. `canon_monoid` also needs a `monoid (list a)`, with its laws
proved, in each client. `CanonCommMonoid` and `CanonCommSemiring` assume commutativity,
which `@` lacks. Fixing `canon_monoid` upstream, with a node for distributing functions,
would be a better home than a parallel tactic; this PR does not touch F*.

## 4. Limits

- Decides equality up to associativity, `[]` and distributing functions only. `x @ y == y @ x`
  is rejected, correctly (test `swapped`).
- Unsupported: laws with premises or that change the element type, and literals
  (`['a'] @ ['b']` and `['a'; 'b']` are different atoms). Atoms are compared as terms
  (`trefl`), not by the solver.
- The goal must be `==` between lists. Untested: more than 64 parts, other F* versions.

## 5. F* and Pulse facts to know when upgrading

| Fact (nightly-2026-12-11) | Where it matters |
|---|---|
| Reflection has no `C_Lemma`. A `Lemma` is `Tot` with result `squash post`; the effect the user wrote is `source_effect_name`. | `lemma_post` |
| `term_as_formula` returns `Unknown` for a lemma's `==`; match `eq2` directly. | `as_eq` |
| `@` outside `open FStar.List.Tot` warns (337), so the module writes `L.append`. | whole module |
| Pulse reports a failed `with_tactic` as error 17, without the tactic's own message. Plain F* reports 228. | negative tests |
| `[@@expect_failure [codes]]` needs each listed code exactly once. | `ListCanonFacts.fst` |

After an F* bump, `lemma_post` and `as_eq` are the likeliest first breakages, and
`test/pulse_facts/ListCanonFacts.fst` will show them.

## 6. Not done

- No translator change: `reshape` calls are written by hand in ghost code.
- `Pulse.Lib.CSharp.List` declares `append_assoc` with an ambient `SMTPat` for everyone who
  opens it, `canon` user or not. Left as is; making it opt-in is a separate change.
