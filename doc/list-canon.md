# ListCanon: design notes

How `Pulse.Lib.CSharp.ListCanon` and `ListReshape` are built, what they cannot do, and
what building them taught. To *use* them, read "Re-bracketing a list" in the guide
([`ghost.rst`](ghost.rst)). This page is for people changing the library.

---

## 1. The problem, and what the fix costs

A ghost statement that restates what a list-valued resource holds often needs
`(c @ f x) @ f y == c @ f (x @ y)`: associativity of `@`, plus a function `f` that
distributes over it. The solver can prove this, but only by finding the right instances of
`append_assoc` and of `f`'s law among every term in context. In the case that motivated the
library, a method appending several encoded parts, that search timed out, and the way out
was a hand-written re-bracketing lemma tied to the implementation: change the method and
the lemma is re-written and re-verified.

`canon` replaces the search with a computation and issues no solver query. Measured on F*
nightly-2026-12-11, wall clock including about 0.65 s of F* start-up: 16, 32 and 64 appended
parts take about 1.0, 1.5 and 4.1 s. The normaliser is interpreted, so growth is faster than
linear. More than 64 parts has not been measured.

## 2. Design choices

- **Reflection, proved once.** `canon` reads each side into `exp` (`Empty`, `Atom`, `App`,
  `Hom`), flattens it to a list of leaves (an atom under the functions applied to it), and
  applies `reflect`: equal flattened forms give equal terms. `flatten_correct` is proved in
  the module, so no per-client proof is generated or re-verified. As for any F* tactic, the
  kernel checks the result: a bug in the tactic can make it fail, not prove a false goal.
- **No proof inside the term.** `Hom f e` carries only `f`. A first version carried
  `squash (distributes f)` in the reflected term, and the solver re-checked it, and failed,
  whenever the term was checked again. `distributes f` is now a side goal, proved once per
  distinct `f` and closed by `exact` on a hypothesis. Closing it with `assumption` was
  slower (64 parts: 6.6 s against 4.2 s).
- **Laws match by head symbol.** A law `f .. (x @ y) == f .. x @ f .. y` applies where `f`
  is the head symbol of the term, as in Lean's `simp`. Matching by unification can unfold
  definitions and apply a law the author never named. So a definition built on `L.map` or
  `L.concatMap` needs ``canon [`%def]`` to unfold it first.
- **Opt-in, no interface to implement.** `[@@canon_law]` (Lean's `@[simp]`) enables a law
  for every call, and ``canon [`%law]`` for one call (Lean's `simp [h]`). A name that is not
  a lemma of that shape fails loudly rather than being ignored. A first version asked clients
  to implement a typeclass; it was dropped because it forces a declaration on every function,
  where the attribute leaves code that does not opt in untouched.
- **Ghost-safe.** Atoms are `erased` and `denote` is `GTot`, so ghost values can appear in
  a `with_tactic` inside a Pulse ghost statement. `reshape` is a `rewrite` guarded by
  `pure (with_tactic ...)`.
- **`f [] == []` is derived** from `distributes f` (`nil_of_distributes`), not asked of the
  client.

## 3. Limits

- Equality is decided up to associativity, the unit `[]`, and distributing functions only.
  `x @ y == y @ x` is rejected, correctly: append is not commutative (test `swapped`).
- Not supported: laws with premises, laws that change the element type, and literals.
  `['a'] @ ['b']` and `['a'; 'b']` are different atoms.
- Atoms are compared as terms (`trefl`), not by the solver. Two atoms that are equal only by
  a fact in the context are treated as different.
- The goal must be `==` between lists.
- Untested: more than 64 parts, and any F* version other than nightly-2026-12-11.

## 4. F* and Pulse facts to know when upgrading

| Fact (nightly-2026-12-11) | Where it matters |
|---|---|
| Reflection has no `C_Lemma`. A `Lemma` is `Tot` with result `squash post`; the effect the user wrote is `source_effect_name`. | `lemma_post` |
| `term_as_formula` returns `Unknown` for a lemma's `==`; match `eq2` directly. | `as_eq` |
| `@` outside `open FStar.List.Tot` warns (337), so the module writes `L.append`. | whole module |
| Pulse reports a failed `with_tactic` as error 17, without the tactic's own message. Plain F* reports 228. | negative tests |
| `[@@expect_failure [codes]]` needs each listed code exactly once. | `ListCanonFacts.fst` |

After an F* bump, `lemma_post` and `as_eq` are the likeliest first breakages, and
`test/pulse_facts/ListCanonFacts.fst` will show them.

## 5. Not done

- No translator change: palcs does not emit `reshape` calls, so they are written by hand in
  ghost code.
- `Pulse.Lib.CSharp.List` declares `append_assoc` with an ambient `SMTPat`, which applies to
  anyone who opens that module, `canon` user or not. It is left as is here; making it opt-in
  would be a separate change.
