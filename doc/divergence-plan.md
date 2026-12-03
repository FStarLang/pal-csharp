# Total and divergent definitions in Palcs

Pulse distinguishes `stt`, computations that terminate, from `stt_div`, computations that
may not. Palcs today emits only `stt`, so it can only express code it can show to terminate.
It refuses a loop or recursion without a measure (R5.9, R10.7), and it states its runtime
type test in `stt` (R9.22). This plan makes the distinction part of Palcs. Every definition
is either **total** or **divergent**, and code that is legitimately divergent says so.

Concurrency will need this distinction anyway: lock acquisition, spinning and `par` with
unbounded waits are `stt_div` in Pulse.

## Goal and invariants

* A total definition's verified contract includes termination. A divergent definition's
  contract is partial correctness: if it returns, the postcondition holds.
* **No representation tricks.** Palcs uses only Pulse's public `stt`, `stt_div`, `fn` and
  `divergent fn`. It never relies on the fact that `stt` and `stt_div` share a
  representation in today's PulseCore (`stt = stt_div = I.stt`). In particular it does not
  coerce `unit -> Dv (stt …)` to `stt` through `I.hide_div`. Everything must therefore check
  unchanged on a Pulse whose `stt` is genuinely total.
* Totality flows one way. Divergent code may call total code. Total code may not call
  divergent code. Pulse enforces this: "Cannot compose computations in this divergent
  block". Palcs reports it first, at the C# call, with a fix.
* The executable algorithms do not change, and no total contract is weakened.

## Why the runtime type test is divergent

`test/pulse_facts/DivergenceFacts.fst` makes this concrete.

* **The gap today (§1).** R9.22's `try_recover` is in `stt`, so it claims to terminate. It
  needs no witness at the recovered type, so it rebuilds Landin's knot through the heap:
  1. a box holds a `dyn`;
  2. a function reads the box, type-tests the value back to the function's own type, and
     calls it on the same box.

  `knot_today` is a terminating `fn` that never returns on the CLR, because the test
  succeeds every time. The logic stays consistent: the always-`None` computation inhabits
  R9.22. What breaks is the termination claim, which becomes a real claim once `stt` is
  total.
* **Palcs's own use rebuilds it.** Palcs asks only `u: unit { built ob }`, but that oracle
  together with R9.13's `recover` has the power of the general `try_recover`
  (`self_apply_oracle`, also verified as a total `fn`).
* **The discipline (§2).** In `stt_div` the test is free in the logic, because a
  computation that never returns inhabits it (`try_recover_never`). The knot is still
  expressible, but only as a `divergent fn`, and divergent code can still call total code.
  `DivergenceControl.fst` is the converse, and the Makefile checks that Pulse rejects it.
* **`recover` stays total.** R9.13 needs a witness at the recovered type. A knot would need
  a witness whose type mentions the invariant that holds it, which positivity rejects.

### Ownership does not make the type test total

A tempting middle ground: a total test that demands the tested object's ownership at its
root type and passes it on at the recovered class. The idea is that a knot would need an
object whose ownership contains itself, which a finite heap cannot hold. That argument is
wrong, because the knot runs through code, not through ownership. Two studies in
`test/pulse_facts` close it as terminating `fn`s:

* `OwnedCastFacts.fst` demands a fraction. `K` holds a `D` whose slot casts its argument
  to `K`, splits it, and calls the slot in `K`'s field with the other half. The fractions
  halve forever.
* `OwnedCastFull.fst` demands full ownership. The slot reads its code out of `K`'s field,
  closes `K` again whole, and calls that code on a fresh receiver. Code read from the heap
  is a duplicable value.

So the test stays in `stt_div`. A trusted annotation that treats it as total would be a
termination assumption about the program. On a Pulse whose `stt` is total and adequate,
such an assumption at a site that is in fact a knot would let F* derive `False`.

## Milestones

**D0. Study.** Done. `DivergenceFacts.fst` and `DivergenceControl.fst`, both checked by
`test/pulse_facts/Makefile`.

**D1. Surface and emission.** Done: `test/partial_correctness`, `TotalCallsDivergent.cs`, R5.9a.
The statement form `Pal.Divergent()` was dropped: divergence is a property of a method's
contract, so it belongs with the contract.
* Add a `[Divergent]` attribute to `Pal.Annotations`. It means "partial correctness".
* Record `Divergent` on `IrMethod`.
* Emit `divergent fn` or `divergent fn rec` (`PulseEmitter.cs` near line 2410).
* In a divergent method, a loop or recursion without a measure is allowed: R5.9 and R10.7's
  refusal (PALCS0568, and the loop-measure error in `Normalize.cs`) becomes a hint. A
  measure that is given is still checked.
* Add a new error for a total method that calls a divergent one, naming the callee and
  suggesting `[Divergent]`.
* Tests:
  - a divergent `while (true)` server loop;
  - a divergent unmeasured recursion;
  - a total caller rejected by the new diagnostic;
  - a divergent caller of total code accepted.

**D2. Divergence in contracts that are dispatched.** Done: R5.9a, PALCS0598,
`test/partial_correctness/Slots.cs` (root, intermediate and leaf classes, total and
divergent overrides, a throwing slot) and `DivergentOverridesTotal.cs`. Interfaces are not
yet dispatched (R14.1 refuses constrained type parameters); they are revisited when they
become dispatchable.
* A virtual, abstract or interface member's divergence is part of its contract, so a vtable
  slot is typed `stt` or `stt_div` accordingly.
* Liskov substitution goes one way. An override of a divergent member may be total, since a
  total computation is lifted into `stt_div`. An override of a total member may not be
  divergent.
* Dispatch through a divergent slot is divergent.
* Library and `[PulseBody]` callees declare their effect. Palcs reads it from the Pulse
  signature it already emits or references.

**D3. Move R9.22 to `stt_div`.** Done: R9.22, PALCS0597, `TypeTestNotDivergent.cs`; the
`TypeTestClients` in `test/generic_hierarchy` and `test/generic_hierarchy_client` are
`[Divergent]`. The existing cast diagnostics cases stop before the test is lowered, so they
are unchanged.
* Restate `Pulse.Lib.CSharp.Assumptions.try_recover` in `stt_div`. It then needs no
  logical trust, only extraction faithfulness: the extracted code must be the CLR test.
* The emitted `class_*__try_from_*` functions become `divergent fn`, so `is`, `as` and
  type patterns on a hierarchy are divergent, and their callers must be `[Divergent]`.
* Update:
  - R9.22 in `doc/translation.md`, and the docstrings in `Assumptions.fsti` and
    `OpenWorldCastFacts.fst`;
  - the diagnostics cases that cast (`TypeTest*`, `Enumerable*Cast*`, `AliasPatternUpcast`).
* Turn `DivergenceFacts.fst` §1 into a historical note.
* R9.13 (`recover`) stays in `stt`. Its comment drops "terminates and is faithful" and
  says why it stays total.

**D4. Virtual lending (generic-dispatch-plan M4).**
* Done (option 4): `translation.md` R9.27, `test/virtual_lending`.
* Until positive `stt` is available upstream, use the `Dv`-guarded knot (option 4,
  `VirtualLendFacts.fst`). Its elimination is `hide_div`, so the views are divergent
  members (D2), and only code that dispatches through them is divergent.
* Once `stt` and `stt_div` carry `[@@@strictly_positive]` on their result type and post
  (option 5, `test/pulse_facts/upstream/`), make the views total. The same C# is then total
  with no change to callers' code.

**D5. Concurrency.** Locks, `par` and anything that waits are divergent. D1 and D2 are
what they need. Out of scope here.

## Compatibility with a total `stt`

* D1–D4 use only the public effects, so they check both on today's Pulse and on a Pulse
  whose `stt` is total.
* The one thing that would stop working on a total `stt` is a coercion from `Dv` into
  `stt`, which this plan forbids.
* Today a total `fn` is total only by Pulse's own termination checks (`decreases` on loops
  and recursion) together with the axioms Palcs states in `stt`. D3 removes the one such
  axiom that does not terminate.
