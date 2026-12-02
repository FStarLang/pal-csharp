module Pulse.Lib.CSharp.Assumptions

open FStar.SizeT { fits, fits_u32, fits_u64, fits_u32_implies_fits }

/// Axioms about the platform pal-csharp targets. Each one is a fact about the
/// CLR, not a convenience: if any is wrong, verified programs are unsound.

/// The CLR requires a 32-bit or 64-bit address space, and `Span<T>` indices are
/// at least 32 bits wide, so `size_t` admits every 32-bit unsigned value.
assume SizeTFitsU32 : fits_u32

/// Exposed with an SMTPat so `size_t`-fits goals arising from the `int`/`size_t`
/// index bridge (`Pulse.Lib.CSharp.Casts.idx`) discharge automatically.
let sizet_fits_u32_pat (x:int)
  : Lemma
    (requires 0 <= x /\ x < FStar.UInt.max_int 32)
    (ensures fits x)
    [SMTPat (fits x)]
  = fits_u32_implies_fits x

/// `System.Array.Length` has type `int`, so no CLR array can hold more than
/// `Int32.MaxValue` elements. This is what lets `a.Length` be translated
/// without a representability side condition.
let max_array_length : nat = pow2 31 - 1

/// R9.13. **The dynamic-type assumption.** A CLR reference denotes the object it was
/// made from: an upcast changes only the static type, and recovering the object yields
/// the one that was stored.
///
/// `FStar.Dyn.undyn` models the recovery but ships in `Dv` with no equation relating its
/// result to its argument, and no such equation is provable, since `Dv` results cannot be
/// equated in specifications. So the recovery has to be assumed, and this is the whole of
/// what §9's encoding assumes beyond F*'s own logic.
///
/// Stated in `stt` rather than `stt_div` deliberately (F30b): in `stt_div` every
/// postcondition is inhabited by a computation that hangs, so the axiom would say nothing
/// at all. Here it says exactly one thing beyond what F\* can prove -- that the recovery
/// terminates and is faithful -- which is what the CLR object header is for. Termination
/// is safe to claim because the caller must already hold the value it recovers, at its
/// type: a knot through `recover` would need a witness whose type mentions itself, which
/// positivity rejects. `try_recover`, below, needs no such witness, and is divergent.
///
/// It does **not** imply injectivity of `FStar.Dyn.mkdyn`: each `recover` is a separate
/// computation, and `ShapeHierarchy.fst` §3 pins the injectivity F\* will not give.
val recover (#a: Type u#a) (#x: FStar.Ghost.erased a)
            (d: FStar.Dyn.dyn { d == FStar.Dyn.mkdyn (FStar.Ghost.reveal x) })
  : Pulse.Lib.Core.stt a Pulse.Lib.Core.emp (fun y -> Pulse.Lib.Core.pure (y == FStar.Ghost.reveal x))

/// R9.22. **The runtime type test.** `x is A` compares the runtime type in `x`'s object
/// header with `A`. The test is modelled as a recovery at a type `a` that may fail: on
/// success the stored value is returned at `a`, and `a` is the type it was stored at; on
/// failure nothing is learnt. `None -> True` is deliberate, so F\*'s inability to refute a
/// type equality never turns an unknown dynamic type into a failed test.
///
/// Stated in `stt_div`, unlike `recover` (doc/divergence-plan.md D3). It needs no witness at
/// `a`, so it can ask for a function type at which a function was stored *after* the
/// question was posed, which ties a Landin knot through the heap: in `stt` that knot is a
/// "terminating" function that loops (`test/pulse_facts/DivergenceFacts.fst` §1). So code
/// that tests a type is `divergent fn`, and its contract is partial correctness.
///
/// Consistency: the always-`None` computation inhabits this signature
/// (`test/pulse_facts/OpenWorldCastFacts.fst`, `try_recover_never`). Faithfulness is an
/// obligation on the caller: the translation calls it only where the CLR test succeeding
/// implies `a == b` in the model (doc/translation.md R9.22), which relies on the CLR keeping
/// generic type arguments at runtime. Like C#'s `is`, it breaks parametricity for code that
/// performs type tests; F\*'s logic does not assume parametricity.
val try_recover (#a: Type u#a) (#b: Type u#a) (#x: FStar.Ghost.erased b)
                (d: FStar.Dyn.dyn { d == FStar.Dyn.mkdyn (FStar.Ghost.reveal x) })
  : Pulse.Lib.Core.stt_div (option a) Pulse.Lib.Core.emp
      (fun r -> Pulse.Lib.Core.pure (match r with
        | Some y -> a == b /\ y === FStar.Ghost.reveal x
        | None -> True))
