module

public import Model.Quantum.SufCma
public import Proof.Transfer.QueryCost
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.EvalDist.ProbabilityBounds

@[expose] public section

/-!
# A typed classical adversary as a byte-level one, stopped at the signing limit

A classical adversary over oracles `W` and a typed signing oracle `M →ₒ Option Sig` becomes one
over `W` and the byte-level signing port `Req →ₒ Resp` of `QuantumGame` (`lift`): queries to `W`
are passed on, a request `m` is asked as `encM m` and its answer decoded by `decR`, the result is
encoded by `encF`. After `n` requests the next request is not asked: the program stops with
`dummy` instead. So every path asks at most `n` requests (`lift_signing`) and no more of the other
queries than the typed program (`lift_cost`).

`prEvent_lift` compares the two signing phases. The typed one logs `(m, sign m)`; the byte-level one
is any run `run` that logs `(r, signB r)` after a given log, as `Embedding.classicalRunFrom` does.
If `signB (encM m)` is the encoding `encR (sign m)` and decodes back to `sign m`, an event `P` of the
typed phase that fails beyond `n` requests and agrees with an event `Q` of the byte phase on the
encoded transcripts of at most `n` requests, where `Q` fails on `dummy`, has the probability of `Q`.

Without the cutoff (`liftAll`) every request is asked, and any two events that agree on all encoded
transcripts have the same probability (`prEvent_liftAll`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.RomClassical

open Model Transfer

variable {ι : Type} {W : OracleSpec.{0, 0} ι} {M Sig α : Type}

/-! ## The typed signing phase -/

/-- The typed signing phase: `W` passed on, each request answered by `sign` and logged. -/
abbrev phase (sign : M → Option Sig) (oa : OracleComp (W + (M →ₒ Option Sig)) α) :
    OracleComp W (α × QueryLog (M →ₒ Option Sig)) :=
  (simulateQ
    (QueryImpl.ofLift W (WriterT (QueryLog (M →ₒ Option Sig)) (OracleComp W)) +
    QueryImpl.withLogging (spec := M →ₒ Option Sig) fun m ↦ (pure (sign m) : OracleComp W _)) oa).run

theorem phase_pure (sign : M → Option Sig) (a : α) :
    phase (W := W) sign (pure a) = pure (a, []) := by
  simp [phase]

theorem phase_query_bind_inl (sign : M → Option Sig) (t : ι)
    (k : W.Range t → OracleComp (W + (M →ₒ Option Sig)) α) :
    phase sign (liftM ((W + (M →ₒ Option Sig)).query (.inl t)) >>= k) =
      liftM (W.query t) >>= fun u ↦ phase sign (k u) := by
  have h : (liftM (W.query t) : WriterT (QueryLog (M →ₒ Option Sig)) (OracleComp W) _).run =
      (fun u ↦ (u, [])) <$> (liftM (W.query t) : OracleComp W _) := rfl
  simp [phase, h]

theorem phase_query_bind_inr (sign : M → Option Sig) (m : M)
    (k : Option Sig → OracleComp (W + (M →ₒ Option Sig)) α) :
    phase sign (liftM ((W + (M →ₒ Option Sig)).query (.inr m)) >>= k) =
      (fun z ↦ (z.1, (⟨m, sign m⟩ : (_ : M) × Option Sig) :: z.2)) <$> phase sign (k (sign m)) := by
  simp [phase]

/-! ## The byte-level program -/

section Lift

variable (encM : M → Req) (decR : Resp → Option Sig) (encF : α → F) (dummy : F)

/-- The byte-level program of a typed one, stopped before the request after the first `n`. -/
def lift : ℕ → OracleComp (W + (M →ₒ Option Sig)) α → OracleComp (W + (Req →ₒ Resp)) F
  | _, .pure a => pure (encF a)
  | n, .liftBind (.inl t) k =>
      liftM ((W + (Req →ₒ Resp)).query (.inl t)) >>= fun u ↦ lift n (k u)
  | 0, .liftBind (.inr _) _ => pure dummy
  | n + 1, .liftBind (.inr m) k =>
      liftM ((W + (Req →ₒ Resp)).query (.inr (encM m))) >>= fun r ↦ lift n (k (decR r))

variable {encM decR encF dummy}

theorem lift_pure (n : ℕ) (a : α) :
    lift (W := W) encM decR encF dummy n (pure a) = pure (encF a) := rfl

theorem lift_query_bind_inl (n : ℕ) (t : ι)
    (k : W.Range t → OracleComp (W + (M →ₒ Option Sig)) α) :
    lift encM decR encF dummy n (liftM ((W + (M →ₒ Option Sig)).query (.inl t)) >>= k) =
      liftM ((W + (Req →ₒ Resp)).query (.inl t)) >>= fun u ↦ lift encM decR encF dummy n (k u) :=
  rfl

theorem lift_query_bind_inr_zero (m : M) (k : Option Sig → OracleComp (W + (M →ₒ Option Sig)) α) :
    lift encM decR encF dummy 0 (liftM ((W + (M →ₒ Option Sig)).query (.inr m)) >>= k) =
      pure dummy :=
  rfl

theorem lift_query_bind_inr_succ (n : ℕ) (m : M)
    (k : Option Sig → OracleComp (W + (M →ₒ Option Sig)) α) :
    lift encM decR encF dummy (n + 1) (liftM ((W + (M →ₒ Option Sig)).query (.inr m)) >>= k) =
      liftM ((W + (Req →ₒ Resp)).query (.inr (encM m))) >>= fun r ↦
        lift encM decR encF dummy n (k (decR r)) :=
  rfl

/-- The cost of a signing request. -/
def requestCost : (W + (Req →ₒ Resp)).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Every path of the byte-level program asks at most `n` signing requests. -/
theorem lift_signing (n : ℕ) (oa : OracleComp (W + (M →ₒ Option Sig)) α) :
    QueryCostAtMost (lift encM decR encF dummy n oa) (requestCost (W := W)) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    rcases t with t | m
    · rw [lift_query_bind_inl, isWeightBound_query_bind_iff]
      exact ⟨Nat.zero_le _, fun u ↦ ih u n⟩
    · cases n with
      | zero => exact isWeightBound_pure _ _ _
      | succ n =>
        rw [lift_query_bind_inr_succ, isWeightBound_query_bind_iff]
        exact ⟨Nat.le_add_left _ _, fun r ↦ by simpa [requestCost] using ih (decR r) n⟩

/-- A cost of the queries to `W` that is at most the typed program's is bounded as there; signing
requests are free in the byte-level cost. -/
theorem lift_cost (cost : (W + (M →ₒ Option Sig)).Domain → ℕ)
    (costB : (W + (Req →ₒ Resp)).Domain → ℕ) (hW : ∀ t, costB (.inl t) ≤ cost (.inl t))
    (hS : ∀ r, costB (.inr r) = 0) (n : ℕ) {oa : OracleComp (W + (M →ₒ Option Sig)) α} {q : ℕ}
    (h : QueryCostAtMost oa cost q) : QueryCostAtMost (lift encM decR encF dummy n oa) costB q := by
  induction oa using OracleComp.inductionOn generalizing n q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rcases t with t | m
    · rw [lift_query_bind_inl, isWeightBound_query_bind_iff]
      exact ⟨(hW t).trans h.1, fun u ↦ (ih u n (h.2 u)).mono (by have := hW t; omega)⟩
    · cases n with
      | zero => exact isWeightBound_pure _ _ _
      | succ n =>
        rw [lift_query_bind_inr_succ, isWeightBound_query_bind_iff, hS]
        exact ⟨Nat.zero_le _, fun r ↦ (ih (decR r) n (h.2 (decR r))).mono (by omega)⟩

/-! ## The two signing phases -/

/-- **The byte-level program has the events of the typed one.** -/
theorem prEvent_lift (so : QueryImpl W ProbComp) (sign : M → Option Sig) (signB : Req → Resp)
    (encR : Option Sig → Resp) (hsign : ∀ x, signB (encM x) = encR (sign x))
    (hdec : ∀ x, decR (signB (encM x)) = sign x)
    (run : Log → OracleComp (W + (Req →ₒ Resp)) F → OracleComp W (F × Log))
    (run_pure : ∀ log f, run log (pure f) = pure (f, log))
    (run_inl : ∀ log t (k : W.Range t → OracleComp (W + (Req →ₒ Resp)) F),
      run log (liftM ((W + (Req →ₒ Resp)).query (.inl t)) >>= k) =
        liftM (W.query t) >>= fun u ↦ run log (k u))
    (run_inr : ∀ log r (k : Resp → OracleComp (W + (Req →ₒ Resp)) F),
      run log (liftM ((W + (Req →ₒ Resp)).query (.inr r)) >>= k) =
        run (log ++ [(r, signB r)]) (k (signB r)))
    (Q : F × Log → Prop) (hdummy : ∀ log, ¬Q (dummy, log))
    (oa : OracleComp (W + (M →ₒ Option Sig)) α) :
    ∀ (n : ℕ) (log : Log) (P : α → QueryLog (M →ₒ Option Sig) → Prop),
      (∀ a (L : QueryLog (M →ₒ Option Sig)), n < L.length → ¬P a L) →
      (∀ a (L : QueryLog (M →ₒ Option Sig)), L.length ≤ n →
        (P a L ↔ Q (encF a, log ++ L.map fun e ↦ (encM e.1, encR e.2)))) →
      Pr{let z ← simulateQ so (phase sign oa)}[P z.1 z.2] =
        Pr{let z ← simulateQ so (run log (lift encM decR encF dummy n oa))}[Q z] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n log P _ hPQ
    rw [phase_pure, lift_pure, run_pure, simulateQ_pure, simulateQ_pure]
    have h := hPQ a [] (Nat.zero_le n)
    simp only [List.map_nil, List.append_nil] at h
    by_cases hP : P a []
    · simp [hP, h.mp hP]
    · simp [hP, mt h.mpr hP]
  | query_bind t k ih =>
    intro n log P hbig hPQ
    rcases t with t | x
    · rw [phase_query_bind_inl, lift_query_bind_inl, run_inl, simulateQ_bind, simulateQ_bind]
      have h := prEvent_bind_congr_of_forall (simulateQ so (liftM (W.query t)))
        (fun u ↦ simulateQ so (phase sign (k u)))
        (fun u ↦ simulateQ so (run log (lift encM decR encF dummy n (k u))))
        (fun _ (z : α × QueryLog (M →ₒ Option Sig)) ↦
        P z.1 z.2) (fun _ (z : F × Log) ↦ Q z)
        fun u ↦ ih u n log P hbig hPQ
      simpa only [prEvent_norm, bind_assoc] using h
    · rw [phase_query_bind_inr, simulateQ_map]
      cases n with
      | zero =>
        rw [lift_query_bind_inr_zero, run_pure, simulateQ_pure, prEvent_map,
          prEvent_eq_zero_of_forall_mem_support _ _ fun z _ ↦ hbig _ _ (by simp)]
        simp [hdummy log]
      | succ n =>
        rw [lift_query_bind_inr_succ, run_inr, hdec]
        rw [prEvent_map]
        refine ih (sign x) n (log ++ [(encM x, signB (encM x))])
          (fun a L ↦ P a (⟨x, sign x⟩ :: L)) (fun a L hL ↦ hbig a _ (by simp; omega))
          fun a L hL ↦ ?_
        rw [hPQ a _ (by simp; omega), hsign]
        simp

/-! ## The byte-level program without a cutoff -/

variable (encM decR encF) in
/-- The byte-level program of a typed one, every request asked. -/
def liftAll : OracleComp (W + (M →ₒ Option Sig)) α → OracleComp (W + (Req →ₒ Resp)) F
  | .pure a => pure (encF a)
  | .liftBind (.inl t) k =>
      liftM ((W + (Req →ₒ Resp)).query (.inl t)) >>= fun u ↦ liftAll (k u)
  | .liftBind (.inr m) k =>
      liftM ((W + (Req →ₒ Resp)).query (.inr (encM m))) >>= fun r ↦ liftAll (k (decR r))

theorem liftAll_pure (a : α) : liftAll (W := W) encM decR encF (pure a) = pure (encF a) := rfl

theorem liftAll_query_bind_inl (t : ι) (k : W.Range t → OracleComp (W + (M →ₒ Option Sig)) α) :
    liftAll encM decR encF (liftM ((W + (M →ₒ Option Sig)).query (.inl t)) >>= k) =
      liftM ((W + (Req →ₒ Resp)).query (.inl t)) >>= fun u ↦ liftAll encM decR encF (k u) :=
  rfl

theorem liftAll_query_bind_inr (m : M) (k : Option Sig → OracleComp (W + (M →ₒ Option Sig)) α) :
    liftAll encM decR encF (liftM ((W + (M →ₒ Option Sig)).query (.inr m)) >>= k) =
      liftM ((W + (Req →ₒ Resp)).query (.inr (encM m))) >>= fun r ↦
        liftAll encM decR encF (k (decR r)) :=
  rfl

/-- A byte-level cost at most the typed one, query by query, is bounded as there. -/
theorem liftAll_cost (cost : (W + (M →ₒ Option Sig)).Domain → ℕ)
    (costB : (W + (Req →ₒ Resp)).Domain → ℕ) (hW : ∀ t, costB (.inl t) ≤ cost (.inl t))
    (hS : ∀ m, costB (.inr (encM m)) ≤ cost (.inr m)) {oa : OracleComp (W + (M →ₒ Option Sig)) α}
    {q : ℕ} (h : QueryCostAtMost oa cost q) : QueryCostAtMost (liftAll encM decR encF oa) costB q := by
  induction oa using OracleComp.inductionOn generalizing q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rcases t with t | m
    · rw [liftAll_query_bind_inl, isWeightBound_query_bind_iff]
      exact ⟨(hW t).trans h.1, fun u ↦ (ih u (h.2 u)).mono (by have := hW t; omega)⟩
    · rw [liftAll_query_bind_inr, isWeightBound_query_bind_iff]
      exact ⟨(hS m).trans h.1, fun r ↦ (ih (decR r) (h.2 (decR r))).mono (by have := hS m; omega)⟩

/-- **The byte-level program without a cutoff has the events of the typed one**, on every
transcript: an event `P` of the typed phase and an event `Q` of the byte phase that agree on all
encoded transcripts have the same probability. -/
theorem prEvent_liftAll (so : QueryImpl W ProbComp) (sign : M → Option Sig) (signB : Req → Resp)
    (encR : Option Sig → Resp) (hsign : ∀ x, signB (encM x) = encR (sign x))
    (hdec : ∀ x, decR (signB (encM x)) = sign x)
    (run : Log → OracleComp (W + (Req →ₒ Resp)) F → OracleComp W (F × Log))
    (run_pure : ∀ log f, run log (pure f) = pure (f, log))
    (run_inl : ∀ log t (k : W.Range t → OracleComp (W + (Req →ₒ Resp)) F),
      run log (liftM ((W + (Req →ₒ Resp)).query (.inl t)) >>= k) =
        liftM (W.query t) >>= fun u ↦ run log (k u))
    (run_inr : ∀ log r (k : Resp → OracleComp (W + (Req →ₒ Resp)) F),
      run log (liftM ((W + (Req →ₒ Resp)).query (.inr r)) >>= k) =
        run (log ++ [(r, signB r)]) (k (signB r)))
    (Q : F × Log → Prop) (oa : OracleComp (W + (M →ₒ Option Sig)) α) :
    ∀ (log : Log) (P : α → QueryLog (M →ₒ Option Sig) → Prop),
      (∀ a (L : QueryLog (M →ₒ Option Sig)),
        (P a L ↔ Q (encF a, log ++ L.map fun e ↦ (encM e.1, encR e.2)))) →
      Pr{let z ← simulateQ so (phase sign oa)}[P z.1 z.2] =
        Pr{let z ← simulateQ so (run log (liftAll encM decR encF oa))}[Q z] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro log P hPQ
    rw [phase_pure, liftAll_pure, run_pure, simulateQ_pure, simulateQ_pure]
    have h := hPQ a []
    simp only [List.map_nil, List.append_nil] at h
    by_cases hP : P a []
    · simp [hP, h.mp hP]
    · simp [hP, mt h.mpr hP]
  | query_bind t k ih =>
    intro log P hPQ
    rcases t with t | x
    · rw [phase_query_bind_inl, liftAll_query_bind_inl, run_inl, simulateQ_bind, simulateQ_bind]
      have h := prEvent_bind_congr_of_forall (simulateQ so (liftM (W.query t)))
        (fun u ↦ simulateQ so (phase sign (k u)))
        (fun u ↦ simulateQ so (run log (liftAll encM decR encF (k u))))
        (fun _ (z : α × QueryLog (M →ₒ Option Sig)) ↦
        P z.1 z.2) (fun _ (z : F × Log) ↦ Q z)
        fun u ↦ ih u log P hPQ
      simpa only [prEvent_norm, bind_assoc] using h
    · rw [phase_query_bind_inr, simulateQ_map, liftAll_query_bind_inr, run_inr, hdec, prEvent_map]
      refine ih (sign x) (log ++ [(encM x, signB (encM x))])
        (fun a L ↦ P a (⟨x, sign x⟩ :: L)) fun a L ↦ ?_
      rw [hPQ a _, hsign]
      simp
end Lift

end leanSphincs.QuantumGame.RomClassical
