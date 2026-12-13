module

public import Proof.Quantum.Embedding.Adversary
public import Proof.Quantum.Budget.Game

@[expose] public section

/-!
# Counted laws of embedded classical adversaries

The classical run of a classical adversary that also counts its queries of `Q` and its signing
requests (`countRun`, state: signing log, direct count, signing count) is the counted quantum law
of the embedded adversary (`countLawOf_embed`, `countLaw_embed`): the joint law of forgery, log,
number of direct calls and number of signing requests. Forgetting the counts gives back
`classicalRun` (`map_fst_countRunFrom`).
-/

open OracleComp OracleSpec MeasureTheory IPFunctor Quantum
open scoped ENNReal

namespace leanSphincs.QuantumGame.Embedding

variable {I : Type} {R : I → QReg} {ι : Type} {Q : OracleSpec.{0, 0} ι}

/-! ## The counted classical run -/

/-- The classical oracles with the signing log, the number of queries of `Q` and the number of
signing requests as state: coins passed on, a query of `Q` passed on and counted, a signing
request answered by `sign`, logged and counted. -/
noncomputable def countImpl (sign : Req → Resp) :
    QueryImpl (ClassicalSpec Q) (StateT (Log × ℕ × ℕ) (OracleComp (unifSpec + Q)))
  | .inl (.inl n) => fun st ↦
      (fun u ↦ (u, st)) <$> liftM ((unifSpec + Q).query (.inl n))
  | .inl (.inr t) => fun st ↦
      (fun u ↦ (u, (st.1, st.2.1 + 1, st.2.2))) <$> liftM ((unifSpec + Q).query (.inr t))
  | .inr m => fun st ↦ pure (sign m, (st.1 ++ [(m, sign m)], st.2.1, st.2.2 + 1))

/-- The counted classical run of `oa` from the state `st`: the value with the final log, and the
final numbers of queries of `Q` and of signing requests. -/
noncomputable def countRunFrom (sign : Req → Resp) (st : Log × ℕ × ℕ) {α : Type}
    (oa : OracleComp (ClassicalSpec Q) α) : OracleComp (unifSpec + Q) ((α × Log) × ℕ × ℕ) :=
  (fun p ↦ ((p.1, p.2.1), p.2.2)) <$> (simulateQ (countImpl sign) oa).run st

/-- The counted classical run from the empty log and zero counts. -/
noncomputable def countRun (sign : Req → Resp) {α : Type} (oa : OracleComp (ClassicalSpec Q) α) :
    OracleComp (unifSpec + Q) ((α × Log) × ℕ × ℕ) :=
  countRunFrom sign ([], 0, 0) oa

variable (sign : Req → Resp) (st : Log × ℕ × ℕ) {α : Type}

@[simp]
theorem countRunFrom_pure (a : α) :
    countRunFrom (Q := Q) sign st (pure a) = pure ((a, st.1), st.2) := by
  simp [countRunFrom]

@[simp]
theorem countRunFrom_query_bind_coin (n : ℕ) (k : Fin (n + 1) → OracleComp (ClassicalSpec Q) α) :
    countRunFrom sign st (liftM ((ClassicalSpec Q).query (.inl (.inl n))) >>= k) =
      liftM ((unifSpec + Q).query (.inl n)) >>= fun u ↦ countRunFrom sign st (k u) := by
  have h : (countImpl (Q := Q) sign (.inl (.inl n))).run st =
      (fun u ↦ (u, st)) <$> liftM ((unifSpec + Q).query (.inl n)) := rfl
  simp [countRunFrom, h]

@[simp]
theorem countRunFrom_query_bind_direct (t : ι) (k : Q.Range t → OracleComp (ClassicalSpec Q) α) :
    countRunFrom sign st (liftM ((ClassicalSpec Q).query (.inl (.inr t))) >>= k) =
      liftM ((unifSpec + Q).query (.inr t)) >>= fun u ↦
        countRunFrom sign (st.1, st.2.1 + 1, st.2.2) (k u) := by
  have h : (countImpl (Q := Q) sign (.inl (.inr t))).run st =
      (fun u ↦ (u, (st.1, st.2.1 + 1, st.2.2))) <$> liftM ((unifSpec + Q).query (.inr t)) := rfl
  simp [countRunFrom, h]

@[simp]
theorem countRunFrom_query_bind_sign (m : Req) (k : Resp → OracleComp (ClassicalSpec Q) α) :
    countRunFrom sign st (liftM ((ClassicalSpec Q).query (.inr m)) >>= k) =
      countRunFrom sign (st.1 ++ [(m, sign m)], st.2.1, st.2.2 + 1) (k (sign m)) := by
  have h : (countImpl (Q := Q) sign (.inr m)).run st =
      pure (sign m, (st.1 ++ [(m, sign m)], st.2.1, st.2.2 + 1)) := rfl
  simp [countRunFrom, h]

/-- Forgetting the counts of the counted run gives the classical run. -/
theorem map_fst_countRunFrom (oa : OracleComp (ClassicalSpec Q) α) :
    Prod.fst <$> countRunFrom sign st oa = classicalRunFrom sign st.1 oa := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with (n | t) | m
    · rw [countRunFrom_query_bind_coin, classicalRunFrom_query_bind_inl, map_bind]
      exact congrArg _ (funext fun u ↦ ih u st)
    · rw [countRunFrom_query_bind_direct, classicalRunFrom_query_bind_inl, map_bind]
      exact congrArg _ (funext fun u ↦ ih u _)
    · rw [countRunFrom_query_bind_sign, classicalRunFrom_query_bind_inr]
      exact ih _ _

theorem map_fst_countRun (oa : OracleComp (ClassicalSpec Q) α) :
    Prod.fst <$> countRun sign oa = classicalRun sign oa :=
  map_fst_countRunFrom sign _ oa

/-! ## The counted program runs classically -/

section Run

variable {O : QuantumRuntime (directSpec R)} {f : ∀ i, R i → R i}

/-- **The counted embedded adversary runs classically**: the embedded program with its signing
log kept after `log` and its direct calls and signing requests counted from `(d, s)` runs as the
counted classical run from `(log, d, s)`. -/
theorem classicalOn_countFrom_loggedFrom (hO : ClassicalCalls O f) (C : Calls R Q)
    {ans : (t : ι) → Q.Range t} (hans : ∀ t, C.answer f t = ans t)
    (oa : OracleComp (ClassicalSpec Q) α) (st : Log × ℕ × ℕ) :
    ClassicalOn (runtimeOf O sign)
      (countFrom (charge direct) (charge signing) countLeaf
        (loggedFrom st.1 (oa.toQuantumAt C.impl)) st.2)
      (simulateQ (answerImpl ans) (countRunFrom sign st oa)) LinearMap.id := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [toQuantumAt_pure, countRunFrom_pure, simulateQ_pure]
    exact classicalOn_pure ((a, st.1), st.2)
  | query_bind t k ih =>
    rw [toQuantumAt_query_bind]
    rcases t with (n | t) | m
    · rw [countRunFrom_query_bind_coin, simulateQ_bind, simulateQ_spec_query]
      exact (classicalOn_coinImpl n).bind_id fun u ↦ ih u st
    · rw [countRunFrom_query_bind_direct, simulateQ_bind, simulateQ_spec_query]
      exact ((classicalOn_impl_direct sign hO C t).congr (by rw [hans]; rfl) rfl).bind_id
        fun u ↦ ih u (st.1, st.2.1 + 1, st.2.2)
    · rw [countRunFrom_query_bind_sign]
      exact ((classicalOn_signCall sign m).bind_id fun b ↦
        ih b (st.1 ++ [(m, b)], st.2.1, st.2.2 + 1)).congr (by rw [pure_bind]) rfl

end Run

/-! ## Counted laws -/

section LawCalls

variable {O : QuantumRuntime (directSpec R)} {f : ∀ i, R i → R i} (hO : ClassicalCalls O f)
  (hinit : O.init.matrix.trace.re = 1) (C : Calls R Q) {ans : (t : ι) → Q.Range t}
  (hans : ∀ t, C.answer f t = ans t) (h : Honest) (adv : ClassicalAdversary Q)

include hO hinit hans

/-- **The counted law of an embedded classical adversary** is the law of its counted classical
run: forgery, signing log, number of queries of `Q` and number of signing requests. -/
theorem countLawOf_embed_of_calls :
    letI : MeasurableSpace (Output × ℕ × ℕ) := ⊤
    countLawOf O h (C.embed adv) =
      𝒟[simulateQ (answerImpl ans) (countRun h.sign (adv h.pk))] := by
  let : MeasurableSpace (Output × ℕ × ℕ) := ⊤
  refine ((classicalOn_countFrom_loggedFrom h.sign hO C hans (adv h.pk) ([], 0, 0)).evalDist₂
    hinit (SubState.basis ())).trans ?_
  rw [SubState.matrix_basis, Matrix.trace_single_eq_same, Complex.one_re, ENNReal.ofReal_one,
    one_smul]
  rfl

/-- The counted law of an embedded classical adversary on every set. -/
theorem countLawOf_embed_apply_of_calls (S : Set (Output × ℕ × ℕ)) :
    countLawOf O h (C.embed adv) S =
      Pr{let o ← simulateQ (answerImpl ans) (countRun h.sign (adv h.pk))}[o ∈ S] := by
  let : MeasurableSpace (Output × ℕ × ℕ) := ⊤
  rw [countLawOf_embed_of_calls hO hinit C hans h adv]
  exact (prEvent_eq_evalDist _ (· ∈ S) (MeasurableSpace.measurableSet_top).mem).symm

end LawCalls

section Law

variable {O : QuantumRuntime (directSpec R)} {f : ∀ i, R i → R i} (hO : AnswersBy O f)
  (hinit : O.init.matrix.trace.re = 1) (C : Calls R Q) {ans : (t : ι) → Q.Range t}
  (hans : ∀ t, C.answer f t = ans t) (h : Honest) (adv : ClassicalAdversary Q)

include hO hinit hans

/-- The counted law of an embedded classical adversary against a runtime answering by basis
maps. -/
theorem countLawOf_embed :
    letI : MeasurableSpace (Output × ℕ × ℕ) := ⊤
    countLawOf O h (C.embed adv) =
      𝒟[simulateQ (answerImpl ans) (countRun h.sign (adv h.pk))] :=
  countLawOf_embed_of_calls hO.classicalCalls hinit C hans h adv

theorem countLawOf_embed_apply (S : Set (Output × ℕ × ℕ)) :
    countLawOf O h (C.embed adv) S =
      Pr{let o ← simulateQ (answerImpl ans) (countRun h.sign (adv h.pk))}[o ∈ S] :=
  countLawOf_embed_apply_of_calls hO.classicalCalls hinit C hans h adv S

end Law

section Action

variable (act : Action R) (C : Calls R Q) {ans : (t : ι) → Q.Range t}
  (hans : ∀ t, C.dec t (act (C.port t) (C.enc t)) = ans t) (h : Honest)
  (adv : ClassicalAdversary Q)

include hans

/-- The counted law of an embedded classical adversary against the oracle of a fixed action. -/
theorem countLaw_embed :
    letI : MeasurableSpace (Output × ℕ × ℕ) := ⊤
    countLaw act h (C.embed adv) = 𝒟[simulateQ (answerImpl ans) (countRun h.sign (adv h.pk))] :=
  countLawOf_embed (answersBy_unitaryOracle act) (trace_re_unitaryOracle_init act) C hans h adv

theorem countLaw_embed_apply (S : Set (Output × ℕ × ℕ)) :
    countLaw act h (C.embed adv) S =
      Pr{let o ← simulateQ (answerImpl ans) (countRun h.sign (adv h.pk))}[o ∈ S] :=
  countLawOf_embed_apply (answersBy_unitaryOracle act) (trace_re_unitaryOracle_init act) C hans h
    adv S

end Action

end leanSphincs.QuantumGame.Embedding

end
