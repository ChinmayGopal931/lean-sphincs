module

/- Adapted from leanEthereum/leanVM 0042b0f7, Quantum/Classical.lean.
   Copyright (c) 2026 leanEthereum. MIT, see ../LICENSE-MIT. -/

public import VCVio.Quantum.Oracle.ClassicalCalls
public import VCVio.OracleComp.EvalDist.Sum

@[expose] public section

/-!
# Programs that run as classical samplers

`ClassicalOn R x pa Φ` says that the program `x` runs against the runtime `R` as the classical
sampler `pa`: its branch at each value `a` is the probability that `pa` returns `a` times one fixed
map `Φ` on the program and runtime registers. It is closed under sequencing (`ClassicalOn.bind`),
passes through `OracleComp.toQuantumAt` (`classicalOn_toQuantumAt`), holds for coins against every
runtime (`classicalOn_coinImpl`), and determines the outcome measure (`ClassicalOn.outcomeMeasure`).
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

universe u₁ v₁

namespace Quantum

section Runtime

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {A B C : QReg}

/-- **A program that runs as a classical sampler against `R`, through the map `Φ`**: its branch at
each value `a` is the probability that `pa` returns `a` times `Φ`, a map on the program register
and the runtime register that does not depend on `a`. -/
def ClassicalOn {α : Type} (x : QComp spec A B α) (pa : ProbComp α)
    (Φ : MatrixMap (A × R.D) (B × R.D)) : Prop :=
  ∀ a, (R.run₂ .instruments x).branch a = ((Pr{let z ← pa}[z = a]).toReal : ℂ) • Φ

variable {R}

/-- A program that returns at once runs as the sampler that returns at once. -/
theorem classicalOn_pure {α : Type} (x : α) :
    ClassicalOn R (QuantumComp₂.pure x : QComp spec B B α) (pure x) LinearMap.id := by
  classical
  intro a
  rw [QuantumRuntime.run₂_pure, prEvent_pure]
  by_cases h : a = x
  · subst h
    simp
  · simp [Ne.symm h, SubInstrument.branch_pure_of_ne h]

/-- A local operation with one outcome runs as the sampler of that outcome, through its unique
branch framed by the runtime register. -/
theorem classicalOn_act (p : SubInstrument A B Unit) :
    ClassicalOn R (QComp.act (spec := spec) p) (pure ()) ((p.frame R.D).branch ()) := by
  intro a
  rw [QuantumRuntime.run₂_act, SubInstrument.bind_pure, prEvent_pure,
    ite_eq_left (Subsingleton.elim _ _)]
  simp

/-- The sampler and the map of a program that runs classically can be rewritten. -/
theorem ClassicalOn.congr {α : Type} {x : QComp spec A B α} {pa pb : ProbComp α}
    {Φ Ψ : MatrixMap (A × R.D) (B × R.D)} (h : ClassicalOn R x pa Φ) (hpa : pa = pb)
    (hΦ : Φ = Ψ) : ClassicalOn R x pb Ψ :=
  hpa ▸ hΦ ▸ h

/-- Sequencing programs that run as classical samplers runs as the sequenced sampler, through
the composite map. -/
theorem ClassicalOn.bind {α β : Type} {x : QComp spec A B α} {pa : ProbComp α}
    {Φ : MatrixMap (A × R.D) (B × R.D)} {k : α → QComp spec B C β} {pk : α → ProbComp β}
    {Ψ : MatrixMap (B × R.D) (C × R.D)} (hx : ClassicalOn R x pa Φ)
    (hk : ∀ a, ClassicalOn R (k a) (pk a) Ψ) :
    ClassicalOn R (x.bind k) (pa >>= pk) (Ψ ∘ₗ Φ) := by
  intro c
  have hne (a : α) : Pr{let z ← pa}[z = a] * Pr{let z ← pk a}[z = c] ≠ ∞ :=
    ENNReal.mul_ne_top (prEvent_ne_top _) (prEvent_ne_top _)
  have hsum : ∑' a, Pr{let z ← pa}[z = a] * Pr{let z ← pk a}[z = c] ≠ ∞ := by
    rw [← prEvent_bind_eq_tsum]
    exact prEvent_ne_top _
  refine LinearMap.ext fun ρ ↦ ?_
  rw [QuantumRuntime.run₂_bind, DSubInstrument.branch_bind_apply, prEvent_bind_eq_tsum,
    ENNReal.tsum_toReal_eq hne, Complex.ofReal_tsum, LinearMap.smul_apply,
    ← (Complex.summable_ofReal.mpr (ENNReal.summable_toReal hsum)).tsum_smul_const]
  refine tsum_congr fun a ↦ ?_
  simp only [hx a, hk a c, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_smul,
    ENNReal.toReal_mul, Complex.ofReal_mul]

/-- Sequencing programs on a fixed register that run classically through the identity. -/
theorem ClassicalOn.bind_id {α β : Type} {x : QComp spec B B α} {pa : ProbComp α}
    {k : α → QComp spec B B β} {pk : α → ProbComp β} (hx : ClassicalOn R x pa LinearMap.id)
    (hk : ∀ a, ClassicalOn R (k a) (pk a) LinearMap.id) :
    ClassicalOn R (x.bind k) (pa >>= pk) LinearMap.id :=
  (hx.bind hk).congr rfl (LinearMap.id_comp _)

/-- Relabelling the value of a program that runs as a classical sampler relabels the sampler. -/
theorem ClassicalOn.map {α β : Type} {x : QComp spec B B α} {pa : ProbComp α}
    (hx : ClassicalOn R x pa LinearMap.id) (g : α → β) :
    ClassicalOn R (x.map g) (g <$> pa) LinearMap.id := by
  rw [QuantumComp₂.map_eq_bind_pure, map_eq_bind_pure_comp]
  exact hx.bind_id fun a ↦ classicalOn_pure (g a)

/-- **A classical algorithm whose queries run as classical samplers**: if every answer program
`q t` runs as `impl t` against `R`, the algorithm `oa` run by these programs runs as
`simulateQ impl oa`. -/
theorem classicalOn_toQuantumAt {ι : Type} {ospec : OracleSpec.{0, 0} ι}
    {q : QueryImpl ospec (QComp spec B B)} {impl : QueryImpl ospec ProbComp}
    (hq : ∀ t, ClassicalOn R (q t) (impl t) LinearMap.id) {α : Type} (oa : OracleComp ospec α) :
    ClassicalOn R (oa.toQuantumAt q) (simulateQ impl oa) LinearMap.id := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    rw [toQuantumAt_pure, simulateQ_pure]
    exact classicalOn_pure x
  | query_bind t k ih =>
    rw [toQuantumAt_query_bind, simulateQ_bind, simulateQ_spec_query]
    exact (hq t).bind_id ih

/-- A uniform coin runs, against every runtime, as the uniform coin of `unifSpec`. -/
theorem classicalOn_coinImpl (n : ℕ) :
    ClassicalOn R (QComp.coinImpl spec B n)
      (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) LinearMap.id := by
  classical
  intro y
  have hp : Pr{let z ← (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))}[z = y] =
      (Fintype.card (Fin (n + 1)) : ℝ≥0∞)⁻¹ := by
    simpa [Finset.filter_eq'] using
      (prEvent_liftM_query_eq_card_div (spec := unifSpec) n (fun x ↦ x = y))
  rw [hp, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast,
    QComp.coinImpl, QuantumRuntime.run₂_act, SubInstrument.bind_pure,
    DSubInstrument.branch_frame_apply]
  refine LinearMap.ext fun ρ ↦ ?_
  ext x x'
  simp [SubInstrument.branch_uniform_apply]

/-- A program that runs as the sampler `pa` through the identity has as outcome measure the
output measure of `pa` scaled by the trace of the input substate. -/
theorem ClassicalOn.outcomeMeasure {α : Type} [MeasurableSpace α] {x : QComp spec B B α}
    {pa : ProbComp α} (h : ClassicalOn R x pa LinearMap.id) (ρ : SubState (B × R.D)) :
    (R.run₂ .instruments x).outcomeMeasure ρ = ENNReal.ofReal ρ.matrix.trace.re • 𝒟[pa] := by
  classical
  ext s hs
  rw [DSubInstrument.outcomeMeasure_apply _ _ hs, smul_apply, smul_eq_mul]
  unfold ClassicalOn at h
  simp_rw [h, LinearMap.smul_apply, LinearMap.id_apply, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (prEvent_ne_top _)]
  calc
    _ = ENNReal.ofReal ρ.matrix.trace.re *
        ∑' a, if a ∈ s then Pr{let z ← pa}[z = a] else 0 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun a ↦ ?_
      by_cases ha : a ∈ s <;> simp [ha, mul_comm]
    _ = _ := by
      congr 1
      rw [← OracleComp.prEvent_eq_tsum_ite]
      exact prEvent_eq_evalDist pa (· ∈ s) hs.mem

/-- A program that runs as the sampler `pa` through the identity, from the initial substate of a
runtime with unit trace beside `ρ`, observed through `evalDist₂`: the output measure of `pa`
scaled by the trace of `ρ`. -/
theorem ClassicalOn.evalDist₂ {α : Type} [MeasurableSpace α] {x : QComp spec B B α}
    {pa : ProbComp α} (h : ClassicalOn R x pa LinearMap.id)
    (hinit : R.init.matrix.trace.re = 1) (ρ : SubState B) :
    R.evalDist₂ .instruments x ρ = ENNReal.ofReal ρ.matrix.trace.re • 𝒟[pa] := by
  rw [QuantumRuntime.evalDist₂, h.outcomeMeasure, SubState.trace_re_prod, hinit, mul_one]

end Runtime

end Quantum

end
