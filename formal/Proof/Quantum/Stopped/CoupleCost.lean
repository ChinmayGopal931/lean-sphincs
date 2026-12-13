module

public import Proof.Quantum.Stopped.Basic

@[expose] public section

/-!
# From a bad diagonal mass to an additive amplitude cost

Vectors are amplitude functions `ι → ℂ` with squared norm `nsq v = ∑ i, ‖v i‖ ^ 2` and norm
`amp v = √(nsq v)`. A unitary matrix keeps `nsq` (`nsq_unitary_mulVec`).

**Cost conversion.** Two states `x`, `y` that agree off a set `bad` of basis indices (the diagonal
projection `1_bad`), each of mass at most `ε` on `bad`, are `2√ε` apart (`amp_sub_le`), so any
later linear contraction `T` (an adversary's run followed by a win projector) changes the win
amplitude by at most `2√ε` (`amp_le_amp_add`), and the win weight accordingly
(`nsq_le_sq_amp_add`). If `y` is the projection of `x` off `bad` the cost is `√ε`
(`amp_le_amp_proj_add`).
-/

namespace leanSphincs.QuantumGame.Stopped.Couple

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The squared norm of an amplitude vector. -/
noncomputable def nsq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- The norm of an amplitude vector. -/
noncomputable def amp (v : ι → ℂ) : ℝ := √(nsq v)

theorem nsq_nonneg (v : ι → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The norm is the Euclidean norm. -/
theorem amp_eq_norm (v : ι → ℂ) : amp v = ‖WithLp.toLp 2 v‖ := by
  rw [PiLp.norm_eq_of_L2, amp, nsq]

theorem amp_sub_le_add (v w : ι → ℂ) : amp (v - w) ≤ amp v + amp w := by
  rw [amp_eq_norm, amp_eq_norm, amp_eq_norm, WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem amp_add_le (v w : ι → ℂ) : amp (v + w) ≤ amp v + amp w := by
  rw [amp_eq_norm, amp_eq_norm, amp_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

theorem sq_amp (v : ι → ℂ) : amp v ^ 2 = nsq v := Real.sq_sqrt (nsq_nonneg v)

/-- The squared norm as a dot product. -/
theorem ofReal_nsq (v : ι → ℂ) : ((nsq v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- **A unitary keeps the squared norm.** -/
theorem nsq_unitary_mulVec [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (v : ι → ℂ) : nsq (U *ᵥ v) = nsq v := by
  apply Complex.ofReal_injective
  rw [ofReal_nsq, ofReal_nsq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU, one_mulVec]

variable (bad : ι → Prop) [DecidablePred bad]

/-- The mass of `v` on the bad indices: the squared norm of `1_bad v`. -/
noncomputable def badMass (v : ι → ℂ) : ℝ := ∑ i, if bad i then ‖v i‖ ^ 2 else 0

/-- The diagonal projection on the bad indices. -/
def badPart (v : ι → ℂ) : ι → ℂ := fun i ↦ if bad i then v i else 0

theorem nsq_badPart (v : ι → ℂ) : nsq (badPart bad v) = badMass bad v := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : bad i <;> simp [badPart, h]

variable {bad}

/-- **Agreement off a bad projection.** States agreeing off `bad`, each of bad mass at most `ε`,
are at distance at most `2√ε`. -/
theorem amp_sub_le {x y : ι → ℂ} {ε : ℝ} (hxy : ∀ i, ¬bad i → x i = y i)
    (hx : badMass bad x ≤ ε) (hy : badMass bad y ≤ ε) : amp (x - y) ≤ 2 * √ε := by
  have he : x - y = badPart bad x - badPart bad y := by
    funext i
    by_cases h : bad i
    · simp [badPart, h]
    · simp [badPart, h, hxy i h]
  have hb : ∀ v : ι → ℂ, badMass bad v ≤ ε → amp (badPart bad v) ≤ √ε := fun v hv ↦ by
    rw [amp, nsq_badPart]
    exact Real.sqrt_le_sqrt hv
  rw [he]
  linarith [amp_sub_le_add (badPart bad x) (badPart bad y), hb x hx, hb y hy]

/-- A linear contraction changes the norm by at most the norm of the difference. -/
theorem amp_le_amp_add_amp_sub (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hT : ∀ v, nsq (T v) ≤ nsq v)
    (x y : ι → ℂ) : amp (T x) ≤ amp (T y) + amp (x - y) := by
  have h1 : T x = T y + T (x - y) := by rw [map_sub]; abel
  have h2 : amp (T (x - y)) ≤ amp (x - y) := Real.sqrt_le_sqrt (hT _)
  rw [h1]
  linarith [amp_add_le (T y) (T (x - y))]

/-- **The additive win-amplitude cost `2√ε`.** For any linear contraction `T` (a later run
followed by a win projection), the win amplitude of `x` exceeds that of `y` by at most `2√ε`. -/
theorem amp_le_amp_add (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hT : ∀ v, nsq (T v) ≤ nsq v)
    {x y : ι → ℂ} {ε : ℝ} (hxy : ∀ i, ¬bad i → x i = y i)
    (hx : badMass bad x ≤ ε) (hy : badMass bad y ≤ ε) :
    amp (T x) ≤ amp (T y) + 2 * √ε :=
  (amp_le_amp_add_amp_sub T hT x y).trans (by linarith [amp_sub_le hxy hx hy])

/-- The win weight form: `‖T x‖² ≤ (‖T y‖ + 2√ε)²`. -/
theorem nsq_le_sq_amp_add (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hT : ∀ v, nsq (T v) ≤ nsq v)
    {x y : ι → ℂ} {ε : ℝ} (hxy : ∀ i, ¬bad i → x i = y i)
    (hx : badMass bad x ≤ ε) (hy : badMass bad y ≤ ε) :
    nsq (T x) ≤ (amp (T y) + 2 * √ε) ^ 2 := by
  rw [← sq_amp]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (amp_le_amp_add T hT hxy hx hy) 2

/-- One-sided form: against the projection of `x` off `bad`, the cost is `√ε`. -/
theorem amp_le_amp_proj_add (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hT : ∀ v, nsq (T v) ≤ nsq v)
    {x : ι → ℂ} {ε : ℝ} (hx : badMass bad x ≤ ε) :
    amp (T x) ≤ amp (T (x - badPart bad x)) + √ε := by
  have h := amp_le_amp_add_amp_sub T hT x (x - badPart bad x)
  have he : x - (x - badPart bad x) = badPart bad x := by abel
  have h2 : amp (badPart bad x) ≤ √ε := by
    rw [amp, nsq_badPart]
    exact Real.sqrt_le_sqrt hx
  rw [he] at h
  linarith

/-- A unitary matrix followed by a diagonal win projection is a linear contraction. -/
theorem nsq_proj_unitary_le [DecidableEq ι] (win : ι → Prop) [DecidablePred win]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (v : ι → ℂ) :
    nsq (fun i ↦ if win i then (U *ᵥ v) i else 0) ≤ nsq v := by
  rw [← nsq_unitary_mulVec hU v]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  dsimp only
  split_ifs <;> simp

end leanSphincs.QuantumGame.Stopped.Couple
