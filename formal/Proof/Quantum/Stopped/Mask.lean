module

public import Proof.Quantum.Stopped.Comparison

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace leanSphincs.QuantumGame.Stopped.Prior

open _root_.Quantum _root_.Quantum.Xmss.Hybrid

variable {J O α : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

/-- Either experiment may be the reference whose evolving record grade is tracked. -/
def OffRecord.swap {U W : α → Matrix O J ℂ} {bad : Base → Set J}
    (d : OffRecord U W bad) : OffRecord W U bad where
  left := d.right
  right := d.left
  tag := d.tag
  tag_left := d.tag_right
  tag_right := d.tag_left
  tni_left := d.tni_right
  tni_right := d.tni_left
  agree := fun b r o j h ↦ (d.agree b r o j h).symm
  c := d.c
  uniform := d.uniform
  real := d.ideal
  ideal := d.real

theorem projected_tni (K : α → Matrix O J ℂ) (S : Set J) (T : Finset α)
    (hK : (1 - ∑ r ∈ T, (K r)ᴴ * K r).PosSemidef) :
    (1 - ∑ r ∈ T, (K r * setProj S)ᴴ * (K r * setProj S)).PosSemidef := by
  let P := setProj S
  have h₁ : (1 - P).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (1 - P)
    rw [conjTranspose_sub, conjTranspose_one, show Pᴴ = P from conjTranspose_setProj _,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      show P * P = P from setProj_mul_self _, sub_self, sub_zero] at h
    exact h
  have h₂ := hK.conjTranspose_mul_mul_same P
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, show Pᴴ = P from conjTranspose_setProj _,
    show P * P = P from setProj_mul_self _, Matrix.mul_sum, Matrix.sum_mul] at h₂
  have h := h₁.add h₂
  rw [← add_sub_assoc, sub_add_cancel] at h
  simp only [conjTranspose_mul, conjTranspose_setProj, Matrix.mul_assoc] at h ⊢
  exact h

/-- The masked runtime simply aborts on the prior-window projection. Construct
`OffRecord` without a separate agreement or trace-preservation hypothesis about it. -/
noncomputable def mask (K : Base → α → Matrix O J ℂ) (bad : Base → Set J)
    (tag : O → Base) (ht : ∀ b r o j, K b r o j ≠ 0 → tag o = b)
    (hK : ∀ b (T : Finset α), (1 - ∑ r ∈ T, (K b r)ᴴ * K b r).PosSemidef)
    (c : ℝ) (hc : c ^ 2 = (Fintype.card Base : ℝ)⁻¹) :
    OffRecord (fun r ↦ ∑ b, (c : ℂ) • K b r)
      (fun r ↦ ∑ b, (c : ℂ) • (K b r * setProj (bad b)ᶜ)) bad where
  left := K
  right := fun b r ↦ K b r * setProj (bad b)ᶜ
  tag := tag
  tag_left := ht
  tag_right := by
    intro b r o j hn
    rw [setProj, mul_diagonal] at hn
    exact ht b r o j (left_ne_zero_of_mul hn)
  tni_left := hK
  tni_right := fun b T ↦ projected_tni (K b) _ T (hK b T)
  agree := by
    intro b r o j hj
    rw [setProj, mul_diagonal, Set.indicator_of_mem (show j ∈ (bad b)ᶜ from hj), Pi.one_apply, mul_one]
  c := c
  uniform := hc
  real := fun _ ↦ rfl
  ideal := fun _ ↦ rfl

end leanSphincs.QuantumGame.Stopped.Prior
