module

public import VCVio.Quantum.Oracle.Model
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Quantum.Qrom

/-- Response coordinates in little-endian order. Addition is pointwise over F₂,
not the additive group of `BitVec n`. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

abbrev DigestResponse := Bits 256
abbrev ExpansionResponse := Bits (8 * 18432)

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp only [Bits, Fintype.card_fun, ZMod.card, Fintype.card_fin]

variable {D : Type} {n : ℕ}

/-- A coordinate of the actual basis permutation used by `additiveOracleRuntime`. -/
theorem oracleEquiv_bit (H : D → Bits n) (x : D) (y : Bits n) (i : Fin n) :
    decide ((oracleEquiv H (x, y)).2 i ≠ 0) =
      xor (decide (y i ≠ 0)) (decide (H x i ≠ 0)) := by
  have bit : ∀ a b : ZMod 2, decide (a + b ≠ 0) = xor (decide (a ≠ 0)) (decide (b ≠ 0)) := by
    decide
  exact bit (y i) (H x i)

theorem oracleEquiv_involutive (H : D → Bits n) : Function.Involutive (oracleEquiv H) := by
  rintro ⟨x, y⟩
  refine Prod.ext rfl (funext fun i ↦ ?_)
  have cancel : ∀ a b : ZMod 2, a + b + b = a := by decide
  exact cancel (y i) (H x i)

end Quantum.Qrom

end
