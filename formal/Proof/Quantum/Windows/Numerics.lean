module

public import Mathlib.Basic.ENNReal.Inv

@[expose] public section

/-!
# The numbers of the randomizer cutoff

`L = 2^17` consecutive randomizers each miss with probability `255/256`. A union over the
`2^288 · 2^144 = 2^432` messages and starts gives `2^432 · (255/256)^(2^17) < 2^-308`; a further
union over the `2^144` roots gives `2^576 · (255/256)^(2^17) < 2^-164`. Both reduce to the one
integer inequality `255^(2^17) · 2^740 < 256^(2^17)` (about `0.1` bit of slack), checked by the
kernel.
-/

open scoped ENNReal

namespace leanSphincs.Quantum.Windows

/-- `(255/256)^(2^17) < 2^-740`, as integers. -/
theorem miss_window_nat : 255 ^ 2 ^ 17 * 2 ^ 740 < 256 ^ 2 ^ 17 := by
  decide +kernel

/-- An integer inequality `255^L · 2^(a + e) < 256^L` gives `2^a · (255/256)^L < 2^-e`. -/
theorem two_pow_mul_miss_lt {a e L : ℕ} (h : 255 ^ L * 2 ^ (a + e) < 256 ^ L) :
    (2 : ℝ≥0∞) ^ a * ((255 : ℝ≥0∞) / 256) ^ L < (2 ^ e)⁻¹ := by
  rw [← one_div, ENNReal.lt_div_iff_mul_lt (by simp) (by simp), div_eq_mul_inv, mul_pow,
    ← ENNReal.inv_pow]
  calc (2 : ℝ≥0∞) ^ a * (255 ^ L * (256 ^ L)⁻¹) * 2 ^ e
      = ((255 ^ L * 2 ^ (a + e) : ℕ) : ℝ≥0∞) / ((256 ^ L : ℕ) : ℝ≥0∞) := by
        push_cast; rw [div_eq_mul_inv, pow_add]; ring
    _ < 1 := by
        rw [ENNReal.div_lt_iff (by simp) (by simp), one_mul]
        exact_mod_cast h

/-- The fixed-pair cutoff: `2^432 · (255/256)^(2^17) < 2^-308`. -/
theorem fixedPair_numeric : (2 : ℝ≥0∞) ^ 432 * ((255 : ℝ≥0∞) / 256) ^ 2 ^ 17 < (2 ^ 308)⁻¹ := by
  have h := miss_window_nat
  rw [show 740 = 432 + 308 from rfl] at h
  exact two_pow_mul_miss_lt h

/-- The root-union cutoff: `2^576 · (255/256)^(2^17) < 2^-164`. -/
theorem rootUnion_numeric : (2 : ℝ≥0∞) ^ 576 * ((255 : ℝ≥0∞) / 256) ^ 2 ^ 17 < (2 ^ 164)⁻¹ := by
  have h := miss_window_nat
  rw [show 740 = 576 + 164 from rfl] at h
  exact two_pow_mul_miss_lt h

end leanSphincs.Quantum.Windows
