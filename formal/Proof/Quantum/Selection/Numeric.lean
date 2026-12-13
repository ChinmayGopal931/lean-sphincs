module

public import Proof.Quantum.Selection.Keys
public import Proof.Quantum.Selection.Rate

@[expose] public section

/-!
# The numbers of the selection cutoff

`(1719/1720)^(2^18) < 2^-219.9`. With the active keys this gives the bad-table bounds
`(2^28 + 2^23 + 2^18) · (1719/1720)^(2^18) ≤ 2^-191` (automated) and
`(2^20 + 2^15 + 2^10) · (1719/1720)^(2^18) ≤ 2^-199` (standard); with a union over all `2^144`
messages of a key, `2^-47` and `2^-55`. Each is one kernel comparison of big numbers.
-/

open ENNReal

namespace leanSphincs.Quantum.Selection

/-- From `k · p^L · 2^e ≤ q^L` to `k · (p/q)^L ≤ 2^-e`. -/
theorem mul_div_pow_le_of_nat {k p q e L : ℕ} (hq : q ≠ 0) (h : k * p ^ L * 2 ^ e ≤ q ^ L) :
    (k : ℝ≥0∞) * ((p : ℝ≥0∞) / q) ^ L ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have hq0 : ((q : ℝ≥0∞) ^ L) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq)
  have hqt : ((q : ℝ≥0∞) ^ L) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← mul_assoc, ← div_eq_mul_inv,
    ENNReal.div_le_iff hq0 hqt, mul_comm ((2 : ℝ≥0∞) ^ e)⁻¹, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  exact_mod_cast h

set_option exponentiation.threshold 300000 in
theorem automated_nat : (2 ^ 28 + 2 ^ 23 + 2 ^ 18) * 1719 ^ (2 ^ 18) * 2 ^ 191 ≤ 1720 ^ (2 ^ 18) := by
  decide

set_option exponentiation.threshold 300000 in
theorem standard_nat : (2 ^ 20 + 2 ^ 15 + 2 ^ 10) * 1719 ^ (2 ^ 18) * 2 ^ 199 ≤ 1720 ^ (2 ^ 18) := by
  decide

set_option exponentiation.threshold 300000 in
theorem automated_messages_nat :
    (2 ^ 28 + 2 ^ 23 + 2 ^ 18) * 2 ^ 144 * 1719 ^ (2 ^ 18) * 2 ^ 47 ≤ 1720 ^ (2 ^ 18) := by
  decide

set_option exponentiation.threshold 300000 in
theorem standard_messages_nat :
    (2 ^ 20 + 2 ^ 15 + 2 ^ 10) * 2 ^ 144 * 1719 ^ (2 ^ 18) * 2 ^ 55 ≤ 1720 ^ (2 ^ 18) := by
  decide

/-- The automated key's bad-table bound: `2^-191`. -/
theorem automated_bound :
    ((@keyBound automatedUsersKey : ℕ) : ℝ≥0∞) * ((1719 : ℝ≥0∞) / 1720) ^ (2 ^ 18) ≤
      ((2 : ℝ≥0∞) ^ 191)⁻¹ := by
  rw [keyBound_automated]
  exact_mod_cast mul_div_pow_le_of_nat (by decide) automated_nat

/-- The standard key's bad-table bound: `2^-199`. -/
theorem standard_bound :
    ((@keyBound standardUsersKey : ℕ) : ℝ≥0∞) * ((1719 : ℝ≥0∞) / 1720) ^ (2 ^ 18) ≤
      ((2 : ℝ≥0∞) ^ 199)⁻¹ := by
  rw [keyBound_standard]
  exact_mod_cast mul_div_pow_le_of_nat (by decide) standard_nat

/-- The automated key's bound with a union over all `2^144` messages: `2^-47`. -/
theorem automated_messages_bound :
    ((@keyBound automatedUsersKey * 2 ^ 144 : ℕ) : ℝ≥0∞) * ((1719 : ℝ≥0∞) / 1720) ^ (2 ^ 18) ≤
      ((2 : ℝ≥0∞) ^ 47)⁻¹ := by
  rw [keyBound_automated]
  exact_mod_cast mul_div_pow_le_of_nat (by decide) automated_messages_nat

/-- The standard key's bound with a union over all `2^144` messages: `2^-55`. -/
theorem standard_messages_bound :
    ((@keyBound standardUsersKey * 2 ^ 144 : ℕ) : ℝ≥0∞) * ((1719 : ℝ≥0∞) / 1720) ^ (2 ^ 18) ≤
      ((2 : ℝ≥0∞) ^ 55)⁻¹ := by
  rw [keyBound_standard]
  exact_mod_cast mul_div_pow_le_of_nat (by decide) standard_messages_nat

/-- From `a · q ≤ p · b` to `a / b ≤ p / q`. -/
theorem div_le_div_of_nat {a b p q : ℕ} (hb : b ≠ 0) (hq : q ≠ 0) (h : a * q ≤ p * b) :
    (a : ℝ≥0∞) / b ≤ (p : ℝ≥0∞) / q := by
  rw [ENNReal.div_le_iff (by exact_mod_cast hb) (ENNReal.natCast_ne_top _), mul_comm,
    ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hq))
      (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm (b : ℝ≥0∞)]
  exact_mod_cast h

/-- The rate after `d` exposures: if `1720 B ≤ 1719 N` and `(1719 · 2^20 + 1) d ≤ N`, then
`B / (N − d) ≤ (1719 · 2^20 + 1) / (1720 · 2^20)`. -/
theorem exposed_rate_le {B N d : ℕ} (hN : 0 < N) (hB : 1720 * B ≤ 1719 * N)
    (hd : (1719 * 2 ^ 20 + 1) * d ≤ N) :
    (B : ℝ≥0∞) / (N - d : ℕ) ≤ ((1719 * 2 ^ 20 + 1 : ℕ) : ℝ≥0∞) / (1720 * 2 ^ 20 : ℕ) :=
  div_le_div_of_nat (by omega) (by norm_num) (by omega)

set_option exponentiation.threshold 300000 in
theorem automated_exposed_nat :
    (2 ^ 28 + 2 ^ 23 + 2 ^ 18) * (1719 * 2 ^ 20 + 1) ^ (2 ^ 18) * 2 ^ 191 ≤
      (1720 * 2 ^ 20) ^ (2 ^ 18) := by
  decide

set_option exponentiation.threshold 300000 in
theorem standard_exposed_nat :
    (2 ^ 20 + 2 ^ 15 + 2 ^ 10) * (1719 * 2 ^ 20 + 1) ^ (2 ^ 18) * 2 ^ 199 ≤
      (1720 * 2 ^ 20) ^ (2 ^ 18) := by
  decide

/-- The automated key after exposures: `2^-191`. -/
theorem automated_exposed_bound :
    ((@keyBound automatedUsersKey : ℕ) : ℝ≥0∞) *
        (((1719 * 2 ^ 20 + 1 : ℕ) : ℝ≥0∞) / (1720 * 2 ^ 20 : ℕ)) ^ (2 ^ 18) ≤
      ((2 : ℝ≥0∞) ^ 191)⁻¹ := by
  rw [keyBound_automated]
  exact mul_div_pow_le_of_nat (by decide) automated_exposed_nat

/-- The standard key after exposures: `2^-199`. -/
theorem standard_exposed_bound :
    ((@keyBound standardUsersKey : ℕ) : ℝ≥0∞) *
        (((1719 * 2 ^ 20 + 1 : ℕ) : ℝ≥0∞) / (1720 * 2 ^ 20 : ℕ)) ^ (2 ^ 18) ≤
      ((2 : ℝ≥0∞) ^ 199)⁻¹ := by
  rw [keyBound_standard]
  exact mul_div_pow_le_of_nat (by decide) standard_exposed_nat

end leanSphincs.Quantum.Selection
