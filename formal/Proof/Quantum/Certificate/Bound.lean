module

public import Proof.Quantum.Certificate.FixedPow
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Single-user FORS coverage certificate

`coverBinom B r = E[(1 - (1 - 2^-10)^M)^16]` for `M ~ Binomial(r, 1/B)`: the expected fraction of the
sixteen 10-bit leaf positions of one kept FORS instance that are all disclosed after `r` signatures
spread uniformly over `B` instances. By the binomial theorem it is the 17-term alternating sum of
binomial probability generating function values `(1 - (1 - (1 - 2^-10)^k) / B)^r`
(`coverBinom_eq_pgf`). For `B = 2^β` every base is a dyadic rational, so `powLo`/`powHi` at 256 bits
bracket each term; the alternating sum is bounded using the upper bound on the even and the lower
bound on the odd terms (`coverBinom_le_cert`, `cert_le_coverBinom`). The kernel then checks the
resulting `Nat` inequalities for the two profiles:

* automated (`B = 2^28`, `r = 32610000`): `coverBinom ≤ 1.3343 · 2^-144 ≈ 2^-143.584`;
* standard (`B = 2^20`, `r = 340000`): `2^20 / 2^28 · coverBinom ≤ 1.2395 · 2^-145 ≈ 2^-144.690`,

with matching lower bounds `1.3342 · 2^-144` and `1.2394 · 2^-145`.
-/

namespace leanSphincs.Quantum.Certificate

open Finset

/-- `E[(1 - (1 - 2^-10)^M)^16]` for `M ~ Binomial(r, 1/B)`, written as the explicit binomial sum. -/
noncomputable def coverBinom (B r : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) * (1 / (B : ℝ)) ^ m * (1 - 1 / (B : ℝ)) ^ (r - m) *
    (1 - (1 - 1 / 2 ^ 10 : ℝ) ^ m) ^ 16

/-- The binomial theorem twice: a binomial average of `(1 - x^M)^16` is an alternating sum of
probability generating function values. -/
theorem binom_pgf (x p : ℝ) (r : ℕ) :
    ∑ m ∈ range (r + 1), (r.choose m : ℝ) * p ^ m * (1 - p) ^ (r - m) * (1 - x ^ m) ^ 16 =
      ∑ k ∈ range 17, (-1 : ℝ) ^ k * (Nat.choose 16 k : ℝ) * (p * x ^ k + (1 - p)) ^ r := by
  have h1 : ∀ m : ℕ, (1 - x ^ m) ^ 16 =
      ∑ k ∈ range 17, (-1 : ℝ) ^ k * (Nat.choose 16 k : ℝ) * (x ^ k) ^ m := by
    intro m
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow, one_pow, mul_one, ← pow_mul, ← pow_mul, Nat.mul_comm m k]
    ring
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow]
  ring

theorem coverBinom_eq_pgf (B r : ℕ) :
    coverBinom B r = ∑ k ∈ range 17, (-1 : ℝ) ^ k * (Nat.choose 16 k : ℝ) *
      (1 - (1 - (1 - 1 / 2 ^ 10 : ℝ) ^ k) / B) ^ r := by
  rw [coverBinom, binom_pgf]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  ring

/-- The numerator over `2^256` of the base `1 - (1 - (1 - 2^-10)^k) / 2^β`. -/
def baseNum (β k : ℕ) : ℕ :=
  (2 ^ β * 1024 ^ k - 1024 ^ k + 1023 ^ k) * 2 ^ (256 - (10 * k + β))

theorem baseNum_div (β k : ℕ) (h : 10 * k + β ≤ 256) :
    (baseNum β k : ℝ) / 2 ^ 256 = 1 - (1 - (1 - 1 / 2 ^ 10 : ℝ) ^ k) / 2 ^ β := by
  have hle : 1024 ^ k ≤ 2 ^ β * 1024 ^ k := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos β)
  have h2 : (2 : ℝ) ^ 256 = 2 ^ (256 - (10 * k + β)) * (2 ^ β * 1024 ^ k) := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hx : (1 - 1 / 2 ^ 10 : ℝ) ^ k = 1023 ^ k / 1024 ^ k := by
    rw [← div_pow]
    norm_num
  rw [baseNum, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle, h2, hx]
  push_cast
  field_simp
  ring

/-- Splitting a 17-term alternating sum into its even and odd parts. -/
theorem alt_sum_17 (g : ℕ → ℝ) :
    ∑ k ∈ range 17, (-1 : ℝ) ^ k * g k =
      ∑ j ∈ range 9, g (2 * j) - ∑ j ∈ range 8, g (2 * j + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- Certified upper bound, numerator over `2^256`, of the even terms. -/
def hiEven (β r F : ℕ) : ℕ :=
  ∑ j ∈ range 9, Nat.choose 16 (2 * j) * powHi 256 F (baseNum β (2 * j)) r

/-- Certified lower bound, numerator over `2^256`, of the odd terms. -/
def loOdd (β r F : ℕ) : ℕ :=
  ∑ j ∈ range 8, Nat.choose 16 (2 * j + 1) * powLo 256 F (baseNum β (2 * j + 1)) r

/-- Certified lower bound, numerator over `2^256`, of the even terms. -/
def loEven (β r F : ℕ) : ℕ :=
  ∑ j ∈ range 9, Nat.choose 16 (2 * j) * powLo 256 F (baseNum β (2 * j)) r

/-- Certified upper bound, numerator over `2^256`, of the odd terms. -/
def hiOdd (β r F : ℕ) : ℕ :=
  ∑ j ∈ range 8, Nat.choose 16 (2 * j + 1) * powHi 256 F (baseNum β (2 * j + 1)) r

/-- The term `(1 - (1 - (1 - 2^-10)^k) / 2^β)^r` scaled by `2^256`. -/
theorem term_eq (β r k : ℕ) (h : 10 * k + β ≤ 256) :
    (1 - (1 - (1 - 1 / 2 ^ 10 : ℝ) ^ k) / ((2 ^ β : ℕ) : ℝ)) ^ r =
      ((baseNum β k : ℝ) / 2 ^ 256) ^ r := by
  rw [baseNum_div β k h]
  push_cast
  rfl

theorem coverBinom_split (β r : ℕ) (hβ : β ≤ 96) :
    coverBinom (2 ^ β) r =
      (∑ j ∈ range 9, (Nat.choose 16 (2 * j) : ℝ) * ((baseNum β (2 * j) : ℝ) / 2 ^ 256) ^ r) -
      ∑ j ∈ range 8, (Nat.choose 16 (2 * j + 1) : ℝ) *
        ((baseNum β (2 * j + 1) : ℝ) / 2 ^ 256) ^ r := by
  rw [coverBinom_eq_pgf]
  simp_rw [mul_assoc]
  rw [alt_sum_17 (fun k => (Nat.choose 16 k : ℝ) *
    (1 - (1 - (1 - 1 / 2 ^ 10 : ℝ) ^ k) / ((2 ^ β : ℕ) : ℝ)) ^ r)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [term_eq β r (2 * j) (by simp at hj; omega)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [term_eq β r (2 * j + 1) (by simp at hj; omega)]

theorem coverBinom_le_cert (β r F : ℕ) (hβ : β ≤ 96) (hr : r < 2 ^ F) :
    coverBinom (2 ^ β) r ≤ ((hiEven β r F : ℝ) - loOdd β r F) / 2 ^ 256 := by
  have hD : (0 : ℝ) < 2 ^ 256 := by positivity
  rw [coverBinom_split β r hβ, le_div_iff₀ hD, sub_mul, Finset.sum_mul, Finset.sum_mul, hiEven,
    loOdd]
  push_cast
  refine sub_le_sub (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_powHi 256 F _ r hr) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (powLo_le 256 F _ r hr) (by positivity)

theorem cert_le_coverBinom (β r F : ℕ) (hβ : β ≤ 96) (hr : r < 2 ^ F) :
    ((loEven β r F : ℝ) - hiOdd β r F) / 2 ^ 256 ≤ coverBinom (2 ^ β) r := by
  have hD : (0 : ℝ) < 2 ^ 256 := by positivity
  rw [coverBinom_split β r hβ, div_le_iff₀ hD, sub_mul, Finset.sum_mul, Finset.sum_mul, loEven,
    hiOdd]
  push_cast
  refine sub_le_sub (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (powLo_le 256 F _ r hr) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_powHi 256 F _ r hr) (by positivity)

theorem upper_of_check {H L a d c : ℕ} (hd : 0 < d)
    (h : H * (d * 2 ^ c) ≤ a * 2 ^ 256 + L * (d * 2 ^ c)) :
    ((H : ℝ) - L) / 2 ^ 256 ≤ (a : ℝ) / d / 2 ^ c := by
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h'
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem lower_of_check {H L a d c : ℕ} (hd : 0 < d)
    (h : a * 2 ^ 256 + L * (d * 2 ^ c) ≤ H * (d * 2 ^ c)) :
    (a : ℝ) / d / 2 ^ c ≤ ((H : ℝ) - L) / 2 ^ 256 := by
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h'
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Automated profile: `B = 2^28` kept instances, `r = 32610000` signatures. -/
theorem automated_le : coverBinom (2 ^ 28) 32610000 ≤ 13343 / 10000 / 2 ^ 144 := by
  refine (coverBinom_le_cert 28 32610000 26 (by norm_num) (by norm_num)).trans ?_
  have h := upper_of_check (H := hiEven 28 32610000 26) (L := loOdd 28 32610000 26)
    (a := 13343) (d := 10000) (c := 144) (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem automated_ge : 13342 / 10000 / 2 ^ 144 ≤ coverBinom (2 ^ 28) 32610000 := by
  refine le_trans ?_ (cert_le_coverBinom 28 32610000 26 (by norm_num) (by norm_num))
  have h := lower_of_check (H := loEven 28 32610000 26) (L := hiOdd 28 32610000 26)
    (a := 13342) (d := 10000) (c := 144) (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem standard_coverBinom_le : coverBinom (2 ^ 20) 340000 ≤ 12395 / 10000 / 2 ^ 137 := by
  refine (coverBinom_le_cert 20 340000 19 (by norm_num) (by norm_num)).trans ?_
  have h := upper_of_check (H := hiEven 20 340000 19) (L := loOdd 20 340000 19)
    (a := 12395) (d := 10000) (c := 137) (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem standard_coverBinom_ge : 12394 / 10000 / 2 ^ 137 ≤ coverBinom (2 ^ 20) 340000 := by
  refine le_trans ?_ (cert_le_coverBinom 20 340000 19 (by norm_num) (by norm_num))
  have h := lower_of_check (H := loEven 20 340000 19) (L := hiOdd 20 340000 19)
    (a := 12394) (d := 10000) (c := 137) (by norm_num) (by decide +kernel)
  exact_mod_cast h

/-- Standard profile: `B = 2^20` kept instances out of `2^28`, `r = 340000` signatures. -/
theorem standard_le :
    (2 ^ 20 / 2 ^ 28 : ℝ) * coverBinom (2 ^ 20) 340000 ≤ 12395 / 10000 / 2 ^ 145 := by
  have h := mul_le_mul_of_nonneg_left standard_coverBinom_le
    (by positivity : (0 : ℝ) ≤ 2 ^ 20 / 2 ^ 28)
  refine h.trans_eq ?_
  norm_num

theorem standard_ge :
    12394 / 10000 / 2 ^ 145 ≤ (2 ^ 20 / 2 ^ 28 : ℝ) * coverBinom (2 ^ 20) 340000 := by
  have h := mul_le_mul_of_nonneg_left standard_coverBinom_ge
    (by positivity : (0 : ℝ) ≤ 2 ^ 20 / 2 ^ 28)
  refine le_of_eq_of_le ?_ h
  norm_num

end leanSphincs.Quantum.Certificate

end
