module

public import Proof.Qrom.Assembly.JudgeEvent

@[expose] public section

/-!
# The judge bound in square-root form

`√P ≤ √potential + 2¹²·√(6 ε tr) + 2⁻⁴⁴·√tr` from the squared read bound of `judge_le`, once the
fixed per-read costs `2/|X| + 2/|Z|` and the read error are below `2⁻⁹⁰`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.JudgeClose

open scoped ENNReal
open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge

/-- The square root on `ℝ≥0∞` as the power `2⁻¹`. -/
noncomputable abbrev rt (x : ℝ≥0∞) : ℝ≥0∞ := x ^ (2⁻¹ : ℝ)

theorem sq_rpow (y : ℝ≥0∞) : (rt (y ^ 2)) = y := by
  unfold rt
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem rt_add (x y : ℝ≥0∞) : (rt (x + y)) ≤ (rt x) + rt y :=
  ENNReal.rpow_add_le_add_rpow x y (by norm_num) (by norm_num)

theorem rt_mul (x y : ℝ≥0∞) : (rt (x * y)) = (rt x) * rt y :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

theorem rt_mono {x y : ℝ≥0∞} (h : x ≤ y) : (rt x) ≤ rt y :=
  ENNReal.rpow_le_rpow h (by norm_num)

/-- **Closing the square root.** -/
theorem close {Pw pot ε a c τ : ℝ≥0∞} (e : ℝ≥0∞) (he : 2 * e = (2 ^ 44 : ℝ≥0∞)⁻¹)
    (ha : 829 * a ≤ e ^ 2) (hc : c ≤ e ^ 2)
    (hP : Pw ≤ ((829 : ℕ) * (rt (ε * τ)) + (rt (pot + (829 : ℕ) * (ε + a) * τ))) ^ 2 + c * τ) :
    (rt Pw) ≤ (rt pot) + 4096 * (rt (6 * ε * τ)) + (2 ^ 44 : ℝ≥0∞)⁻¹ * rt τ := by
  have h1 : (rt Pw) ≤ (829 : ℕ) * (rt (ε * τ)) + (rt (pot + (829 : ℕ) * (ε + a) * τ)) + rt (c * τ) :=
    (rt_mono hP).trans ((rt_add _ _).trans (by rw [sq_rpow]))
  have hsplit : pot + (829 : ℕ) * (ε + a) * τ = pot + 829 * (ε * τ) + (829 * a) * τ := by
    push_cast
    ring
  have h2 : (rt (pot + (829 : ℕ) * (ε + a) * τ)) ≤
      (rt pot) + (rt 829) * (rt (ε * τ)) + (rt ((829 * a) * τ)) := by
    rw [hsplit, ← rt_mul]
    refine (rt_add _ _).trans ?_
    gcongr
    exact rt_add _ _
  have h29 : (rt (829 : ℝ≥0∞)) ≤ 29 := by
    rw [← sq_rpow 29]
    exact rt_mono (by norm_num)
  have h6 : (1 : ℝ≥0∞) ≤ rt 6 := by
    rw [← ENNReal.one_rpow (2⁻¹ : ℝ)]
    exact rt_mono (by norm_num)
  have he2 : ∀ x, (rt (e ^ 2 * x)) = e * rt x := fun x ↦ by rw [rt_mul, sq_rpow]
  have hA : (rt ((829 * a) * τ)) ≤ e * rt τ :=
    (rt_mono (by gcongr)).trans_eq (he2 τ)
  have hC : (rt (c * τ)) ≤ e * rt τ := (rt_mono (by gcongr)).trans_eq (he2 τ)
  have hmain : ((829 : ℕ) : ℝ≥0∞) * (rt (ε * τ)) + (rt 829) * (rt (ε * τ)) ≤
      4096 * (rt (6 * ε * τ)) := by
    rw [mul_assoc 6, rt_mul 6, ← add_mul, ← mul_assoc]
    gcongr
    calc ((829 : ℕ) : ℝ≥0∞) + (rt 829) ≤ 829 + 29 := by
          push_cast
          gcongr
      _ ≤ 4096 * 1 := by norm_num
      _ ≤ 4096 * rt 6 := by gcongr
  calc (rt Pw) ≤ (829 : ℕ) * (rt (ε * τ)) + ((rt pot) + (rt 829) * (rt (ε * τ)) + e * rt τ) + e * rt τ :=
        h1.trans (by gcongr; exact h2.trans (by gcongr))
    _ = (rt pot) + (((829 : ℕ) : ℝ≥0∞) * (rt (ε * τ)) + (rt 829) * (rt (ε * τ))) + (2 * e) * rt τ := by
        ring
    _ ≤ (rt pot) + 4096 * (rt (6 * ε * τ)) + (2 ^ 44 : ℝ≥0∞)⁻¹ * rt τ := by
        rw [he]
        gcongr

theorem two_mul_half : 2 * ((2 ^ 44 : ℝ≥0∞)⁻¹ / 2) = (2 ^ 44 : ℝ≥0∞)⁻¹ :=
  ENNReal.mul_div_cancel (by norm_num) (by norm_num)

theorem card_address_ge : (2 ^ 256 : ℝ≥0∞) ≤ Fintype.card Address := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  calc (2 ^ 256 : ℝ≥0∞) ≤ 256 ^ 688 := by
        rw [show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ 689 * 256 ^ 688 := le_mul_of_one_le_left' (by norm_num)

theorem small_num : (829 : ℝ≥0∞) * (2 / 2 ^ 256 + 2 / 2 ^ 256) ≤ ((2 ^ 44 : ℝ≥0∞)⁻¹ / 2) ^ 2 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

variable [Params]

theorem small_a : (829 : ℝ≥0∞) * (2 / (Fintype.card DigestResponse : ℝ≥0∞) +
    2 / (Fintype.card Address : ℝ≥0∞)) ≤ ((2 ^ 44 : ℝ≥0∞)⁻¹ / 2) ^ 2 := by
  refine le_trans ?_ small_num
  rw [Graph.card_digestResponse]
  gcongr
  exact card_address_ge

theorem small_c : ENNReal.ofReal (readError DigestResponse Address 829 0 0) ≤
    ((2 ^ 44 : ℝ≥0∞)⁻¹ / 2) ^ 2 := by
  rw [ENNReal.ofReal_le_iff_le_toReal (by finiteness)]
  simp only [readError, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, Nat.cast_zero, add_zero, zero_div]
  rw [card_digestResponse_real]
  norm_num

end leanSphincs.QuantumGame.Qrom.Assembly.JudgeClose
