module

public import Proof.Qrpm.Assembly.LoadKeccak

@[expose] public section

/-!
# `CapLoad8` at a root that depends on the coordinates

`LoadKeccak` bounds `HStatic8` for a public pair fixed beside the transformed coordinates. Here the
18-byte root may be **any** function of all coordinates, `(h, k, k', π)` included (and of further
coordinates `W` that also fix `P`): a union over the `2^144` possible roots.

To pay for the union the load count is sharpened by unordered witnesses: nine labels at one cell
are a 9-subset of the labels (`exists_of_not_capLoad'`), each constant for `|Z|^-8` of the iid values,
so `C(|L|, 9) / |Z|^8 ≤ 2^-208 / 9! ≤ 2^-226` (`avg_not_capLoad_iid'`, `loadTerm'_le`).

* `avg_not_hStatic8_le'`: for a fixed public pair, `2^-224 + 2^-226` of `(π, k')` for every `k`;
  `avg_not_hStatic8_rest_le'` beside coordinates `W` fixing the pair.
* `avg_not_hStatic8_rootOf_le`: with `P` a function of `W` and the root an arbitrary function of
  `(w, (h, k, k'), π)`, at most `2^144 (2^-224 + 2^-226) = 2^-80 + 2^-82 ≤ 2^-79`;
  `avg_not_hStatic8_rootOf_keys_le` for a fixed `P`.
-/

open Finset
open scoped ENNReal Nat

namespace leanSphincs.QuantumGame.Qrpm.Load

open Model Spec Private QuantumBridge Keccak

/-! ## Unordered witnesses of an overloaded cell -/

section load

variable {L Z : Type} [Fintype L] [DecidableEq L] [Fintype Z] [DecidableEq Z]

/-- **`m + 1` labels at one cell**, unordered: off `CapLoad m`, an `(m + 1)`-set of labels on which
the cell is constant. -/
theorem exists_of_not_capLoad' {m : ℕ} {c : L → Z} (h : ¬CapLoad m c) :
    ∃ T ∈ (univ : Finset L).powersetCard (m + 1), ∃ z, ∀ b ∈ T, c b = z := by
  unfold CapLoad at h
  push Not at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hz)
  exact ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hTc⟩, z, fun b hb ↦ (mem_filter.mp (hT hb)).2⟩

/-- **More than `m` iid uniform values share a cell** for at most `C(|L|, m + 1) / |Z|^m`. -/
theorem avg_not_capLoad_iid' [Nonempty Z] (m : ℕ) :
    avg (fun u : L → Z ↦ flag (¬CapLoad m u)) ≤
      ((Fintype.card L).choose (m + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  let S : Finset (Finset L) := (univ : Finset L).powersetCard (m + 1)
  have hp (T : Finset L) : avg (fun u : L → Z ↦ flag (T ∈ S ∧ ∃ z, ∀ b ∈ T, u b = z)) ≤
      ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
    by_cases hT : T ∈ S
    · have hc : T.card = m + 1 := (mem_powersetCard.mp hT).2
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.card)
      have hJ : (T.erase a).card = m := by rw [card_erase_of_mem ha, hc, Nat.add_sub_cancel]
      rw [← hJ, ← avg_flag_eq_on (notMem_erase a T)]
      refine avg_mono fun u ↦ flag_mono fun h b hb ↦ ?_
      obtain ⟨z, hz⟩ := h.2
      rw [hz b (mem_of_mem_erase hb), hz a ha]
    · exact avg_le fun u ↦ by rw [flag_false fun h ↦ hT h.1]; exact zero_le
  have h := avg_flag_list S.toList _ hp
  refine le_trans (avg_mono fun u ↦ flag_mono fun hu ↦ ?_) (h.trans_eq ?_)
  · obtain ⟨T, hT, z, hz⟩ := exists_of_not_capLoad' hu
    exact ⟨T, mem_toList.mpr hT, hT, z, hz⟩
  · rw [length_toList, card_powersetCard, card_univ]

end load

section bounds

variable {L X Z : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] [Fintype Z]
  [DecidableEq Z] [AddCommGroup Z]

/-- **Loads, unordered**: at distinct rates, more than `m` labels share an `h`-cell for at most
`C(|L|, m + 1) / |Z|^m` of `k'`. -/
theorem avg_not_capLoad_le' (q : L → X × Z) {k : X → Z} {π : Equiv.Perm (X × Z)}
    (hR : RateInj k π q) (m : ℕ) :
    avg (fun k' : X → Z ↦ flag (¬CapLoad m fun a ↦ capCell k k' π (q a))) ≤
      ((Fintype.card L).choose (m + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  have h1 := avg_restrict ⟨fun a ↦ rateOut k π (q a), hR⟩ (fun v : L → Z ↦
    flag (¬CapLoad m fun a ↦ (π ((q a).1, (q a).2 + k (q a).1)).2 + v a))
  have h2 := avg_equiv (Equiv.piCongrRight fun a ↦
    Equiv.addLeft (π ((q a).1, (q a).2 + k (q a).1)).2) (fun u : L → Z ↦ flag (¬CapLoad m u))
  exact h1.trans_le (h2.trans_le (avg_not_capLoad_iid' m))

/-- **The static fraction, unordered loads**, over `(π, k')` for every `k`. -/
theorem avg_not_static_le' (q : L → X × Z) (hq : Function.Injective q) (k : X → Z) (m : ℕ) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ flag (¬Static m k k' π q)) ≤
      (Fintype.card L : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        ((Fintype.card L).choose (m + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  have hpt (π : Equiv.Perm (X × Z)) : avg (fun k' : X → Z ↦ flag (¬Static m k k' π q)) ≤
      flag (¬RateInj k π q) +
        ((Fintype.card L).choose (m + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
    by_cases hR : RateInj k π q
    · rw [flag_false (not_not_intro hR), zero_add]
      exact (avg_mono fun k' ↦ flag_mono fun h h' ↦ h ⟨hR, h'⟩).trans (avg_not_capLoad_le' q hR m)
    · rw [flag_true hR]
      exact (avg_le fun k' ↦ flag_le_one _).trans le_self_add
  calc avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ flag (¬Static m k k' π q))
      ≤ avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬RateInj k π q) +
          ((Fintype.card L).choose (m + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹) :=
        avg_mono hpt
    _ = _ := by rw [avg_add, avg_const]
    _ ≤ _ := add_le_add_left (avg_not_rateInj_le q hq k) _

end bounds

/-! ## Keccak's sizes -/

/-- `2^18 ≤ 9!`. -/
theorem two_pow_18_le_factorial : (2 : ℝ≥0∞) ^ 18 ≤ ((9 ! : ℕ) : ℝ≥0∞) := by
  rw [show (2 : ℝ≥0∞) ^ 18 = ((2 ^ 18 : ℕ) : ℝ≥0∞) by rw [Nat.cast_pow, Nat.cast_ofNat]]
  exact Nat.cast_le.mpr (by norm_num [Nat.factorial])

/-- `C(n, 9) · 9! ≤ n^9`. -/
theorem choose_nine_mul_le (n : ℕ) :
    (n.choose 9 : ℝ≥0∞) * ((9 ! : ℕ) : ℝ≥0∞) ≤ ((n ^ 9 : ℕ) : ℝ≥0∞) := by
  have h := Nat.descFactorial_le_pow n 9
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at h
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr h

/-- **The unordered load term at eight**: `C(|Lab|, 9) / |Z|^8 ≤ 2^-208 / 9! ≤ 2^-226`. -/
theorem loadTerm'_le :
    ((Fintype.card Lab).choose (8 + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ 8)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ 226)⁻¹ := by
  have hN : ((Fintype.card Lab).choose 9 : ℝ≥0∞) * ((9 ! : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ 3888 := by
    refine (choose_nine_mul_le _).trans_eq ?_
    rw [Nat.cast_pow, card_lab, ← pow_mul]
  have h18 : ((Fintype.card Lab).choose 9 : ℝ≥0∞) * 2 ^ 18 ≤ 2 ^ 3888 :=
    le_trans (by gcongr; exact two_pow_18_le_factorial) hN
  have h0 : (2 : ℝ≥0∞) ^ 18 ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht : (2 : ℝ≥0∞) ^ 18 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [card_capacity, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, show 512 * 8 = 4096 from rfl,
    show 8 + 1 = 9 from rfl]
  calc ((Fintype.card Lab).choose 9 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 4096)⁻¹
      = ((Fintype.card Lab).choose 9 : ℝ≥0∞) * 2 ^ 18 * ((2 ^ 18)⁻¹ * (2 ^ 4096)⁻¹) := by
        rw [← mul_assoc, mul_assoc _ (2 ^ 18), ENNReal.mul_inv_cancel h0 ht, mul_one]
    _ ≤ 2 ^ 3888 * ((2 ^ 18)⁻¹ * (2 ^ 4096)⁻¹) := by gcongr
    _ = 2 ^ 3888 * ((2 : ℝ≥0∞) ^ (3888 + 226))⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl h0) (Or.inl ht), ← pow_add]
    _ = ((2 : ℝ≥0∞) ^ 226)⁻¹ := two_pow_mul_inv 3888 226

/-- **`HStatic8`, unordered loads**: `2^-224 + 2^-226` of `(π, k')`, for every public pair and
`k`. -/
theorem avg_not_hStatic8_le' {P root : Bytes} (hP : P.length = N) (hr : root.length = N)
    (k : X → Z) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ flag (¬HStatic8 P root k k' π)) ≤
      ((2 : ℝ≥0∞) ^ 224)⁻¹ + ((2 : ℝ≥0∞) ^ 226)⁻¹ := by
  refine (avg_not_static_le' (hmIn P root) (hmIn_injective hP hr) k 8).trans ?_
  rw [rateTerm_eq]
  exact add_le_add le_rfl loadTerm'_le

/-- **`HStatic8`, unordered loads, beside coordinates `W` fixing the public pair.** -/
theorem avg_not_hStatic8_rest_le' {W : Type} [Fintype W] [Nonempty W] (P root : W → Bytes)
    (hP : ∀ w, (P w).length = N) (hr : ∀ w, (root w).length = N) :
    avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
        flag (¬HStatic8 (P θ.1) (root θ.1) θ.2.1.2.1 θ.2.1.2.2 θ.2.2)) ≤
      ((2 : ℝ≥0∞) ^ 224)⁻¹ + ((2 : ℝ≥0∞) ^ 226)⁻¹ := by
  rw [avg_prod]
  refine avg_le fun w ↦ ?_
  rw [avg_prod, avg_prod]
  refine avg_le fun h ↦ ?_
  rw [avg_prod]
  refine avg_le fun k ↦ ?_
  rw [avg_comm]
  exact avg_not_hStatic8_le' (hP w) (hr w) k

/-! ## The union over roots -/

/-- The 18-byte roots, indexed by bases (big-endian). -/
def rootOfBase (b : Stopped.Base) : Bytes := (Stopped.base.symm b).toList

theorem card_base : (Fintype.card Stopped.Base : ℝ≥0∞) = 2 ^ 144 := by
  rw [Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]

/-- `2^144 (2^-224 + 2^-226) = 2^-80 + 2^-82 ≤ 2^-79`. -/
theorem rootUnion_le :
    (2 : ℝ≥0∞) ^ 144 * (((2 : ℝ≥0∞) ^ 224)⁻¹ + ((2 : ℝ≥0∞) ^ 226)⁻¹) ≤ ((2 : ℝ≥0∞) ^ 79)⁻¹ := by
  have e1 : (2 : ℝ≥0∞) ^ 144 * ((2 : ℝ≥0∞) ^ 224)⁻¹ = ((2 : ℝ≥0∞) ^ 80)⁻¹ :=
    two_pow_mul_inv 144 80
  have e2 : (2 : ℝ≥0∞) ^ 144 * ((2 : ℝ≥0∞) ^ 226)⁻¹ = ((2 : ℝ≥0∞) ^ 82)⁻¹ :=
    two_pow_mul_inv 144 82
  have e3 : (2 : ℝ≥0∞) ^ 1 * ((2 : ℝ≥0∞) ^ 80)⁻¹ = ((2 : ℝ≥0∞) ^ 79)⁻¹ := two_pow_mul_inv 1 79
  have h82 : ((2 : ℝ≥0∞) ^ 82)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 80)⁻¹ :=
    ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num))
  rw [mul_add, e1, e2, ← e3, pow_one, two_mul]
  exact add_le_add le_rfl h82

/-- **`CapLoad8` at a root depending on all coordinates**: `P` a function of `W`, the root an
arbitrary 18-byte function of `(w, (h, k, k'), π)`; at most `2^-79`. -/
theorem avg_not_hStatic8_rootOf_le {W : Type} [Fintype W] [Nonempty W] (P : W → Bytes)
    (hP : ∀ w, (P w).length = N)
    (rootOf : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) → Bytes)
    (hr : ∀ θ, (rootOf θ).length = N) :
    avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
        flag (¬HStatic8 (P θ.1) (rootOf θ) θ.2.1.2.1 θ.2.1.2.2 θ.2.2)) ≤
      ((2 : ℝ≥0∞) ^ 79)⁻¹ := by
  have hp (r : Stopped.Base) : avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
      flag (¬HStatic8 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2)) ≤
      ((2 : ℝ≥0∞) ^ 224)⁻¹ + ((2 : ℝ≥0∞) ^ 226)⁻¹ :=
    avg_not_hStatic8_rest_le' P (fun _ ↦ rootOfBase r) hP fun _ ↦ Vector.length_toList
  have hpt (θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z))) :
      flag (¬HStatic8 (P θ.1) (rootOf θ) θ.2.1.2.1 θ.2.1.2.2 θ.2.2) ≤
        ∑ r : Stopped.Base, flag (¬HStatic8 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2) := by
    have hl : (rootOf θ).length = 18 := hr θ
    obtain ⟨w, e⟩ : ∃ w : Stopped.Base, rootOfBase w = rootOf θ :=
      ⟨Stopped.base (vec (rootOf θ) hl), by rw [rootOfBase, Equiv.symm_apply_apply, vec_toList]⟩
    refine le_trans ?_ (single_le_sum (f := fun r : Stopped.Base ↦
      flag (¬HStatic8 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2))
      (fun _ _ ↦ zero_le) (mem_univ w))
    rw [e]
  calc avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
        flag (¬HStatic8 (P θ.1) (rootOf θ) θ.2.1.2.1 θ.2.1.2.2 θ.2.2))
      ≤ avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
          ∑ r : Stopped.Base,
            flag (¬HStatic8 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2)) :=
        avg_mono hpt
    _ = ∑ r : Stopped.Base, avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
          flag (¬HStatic8 (P θ.1) (rootOfBase r) θ.2.1.2.1 θ.2.1.2.2 θ.2.2)) :=
        avg_finset_sum _ _
    _ ≤ ∑ _r : Stopped.Base, (((2 : ℝ≥0∞) ^ 224)⁻¹ + ((2 : ℝ≥0∞) ^ 226)⁻¹) :=
        sum_le_sum fun r _ ↦ hp r
    _ = (2 : ℝ≥0∞) ^ 144 * (((2 : ℝ≥0∞) ^ 224)⁻¹ + ((2 : ℝ≥0∞) ^ 226)⁻¹) := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_base]
    _ ≤ _ := rootUnion_le

/-- **`CapLoad8` at a root depending on all coordinates, `P` fixed**: at most `2^-79` over
`((h, k, k'), π)`. -/
theorem avg_not_hStatic8_rootOf_keys_le {P : Bytes} (hP : P.length = N)
    (rootOf : Quantum.SpongeKeys X Z × Equiv.Perm (X × Z) → Bytes)
    (hr : ∀ ω, (rootOf ω).length = N) :
    avg (fun ω : Quantum.SpongeKeys X Z × Equiv.Perm (X × Z) ↦
        flag (¬HStatic8 P (rootOf ω) ω.1.2.1 ω.1.2.2 ω.2)) ≤ ((2 : ℝ≥0∞) ^ 79)⁻¹ := by
  have h := avg_not_hStatic8_rootOf_le (W := Unit) (fun _ ↦ P) (fun _ ↦ hP)
    (fun θ ↦ rootOf θ.2) fun θ ↦ hr θ.2
  rw [avg_prod] at h
  exact (avg_const _).symm.trans_le h

end leanSphincs.QuantumGame.Qrpm.Load

end
