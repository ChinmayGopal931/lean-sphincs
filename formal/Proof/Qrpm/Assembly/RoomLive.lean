module

public import Proof.Qrpm.Assembly.RoomGrade
public import Proof.Qrpm.Assembly.LiveMass

@[expose] public section

/-!
# Room for the live projections

The live projections `Live.live_rate`, `Live.live_cap` charge the occupied rows of the register,
bounded through the actual grade (`occupancy`). Here the support is relaxed:

* `k_next_le`, `k'_next_le`: `Live.k_next`, `Live.k'_next` at any occupancy `n`.
* `occupancy_le`: actual grade at most `G` with `G + 2^76 ≤ n` puts at most `n` rates and `n`
  capacities in the register.
* `live_rate_room`, `live_cap_room`: support of grade at most `2^72` (instead of
  `6 q + graphReads p`) keeps the constants `2^-433`, `2^-435` of `live_rate`, `live_cap`.
* `live_rate_wide`, `live_cap_wide`: support of grade at most `2^79` widens them to `2^-430`,
  `2^-432`; `live_amplitude_wide`: their amplitudes over all trials still sum below `2^-178`.
* `live_room`, `live_wide`: the internal reads `readK`, `readK'` of the projections keep the
  support of the actual grade on any register, raising it by at most one (`query_grade`), in the
  diagonal form the projections take.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Room

open QuantumBridge Load Live _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly Stopped

section generic

open scoped Classical

variable {X₀ Z₀ M S : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [AddCommGroup X₀] [AddCommGroup Z₀]

private theorem subset_filter {A : Type} [Fintype A] {p q : A → Prop}
    [DecidablePred q] (h : ∀ a, p a → q a) :
    @Finset.filter A p (fun _ ↦ Classical.propDecidable _) univ ⊆ univ.filter q := fun a ha ↦
  mem_filter.mpr ⟨mem_univ a, h a (mem_filter.mp ha).2⟩

/-- Live K to K' collision mass at any occupancy `n` of the rates. -/
theorem k_next_le (n : ℕ) (m₀ : Finset S × M) (x : X₀)
    (u : (Finset S × M) → Option Z₀ → Finset S × M)
    (g : Z₀ → X₀) (hg : ∀ y, #(univ.filter fun z ↦ g z = y) ≤ 4)
    {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X₀ Z₀ S M))
    (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix)
    (hn : ∀ a, ρ.matrix a a ≠ 0 → #(rates a.2) ≤ n) :
    ∑ z, ∑ m, diagMass {a | ¬Fresh true (g z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((n*4 : ℕ) : ℝ≥0∞) * (Fintype.card Z₀ : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine downstream m₀ (.readK x u) (fun z m ↦ (some z,m)) false x u
    (fun _ _ ↦ rfl) (fun z ↦ {s | ¬Fresh true (g z) s}) ?_ E e ρ hf _ ?_
  · intro z m t s h
    simp only [Set.mem_ofPred_eq, ← rate_iff,
      rates_eq (x := x) (u := u) (r := (some z,m)) (t := t) (s := s) h]
  · intro a h
    refine le_trans (card_le_card ?_) ((preimage_count g (rates a.2) 4 hg).trans
      (Nat.mul_le_mul_right _ (hn a h)))
    exact subset_filter fun z ↦ (rate_iff (g z) a.2).mpr

/-- Live K' to H collision mass at any occupancy `n` of the capacities. -/
theorem k'_next_le (n : ℕ) (m₀ : Finset S × M) (x : X₀)
    (u : (Finset S × M) → Option Z₀ → Finset S × M)
    (c : Z₀) {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X₀ Z₀ S M))
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix)
    (hn : ∀ a, ρ.matrix a a ≠ 0 → #(caps a.2) ≤ n) :
    ∑ z, ∑ m, diagMass {a | ¬FreshH (c + z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        (n : ℝ≥0∞) * (Fintype.card Z₀ : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine downstream m₀ (.readK' x u) (fun z m ↦ (some z,m)) true x u
    (fun _ _ ↦ rfl) (fun z ↦ {s | ¬FreshH (c + z) s}) ?_ E e ρ hf _ ?_
  · intro z m t s h
    simp only [Set.mem_ofPred_eq, ← cap_iff,
      caps_eq (x := x) (u := u) (r := (some z,m)) (t := t) (s := s) h]
  · intro a h
    refine le_trans (card_le_card ?_) ((translate_count c (caps a.2)).trans (hn a h))
    exact subset_filter fun z ↦ (cap_iff (c + z) a.2).mpr

end generic

section actual

open Spec Private StaticWave Paths Core Curves GraphRuntime.Staged.Pruning

variable (p : Profile) (mat : @Mat p.params) (π : Equiv.Perm (X × Z))
  (y : @Paths.Round p.params → X) (f : JointKey)

/-- **Occupancy at any grade**: grade at most `G` and `G + 2^76 ≤ n` give at most `n` rates and
`n` capacities. -/
theorem occupancy_le {N : Type} (s : HwReg X Z N) {G n : ℕ} (hG : G + 2^76 ≤ n)
    (hs : letI := p.params; grade π mat y f s ≤ G) : #(rates s) ≤ n ∧ #(caps s) ≤ n :=
  ⟨(rates_le s _ _ _).trans ((Nat.add_le_add hs (card_hwK'_le p mat π y f)).trans hG),
    (caps_le s _ _ _).trans ((Nat.add_le_add hs (card_hwH_le p mat π y f)).trans hG)⟩

variable {S M : Type} [Fintype M] [DecidableEq M] [Fintype S] [DecidableEq S]
  (m₀ : Finset S × M) (x : X) (u : (Finset S × M) → Option Z → Finset S × M)
  {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X Z S M))

/-- `live_rate` under the relaxed support: actual grade at most `2^72`. -/
theorem live_rate_room
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^72) (ht : Thin π)
    (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Fresh true (π (x,z)).1 a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^433)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine (k_next m₀ x u (fun z ↦ (π (x,z)).1) (ht x) E e ρ hf
    (fun a ha ↦ (occupancy_le p mat π y f a.2 (by norm_num) (hs a ha)).1)).trans ?_
  refine mul_le_mul_left ?_ _
  rw [card_capacity, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    show (4 : ℝ≥0∞) = 2^2 by norm_num, ← pow_add]
  exact (two_pow_mul_inv 79 433).le

/-- `live_cap` under the relaxed support: actual grade at most `2^72`. -/
theorem live_cap_room (c : Z)
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^72)
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Stopped.FreshH (c + z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^435)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine (k'_next m₀ x u c E e ρ hf
    (fun a ha ↦ (occupancy_le p mat π y f a.2 (by norm_num) (hs a ha)).2)).trans ?_
  refine mul_le_mul_left ?_ _
  rw [card_capacity, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact (two_pow_mul_inv 77 435).le

/-- `live_rate` widened: actual grade at most `2^79`, at most `2^-430`. -/
theorem live_rate_wide
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^79) (ht : Thin π)
    (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Fresh true (π (x,z)).1 a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^430)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine (k_next_le (2^80) m₀ x u (fun z ↦ (π (x,z)).1) (ht x) E e ρ hf
    (fun a ha ↦ (occupancy_le p mat π y f a.2 (by norm_num) (hs a ha)).1)).trans ?_
  refine mul_le_mul_left ?_ _
  rw [card_capacity, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    show (4 : ℝ≥0∞) = 2^2 by norm_num, ← pow_add]
  exact (two_pow_mul_inv 82 430).le

/-- `live_cap` widened: actual grade at most `2^79`, at most `2^-432`. -/
theorem live_cap_wide (c : Z)
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^79)
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Stopped.FreshH (c + z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m))
        ρ.matrix) ≤
        ((2 : ℝ≥0∞)^432)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine (k'_next_le (2^80) m₀ x u c E e ρ hf
    (fun a ha ↦ (occupancy_le p mat π y f a.2 (by norm_num) (hs a ha)).2)).trans ?_
  refine mul_le_mul_left ?_ _
  rw [card_capacity, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact (two_pow_mul_inv 80 432).le

/-- The widened live projection costs over all trials, including failures, stay below
`2^-178`. -/
theorem live_amplitude_wide :
    ((p.limit * Stopped.limit p : ℕ) : ℝ≥0∞) *
      (((2 : ℝ≥0∞)^430)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^432)⁻¹ ^ (2⁻¹ : ℝ)) ≤ (2^178)⁻¹ := by
  have ht : p.limit * Stopped.limit p ≤ 2^36 := by cases p <;> decide
  rw [root_inv_pow' 215 430 rfl, root_inv_pow' 216 432 rfl]
  refine (mul_le_mul_left (Nat.cast_le.mpr ht) _).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  ennreal_num

/-- **The internal reads of the live projections on any register**: support of the actual grade
at most `t` gives `t + 1` on every branch of `readK`. -/
theorem live_readK_grade {t : ℕ} {B' : QReg}
    (ℓ : B' ≃ (recHwSpec X Z S M).In (.inl (.inl (.inr (.readK x u)))) × E)
    (r : (recHwSpec X Z S M).Result (.inl (.inl (.inr (.readK x u)))))
    {σ : Matrix (B' × HwReg X Z (Finset S × M)) (B' × HwReg X Z (Finset S × M)) ℂ}
    (hs : letI := p.params; QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) σ) :
    ∀ a, (((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E ℓ).branch r σ) a a ≠ 0 →
      letI := p.params; grade π mat y f a.2 ≤ t + 1 :=
  diag_of_supported (query_grade p mat π y f m₀ _ E ℓ r hs)

/-- The same for `readK'`. -/
theorem live_readK'_grade {t : ℕ} {B' : QReg}
    (ℓ : B' ≃ (recHwSpec X Z S M).In (.inl (.inl (.inr (.readK' x u)))) × E)
    (r : (recHwSpec X Z S M).Result (.inl (.inl (.inr (.readK' x u)))))
    {σ : Matrix (B' × HwReg X Z (Finset S × M)) (B' × HwReg X Z (Finset S × M)) ℂ}
    (hs : letI := p.params; QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) σ) :
    ∀ a, (((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E ℓ).branch r σ) a a ≠ 0 →
      letI := p.params; grade π mat y f a.2 ≤ t + 1 :=
  diag_of_supported (query_grade p mat π y f m₀ _ E ℓ r hs)

/-- **The relaxed support from a run**: `q ≤ 2^65` queries, the graph reads and `2^48` rows of
static key projection give the hypothesis of `live_rate_room`, `live_cap_room`. -/
theorem live_room {q t : ℕ} (hq : q ≤ 2^65) (ht : t ≤ 6 * q + GraphCost.graphReads p + 2^48)
    (hs : letI := p.params; QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) ρ.matrix) :
    ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^72 :=
  fun a ha ↦ (diag_of_supported hs a ha).trans (ht.trans (budget_room p hq))

/-- The relaxed support gives the widened one. -/
theorem live_wide
    (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^72) :
    ∀ a, ρ.matrix a a ≠ 0 → letI := p.params; grade π mat y f a.2 ≤ 2^79 :=
  fun a ha ↦ (hs a ha).trans (by norm_num)

end actual

end leanSphincs.QuantumGame.Qrpm.Room
