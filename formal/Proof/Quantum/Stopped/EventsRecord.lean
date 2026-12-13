module

public import Proof.Quantum.Hybrid.Mismatch
public import Proof.Quantum.Stopped.Basic

@[expose] public section

/-! # The first record meeting a changed coordinate, across messages

Two hidden-value families agreeing off a set `B` of coordinates differ in their port masses by at
most the record mass of `B` (Mismatch's `totalWeight_le_mismatch`): the trace at the record calls
whose recorded set meets `B`, which is where a run first leaves the common label. Here `B` is the
union, over the messages, of the coordinates changed for each message (its private base or window).

* **Union over messages** (`revW_union_le`, `revW_iUnion_le`): the record mass of the union is at
  most the sum of the record masses. Each summand charges every record meeting that message's
  coordinates, whichever request made it: cross-message (off-diagonal) meetings are paid exactly like
  the diagonal ones.
* **Independent bases** (`uavg_revW_iUnion_le`): with one independent base per message, the changed
  set of `m` depending only on the base of `m`, candidates `J m` each changed for at most an `ε m`
  fraction of bases, and every path recording at most `R m` candidates of `m`, the record mass of the
  union averages to at most `∑ₘ R m · ε m` times the trace.
* **Classical first meetings** (`exists_first_meeting`): in a log of records tagged with the request
  that made them, if some record meets a changed coordinate then there is a first one, all earlier
  records avoiding every changed coordinate, and it is diagonal (`Diag`: meets its own message's
  coordinates) or off-diagonal (`Off`: another message's).
-/

open scoped ENNReal ComplexOrder
open IPFunctor

universe u v w

namespace leanSphincs.QuantumGame.Stopped

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid

section quantum

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  {L : LocalSig.{u, v}} {Ω : QReg → Type w}

/-- A record meeting a union meets one of its parts. -/
theorem revWt_iUnion_le {K : Type*} [Fintype K] [DecidableEq K] (B : K → Finset S)
    (i : (recHwSpec X Z S M).Port)
    (σ : Matrix ((recHwSpec X Z S M).In i × QReg.of (HwReg X Z (Finset S × M)))
      ((recHwSpec X Z S M).In i × QReg.of (HwReg X Z (Finset S × M))) ℂ) :
    revWt X Z M (Finset.univ.biUnion B) i σ ≤ ∑ k, revWt X Z M (B k) i σ := by
  rcases i with i | T
  · simp [revWt, recMeets]
  · by_cases h : Disjoint T (Finset.univ.biUnion B)
    · simp [revWt, recMeets, h]
    · have hk : ∃ k, ¬Disjoint T (B k) := by
        by_contra! hall
        exact h ((Finset.disjoint_biUnion_right _ _ _).mpr fun k _ ↦ hall k)
      obtain ⟨k, hk⟩ := hk
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun k ↦ revWt X Z M (B k) (.inr T) σ) (fun _ _ ↦ zero_le) (Finset.mem_univ k))
      simp [revWt, recMeets, h, hk]

/-- **The record mass of a union of changed sets** is at most the sum of their record masses. -/
theorem revW_iUnion_le (m₀ : Finset S × M) (I : L.Interp) {A : QReg}
    (x : QuantumComp L (recHwSpec X Z S M) Ω A)
    {ρ : Matrix (A × QReg.of (HwReg X Z (Finset S × M))) (A × QReg.of (HwReg X Z (Finset S × M)))
      ℂ} (hρ : ρ.PosSemidef) {K : Type*} [Fintype K] [DecidableEq K] (B : K → Finset S) :
    revW m₀ I (Finset.univ.biUnion B) x ρ ≤ ∑ k, revW m₀ I (B k) x ρ := by
  calc revW m₀ I (Finset.univ.biUnion B) x ρ
      ≤ (runtimeR m₀).totalWeight I (fun i σ ↦ ∑ k, revWt X Z M (B k) i σ) x ρ :=
        totalWeight_le_totalWeight _ I (fun i σ _ ↦ revWt_iUnion_le B i σ) x hρ
    _ = ∑ k, revW m₀ I (B k) x ρ :=
        totalWeight_fintype_sum (runtimeR m₀) I (fun k ↦ revWt X Z M (B k)) x ρ

/-- The record mass of a union of two changed sets. -/
theorem revW_union_le (m₀ : Finset S × M) (I : L.Interp) {A : QReg}
    (x : QuantumComp L (recHwSpec X Z S M) Ω A)
    {ρ : Matrix (A × QReg.of (HwReg X Z (Finset S × M))) (A × QReg.of (HwReg X Z (Finset S × M)))
      ℂ} (hρ : ρ.PosSemidef) (B B' : Finset S) :
    revW m₀ I (B ∪ B') x ρ ≤ revW m₀ I B x ρ + revW m₀ I B' x ρ := by
  have h := revW_iUnion_le m₀ I x hρ (fun b : Bool ↦ if b then B else B')
  have hu : (Finset.univ.biUnion fun b : Bool ↦ if b then B else B') = B ∪ B' := by
    ext s
    simp
  rw [hu, Fintype.sum_bool] at h
  simpa using h

/-- Averaging a function of one coordinate over independent coordinates. -/
theorem uavg_apply_eq {Msg K : Type*} [Fintype Msg] [DecidableEq Msg] [Fintype K] [Nonempty K]
    (m : Msg) (g : K → ℝ≥0∞) : uavg (fun κ : Msg → K ↦ g (κ m)) = uavg g := by
  let e := Equiv.piSplitAt m (fun _ : Msg ↦ K)
  have h : uavg (fun κ : Msg → K ↦ g (κ m)) = uavg (fun t : K × ((j : {j // j ≠ m}) → K) ↦ g t.1) := by
    unfold uavg
    rw [Fintype.card_congr e]
    congr 1
    exact Fintype.sum_equiv e _ _ fun κ ↦ rfl
  rw [h, uavg_pad]

/-- **The record mass of the changed coordinates of all messages, averaged over independent
bases.** The changed set of `m` depends only on the base `κ m`; it lies in the candidates `J m`,
each candidate changed for at most an `ε m` fraction of bases; every path of the reference program
records at most `R m` candidates of `m`, whichever requests make those records. -/
theorem uavg_revW_iUnion_le (m₀ : Finset S × M) (I : L.Interp) {A : QReg}
    (x : QuantumComp L (recHwSpec X Z S M) Ω A)
    {ρ : Matrix (A × QReg.of (HwReg X Z (Finset S × M))) (A × QReg.of (HwReg X Z (Finset S × M)))
      ℂ} (hρ : ρ.PosSemidef) {Msg K : Type*} [Fintype Msg] [DecidableEq Msg] [Fintype K]
    [Nonempty K] (B : Msg → K → Finset S) (J : Msg → Finset S) (hBJ : ∀ m k, B m k ⊆ J m)
    (ε : Msg → ℝ≥0∞)
    (hε : ∀ m, ∀ s ∈ J m, ((Finset.univ.filter fun k ↦ s ∈ B m k).card : ℝ≥0∞) ≤
      ε m * Fintype.card K)
    (R : Msg → ℕ) (hR : ∀ m, IFreeM.IsChargeBound x (portCharge (candCharge X Z M (J m))) (R m)) :
    uavg (fun κ : Msg → K ↦ revW m₀ I (Finset.univ.biUnion fun m ↦ B m (κ m)) x ρ) ≤
      ∑ m, R m * ε m * ENNReal.ofReal ρ.trace.re := by
  have hsum : ∀ (f : Msg → (Msg → K) → ℝ≥0∞), uavg (fun κ ↦ ∑ m, f m κ) = ∑ m, uavg (f m) := by
    intro f
    simp only [uavg, Finset.mul_sum]
    rw [Finset.sum_comm]
  calc uavg (fun κ : Msg → K ↦ revW m₀ I (Finset.univ.biUnion fun m ↦ B m (κ m)) x ρ)
      ≤ uavg (fun κ : Msg → K ↦ ∑ m, revW m₀ I (B m (κ m)) x ρ) :=
        uavg_mono fun κ ↦ revW_iUnion_le m₀ I x hρ fun m ↦ B m (κ m)
    _ = ∑ m, uavg (fun κ : Msg → K ↦ revW m₀ I (B m (κ m)) x ρ) := hsum _
    _ = ∑ m, uavg (fun k ↦ revW m₀ I (B m k) x ρ) :=
        Finset.sum_congr rfl fun m _ ↦ uavg_apply_eq m fun k ↦ revW m₀ I (B m k) x ρ
    _ ≤ ∑ m, R m * ε m * ENNReal.ofReal ρ.trace.re :=
        Finset.sum_le_sum fun m _ ↦
          uavg_revW_le m₀ I x hρ (B m) (J m) (hBJ m) (ε m) (hε m) (hR m)

end quantum

/-! ### Classical first meetings -/

section classical

variable {Msg S : Type} [DecidableEq S]

/-- A record meets the changed coordinates of the message whose request made it. -/
def Diag (B : Msg → Finset S) (r : Msg × Finset S) : Prop :=
  ¬Disjoint r.2 (B r.1)

/-- A record meets the changed coordinates of another message. -/
def Off (B : Msg → Finset S) (r : Msg × Finset S) : Prop :=
  ∃ m, m ≠ r.1 ∧ ¬Disjoint r.2 (B m)

/-- A record meets some changed coordinate exactly when it is diagonal or off-diagonal. -/
theorem meets_iff_diag_or_off (B : Msg → Finset S) (r : Msg × Finset S) :
    (∃ m, ¬Disjoint r.2 (B m)) ↔ Diag B r ∨ Off B r := by
  constructor
  · rintro ⟨m, hm⟩
    by_cases h : m = r.1
    · subst h
      exact Or.inl hm
    · exact Or.inr ⟨m, h, hm⟩
  · rintro (h | ⟨m, -, h⟩)
    · exact ⟨_, h⟩
    · exact ⟨m, h⟩

/-- **The first record meeting a changed coordinate.** If a record of the log meets some message's
changed coordinates, the log splits at a first such record: every earlier record avoids all
changed coordinates, and the first one is diagonal or off-diagonal. -/
theorem exists_first_meeting (B : Msg → Finset S) :
    ∀ rs : List (Msg × Finset S), (∃ r ∈ rs, ∃ m, ¬Disjoint r.2 (B m)) →
      ∃ pre r suf, rs = pre ++ r :: suf ∧ (∀ r' ∈ pre, ∀ m, Disjoint r'.2 (B m)) ∧
        (Diag B r ∨ Off B r)
  | [], h => by simp at h
  | r :: rs, h => by
    by_cases hr : ∃ m, ¬Disjoint r.2 (B m)
    · exact ⟨[], r, rs, rfl, by simp, (meets_iff_diag_or_off B r).mp hr⟩
    · push Not at hr
      obtain ⟨r', hr', hm⟩ := h
      rcases List.mem_cons.mp hr' with rfl | hr'
      · obtain ⟨m, hm⟩ := hm
        exact absurd (hr m) hm
      · obtain ⟨pre, r₀, suf, rfl, hpre, hfirst⟩ := exists_first_meeting B rs ⟨r', hr', hm⟩
        refine ⟨r :: pre, r₀, suf, rfl, fun r'' h'' ↦ ?_, hfirst⟩
        rcases List.mem_cons.mp h'' with rfl | h''
        · exact hr
        · exact hpre r'' h''

end classical

end leanSphincs.QuantumGame.Stopped
