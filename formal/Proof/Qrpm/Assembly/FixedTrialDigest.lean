module

public import Proof.Qrpm.Assembly.FixedTrialFrozen
public import Proof.Qrpm.Assembly.Sparse
public import Proof.Quantum.Stopped.Kept

@[expose] public section

/-!
# Digest labels meeting the trial caps, and trial `ξ` meeting the digest `k'` rows

Fix the public pair `(Pb, root)`, the frozen keys `(K0, K0')` (of the joint key `f`) and `π`. A
digest label `d ∈ Lab` (`2^432` of them) reads `h` at `capCell K0 K0' π (hmIn Pb root d)` and `k'` at
`rateOut K0 π (hmIn Pb root d)`. The honest trials, with independent fresh projections `k`, `k'`,
read `k'` at `trialXi P data π k` and `h` at `trialCap P data π k k'`.

* **Distinct `ξ`** (`avg_not_xiInj_le`): for `π` with at most `G ≤ 2^18` capacities per
  rate-to-rate column (`Thin π`: `G = 4`; `PermGood π 18`: `G = 18`), the `ξ` of the active trials
  collide for at most `2^-400` of `k` (distinct trials have distinct rates, so distinct `k` cells).
* **Few digest labels on the trial caps** (`avg_hits_le`, `avg_avg_hits_le`): with at most eight
  labels per cap (`HCapLoad8 Pb root K0 K0' π`, from `HwLoad2`/`HStatic8`), the labels whose cap is
  some trial cap number at most `8 ≤ 2^10` unless two distinct trials both hit the label caps. At
  distinct `ξ` those are two independent fresh `k'` cells: `(2^432 / 2^512)^2 = 2^-160` per pair,
  `2^94` ordered pairs: at most `2^-66` of `k'` (second factorial moment). With the `ξ` collisions:
  **at most `2^-65` over independent `(k, k')`** (`avg_hits_profile`).
* **`K'` overlap with the digest `k'` rows, direct union** (`avg_xiHit_digest_le`): for a finite set
  `Ls` of labels, some trial `ξ` is some `rateOut K0 π (hmIn Pb root d)`, `d ∈ Ls`, for at most
  `#trials · #Ls · G / 2^512` of `k`.
-/

namespace leanSphincs.QuantumGame.Qrpm.FixedTrial

open Finset ENNReal
open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.GraphView Concrete
  Completeness TargetSum leanSphincs.Quantum.Selection StaticWave.GraphSigner Paths
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.QuantumGame.Qrom.Assembly.Commit

/-! ### Fresh cells -/

theorem flag_and (A B : Prop) : flag (A ∧ B) = flag A * flag B := by
  by_cases ha : A <;> by_cases hb : B <;> simp [ha, hb]

/-- **One cell against a function of the others**, at most `G` preimages per value. -/
theorem avg_flag_cell_le {G : ℕ} (a : X) (φ : Z → X) (g : (X → Z) → X)
    (hg : ∀ k v, g (Function.update k a v) = g k)
    (hφ : ∀ ξ, #(univ.filter fun z ↦ φ z = ξ) ≤ G) :
    avg (fun k : X → Z ↦ flag (φ (k a) = g k)) ≤ (G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  rw [Stopped.avg_update a, avg_comm]
  refine avg_le fun k ↦ ?_
  simp only [Function.update_self, hg]
  rw [Load.avg_flag_eq_card, mul_comm]
  exact mul_le_mul' (by exact_mod_cast hφ (g k)) le_rfl

/-- A translated uniform capacity lands in `A` for at most `#A / |Z|`. -/
theorem avg_flag_add_mem_le (z : Z) (A : Finset Z) :
    avg (fun v : Z ↦ flag (z + v ∈ A)) ≤ (#A : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  refine le_trans (avg_mono fun v ↦ flag_mono fun h ↦ ?_)
    ((avg_flag_list A.toList (fun c v ↦ v = c - z) fun c ↦
      Qrom.avg_flag_le_inv_card _ fun s s' h h' ↦ h.trans h'.symm).trans_eq ?_)
  · exact ⟨z + v, mem_toList.2 h, (add_sub_cancel_left z v).symm⟩
  · rw [length_toList]

/-- **Two distinct fresh `k'` cells** both land in `A` for at most `(#A / |Z|)^2`. -/
theorem avg_flag_pair_mem_le {ξ ξ' : X} (hne : ξ ≠ ξ') (z z' : Z) (A : Finset Z) :
    avg (fun k' : X → Z ↦ flag (z + k' ξ ∈ A ∧ z' + k' ξ' ∈ A)) ≤
      ((#A : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹) * ((#A : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹) := by
  rw [Stopped.avg_update ξ]
  simp only [Function.update_self, Function.update_of_ne (Ne.symm hne), flag_and]
  simp only [avg_mul]
  rw [GraphSurrogate.avg_comp_eval ξ' fun w ↦ flag (z' + w ∈ A)]
  simp only [mul_comm _ (avg fun w : Z ↦ flag (z' + w ∈ A))]
  rw [avg_mul, mul_comm]
  exact mul_le_mul' (avg_flag_add_mem_le z A) (avg_flag_add_mem_le z' A)

section scheme

variable [Params] (P : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z))

/-- The `ξ` of the active trials are distinct. -/
def XiInj (k : X → Z) : Prop :=
  ∀ q ∈ trials, ∀ q' ∈ trials, trialXi P data π k q.1 q.2 = trialXi P data π k q'.1 q'.2 → q = q'

theorem length_pairs_le (hkeys : keyBound ≤ 2 ^ 29) :
    (((trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList.length : ℕ) : ℝ≥0∞) ≤
      2 ^ 94 := by
  have h1 : (trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList.length ≤ 2 ^ 94 := by
    rw [length_toList, card_product]
    calc #trials * #trials ≤ 2 ^ 47 * 2 ^ 47 :=
          Nat.mul_le_mul (card_trials_le hkeys) (card_trials_le hkeys)
      _ = 2 ^ 94 := by rw [← pow_add]
  exact_mod_cast h1

variable {P data π}

/-- Distinct active trials have distinct rates. -/
theorem trialRate_ne {q q' : OtsKey × ℕ} (hq : q ∈ trials) (hq' : q' ∈ trials) (hne : q ≠ q') :
    trialRate P data q.1 q.2 ≠ trialRate P data q'.1 q'.2 := fun e ↦
  hne (Prod.ext (trialRate_inj P data ((mem_trials).1 hq).2 ((mem_trials).1 hq').2 e).1
    (trialRate_inj P data ((mem_trials).1 hq).2 ((mem_trials).1 hq').2 e).2)

/-- **The `ξ` collide for at most `#pairs · G / |Z|` of `k`.** -/
theorem avg_not_xiInj_le' {G : ℕ} (hrate : ∀ x ξ, #(univ.filter fun z : Z ↦ (π (x, z)).1 = ξ) ≤ G) :
    avg (fun k : X → Z ↦ flag (¬XiInj P data π k)) ≤
      ((trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList.length : ℝ≥0∞) *
        ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹) := by
  let L := (trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList
  have hpair : ∀ qq : (OtsKey × ℕ) × (OtsKey × ℕ), avg (fun k : X → Z ↦ flag (qq ∈ L ∧
      qq.1 ≠ qq.2 ∧ trialXi P data π k qq.1.1 qq.1.2 = trialXi P data π k qq.2.1 qq.2.2)) ≤
      (G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
    intro qq
    by_cases hm : qq ∈ L ∧ qq.1 ≠ qq.2
    · obtain ⟨h1, h2⟩ := mem_product.1 (mem_toList.1 hm.1)
      have hx := trialRate_ne (P := P) (data := data) h1 h2 hm.2
      refine (avg_mono fun k ↦ flag_mono fun h ↦ h.2.2).trans ?_
      simp only [trialXi_eq]
      exact avg_flag_cell_le (trialRate P data qq.1.1 qq.1.2)
        (fun z ↦ (π (trialRate P data qq.1.1 qq.1.2, z)).1)
        (fun k ↦ (π (trialRate P data qq.2.1 qq.2.2, k (trialRate P data qq.2.1 qq.2.2))).1)
        (fun k v ↦ by rw [Function.update_of_ne (Ne.symm hx)]) (hrate _)
    · refine (avg_le fun k ↦ (flag_false fun h ↦ hm ⟨h.1, h.2.1⟩).le).trans zero_le
  refine le_trans (avg_mono fun k ↦ flag_mono fun hn ↦ ?_) (avg_flag_list L _ hpair)
  simp only [XiInj, not_forall] at hn
  obtain ⟨q, hq, q', hq', he, hne⟩ := hn
  have hm : (q, q') ∈ L := mem_toList.2 (mem_product.2 ⟨hq, hq'⟩)
  exact ⟨(q, q'), hm, hm, hne, he⟩

/-- **Distinct `ξ` except for `2^-400` of `k`**, at most `G ≤ 2^18` per column. -/
theorem avg_not_xiInj_le {G : ℕ} (hG : G ≤ 2 ^ 18)
    (hrate : ∀ x ξ, #(univ.filter fun z : Z ↦ (π (x, z)).1 = ξ) ≤ G)
    (hkeys : keyBound ≤ 2 ^ 29) :
    avg (fun k : X → Z ↦ flag (¬XiInj P data π k)) ≤ ((2 : ℝ≥0∞) ^ 400)⁻¹ := by
  refine (avg_not_xiInj_le' hrate).trans ?_
  have hZ : (Fintype.card Z : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 512 := by
    rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  calc ((trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList.length : ℝ≥0∞) *
        ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹)
      ≤ 2 ^ 94 * ((G : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by
        rw [hZ]
        exact mul_le_mul' (length_pairs_le hkeys) le_rfl
    _ = ((2 ^ 94 * G : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by push_cast; ring
    _ ≤ ((2 : ℝ≥0∞) ^ 400)⁻¹ := natCast_mul_inv_le (m := 112)
        ((Nat.mul_le_mul le_rfl hG).trans_eq (by rw [← pow_add])) (by norm_num)

/-! ### Digest labels on the trial caps -/

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (C : Λ → Z)

variable (P data π) in
/-- The labels whose cap is some trial cap. -/
def hits (k k' : X → Z) : Finset Λ :=
  univ.filter fun d ↦ ∃ q ∈ trials, C d = trialCap P data π k k' q.1 q.2

variable {C}

/-- **More than eight hits need two distinct trials on the label caps**, at most eight labels per
cap. -/
theorem two_of_hits {k k' : X → Z} (hload : ∀ z, #(univ.filter fun d ↦ C d = z) ≤ 8)
    (h : ¬#(hits P data π C k k') ≤ 8) :
    ∃ q ∈ trials, ∃ q' ∈ trials, q ≠ q' ∧ trialCap P data π k k' q.1 q.2 ∈ univ.image C ∧
      trialCap P data π k k' q'.1 q'.2 ∈ univ.image C := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨d0, hd0⟩ : (hits P data π C k k').Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨q0, hq0, e0⟩ := (mem_filter.1 hd0).2
  refine h ((card_le_card fun d hd ↦ ?_).trans (hload (trialCap P data π k k' q0.1 q0.2)))
  obtain ⟨q, hq, e⟩ := (mem_filter.1 hd).2
  have hqq : q = q0 := by
    by_contra hne
    exact hno q hq q0 hq0 hne (mem_image.2 ⟨d, mem_univ _, e⟩)
      (mem_image.2 ⟨d0, mem_univ _, e0⟩)
  subst hqq
  exact mem_filter.2 ⟨mem_univ _, e⟩

/-- **The second factorial moment.** At distinct `ξ` and at most eight labels per cap, more than
eight labels hit the trial caps for at most `#pairs · (#Λ / |Z|)^2` of `k'`. -/
theorem avg_hits_le' {k : X → Z} (hxi : XiInj P data π k)
    (hload : ∀ z, #(univ.filter fun d ↦ C d = z) ≤ 8) :
    avg (fun k' : X → Z ↦ flag (¬#(hits P data π C k k') ≤ 8)) ≤
      ((trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList.length : ℝ≥0∞) *
        (((Fintype.card Λ : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹) *
          ((Fintype.card Λ : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹)) := by
  let L := (trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList
  let A : Finset Z := univ.image C
  have hA : (#A : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤
      (Fintype.card Λ : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ :=
    mul_le_mul' (by exact_mod_cast card_image_le.trans (card_univ (α := Λ)).le) le_rfl
  have hpair : ∀ qq : (OtsKey × ℕ) × (OtsKey × ℕ), avg (fun k' : X → Z ↦ flag (qq ∈ L ∧
      qq.1 ≠ qq.2 ∧ trialCap P data π k k' qq.1.1 qq.1.2 ∈ A ∧
        trialCap P data π k k' qq.2.1 qq.2.2 ∈ A)) ≤
      ((Fintype.card Λ : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹) *
        ((Fintype.card Λ : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹) := by
    intro qq
    by_cases hm : qq ∈ L ∧ qq.1 ≠ qq.2
    · obtain ⟨h1, h2⟩ := mem_product.1 (mem_toList.1 hm.1)
      have hx : trialXi P data π k qq.1.1 qq.1.2 ≠ trialXi P data π k qq.2.1 qq.2.2 :=
        fun e ↦ hm.2 (hxi _ h1 _ h2 e)
      refine (avg_mono fun k' ↦ flag_mono fun h ↦ h.2.2).trans ?_
      simp only [trialCap_eq_z]
      exact (avg_flag_pair_mem_le hx _ _ A).trans (mul_le_mul' hA hA)
    · refine (avg_le fun k' ↦ (flag_false fun h ↦ hm ⟨h.1, h.2.1⟩).le).trans zero_le
  refine le_trans (avg_mono fun k' ↦ flag_mono fun hn ↦ ?_) (avg_flag_list L _ hpair)
  obtain ⟨q, hq, q', hq', hne, h1, h2⟩ := two_of_hits hload hn
  have hm : (q, q') ∈ L := mem_toList.2 (mem_product.2 ⟨hq, hq'⟩)
  exact ⟨(q, q'), hm, hm, hne, h1, h2⟩

/-- **At most eight hits except for `2^-66` of `k'`**, at distinct `ξ`, with at most `2^432`
labels and eight per cap. -/
theorem avg_hits_le {k : X → Z} (hxi : XiInj P data π k)
    (hload : ∀ z, #(univ.filter fun d ↦ C d = z) ≤ 8) (hΛ : Fintype.card Λ ≤ 2 ^ 432)
    (hkeys : keyBound ≤ 2 ^ 29) :
    avg (fun k' : X → Z ↦ flag (¬#(hits P data π C k k') ≤ 8)) ≤ ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
  refine (avg_hits_le' hxi hload).trans ?_
  have hZ : (Fintype.card Z : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 512 := by
    rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  have h80 : (Fintype.card Λ : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 80)⁻¹ := by
    rw [hZ]
    exact natCast_mul_inv_le (m := 432) hΛ (by norm_num)
  have e : ((2 : ℝ≥0∞) ^ 80)⁻¹ * ((2 : ℝ≥0∞) ^ 80)⁻¹ = ((2 : ℝ≥0∞) ^ (94 + 66))⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), ← pow_add]
  calc ((trials ×ˢ trials : Finset ((OtsKey × ℕ) × (OtsKey × ℕ))).toList.length : ℝ≥0∞) *
        (((Fintype.card Λ : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹) *
          ((Fintype.card Λ : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹))
      ≤ 2 ^ 94 * (((2 : ℝ≥0∞) ^ 80)⁻¹ * ((2 : ℝ≥0∞) ^ 80)⁻¹) :=
        mul_le_mul' (length_pairs_le hkeys) (mul_le_mul' h80 h80)
    _ = ((2 : ℝ≥0∞) ^ 66)⁻¹ := by rw [e, Load.two_pow_mul_inv]

/-- **Over independent `(k, k')`: at most eight hits except for `2^-65`.** -/
theorem avg_avg_hits_le {G : ℕ} (hG : G ≤ 2 ^ 18)
    (hrate : ∀ x ξ, #(univ.filter fun z : Z ↦ (π (x, z)).1 = ξ) ≤ G)
    (hload : ∀ z, #(univ.filter fun d ↦ C d = z) ≤ 8) (hΛ : Fintype.card Λ ≤ 2 ^ 432)
    (hkeys : keyBound ≤ 2 ^ 29) :
    avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ flag (¬#(hits P data π C k k') ≤ 8)) ≤
      ((2 : ℝ≥0∞) ^ 65)⁻¹ := by
  calc avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ flag (¬#(hits P data π C k k') ≤ 8))
      ≤ avg (fun k : X → Z ↦ flag (¬XiInj P data π k) + ((2 : ℝ≥0∞) ^ 66)⁻¹) := by
        refine avg_mono fun k ↦ ?_
        by_cases hxi : XiInj P data π k
        · exact (avg_hits_le hxi hload hΛ hkeys).trans le_add_self
        · rw [flag_true hxi]
          exact (avg_le fun _ ↦ (flag_mono fun _ ↦ trivial).trans_eq (flag_true trivial)).trans
            le_self_add
    _ = avg (fun k : X → Z ↦ flag (¬XiInj P data π k)) + ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
        rw [avg_add, avg_const]
    _ ≤ ((2 : ℝ≥0∞) ^ 66)⁻¹ + ((2 : ℝ≥0∞) ^ 66)⁻¹ :=
        add_le_add ((avg_not_xiInj_le hG hrate hkeys).trans
          (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num)))) le_rfl
    _ = 2 ^ 1 * ((2 : ℝ≥0∞) ^ (1 + 65))⁻¹ := by rw [pow_one, two_mul]
    _ = ((2 : ℝ≥0∞) ^ 65)⁻¹ := Load.two_pow_mul_inv 1 65

/-! ### The `H_msg` labels -/

open Model Spec Private Keccak Load in
/-- **The `H_msg` labels at the frozen keys**: with `CapLoad8` at `(K0, K0')`, over independent
fresh `(k, k')`, more than eight digest labels have their frozen cap on a trial cap for at most
`2^-65`; `G` capacities per rate column (`Thin`: `4`, `PermGood π 18`: `18`). -/
theorem avg_avg_hits_hmsg_le {G : ℕ} (hG : G ≤ 2 ^ 18)
    (hrate : ∀ x ξ, #(univ.filter fun z : Z ↦ (π (x, z)).1 = ξ) ≤ G)
    {Pb root : Bytes} {K0 K0' : X → Z} (hload : HCapLoad8 Pb root K0 K0' π)
    (hkeys : keyBound ≤ 2 ^ 29) :
    avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ flag (¬#(hits P data π
      (fun d : Lab ↦ capCell K0 K0' π (hmIn Pb root d)) k k') ≤ 8)) ≤ ((2 : ℝ≥0∞) ^ 65)⁻¹ := by
  have hΛ : Fintype.card Lab ≤ 2 ^ 432 := by
    have h := card_lab
    exact_mod_cast h.le
  exact avg_avg_hits_le hG hrate hload hΛ hkeys

/-! ### `K'` overlap with the digest `k'` rows -/

/-- **Direct union**: some trial `ξ` lies in a set `S` of rates for at most `#trials · #S · G/|Z|`
of `k`. -/
theorem avg_xiHit_le {G : ℕ} (hrate : ∀ x ξ, #(univ.filter fun z : Z ↦ (π (x, z)).1 = ξ) ≤ G)
    (S : Finset X) :
    avg (fun k : X → Z ↦ flag (∃ q ∈ trials, trialXi P data π k q.1 q.2 ∈ S)) ≤
      (#trials : ℝ≥0∞) * ((#S : ℝ≥0∞) * ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹)) := by
  let L := (trials ×ˢ S : Finset ((OtsKey × ℕ) × X)).toList
  have hpair : ∀ qs : (OtsKey × ℕ) × X, avg (fun k : X → Z ↦ flag (qs ∈ L ∧
      trialXi P data π k qs.1.1 qs.1.2 = qs.2)) ≤ (G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
    intro qs
    refine (avg_mono fun k ↦ flag_mono fun h ↦ h.2).trans ?_
    simp only [trialXi_eq]
    exact avg_flag_cell_le (trialRate P data qs.1.1 qs.1.2)
      (fun z ↦ (π (trialRate P data qs.1.1 qs.1.2, z)).1) (fun _ ↦ qs.2) (fun _ _ ↦ rfl)
      (hrate _)
  refine le_trans (avg_mono fun k ↦ flag_mono fun hn ↦ ?_) ((avg_flag_list L _ hpair).trans_eq ?_)
  · obtain ⟨q, hq, hs⟩ := hn
    have hm : (q, trialXi P data π k q.1 q.2) ∈ L := mem_toList.2 (mem_product.2 ⟨hq, hs⟩)
    exact ⟨_, hm, hm, rfl⟩
  · rw [length_toList, card_product]
    push_cast
    ring

open Model Spec Private Keccak Load in
/-- **The digest `k'` rows at the frozen `K0`**: for a finite set `Ls` of digest labels, some trial
`ξ` is the `k'` cell of a label of `Ls` for at most `#trials · #Ls · G / |Z|` of `k`. -/
theorem avg_xiHit_digest_le {G : ℕ}
    (hrate : ∀ x ξ, #(univ.filter fun z : Z ↦ (π (x, z)).1 = ξ) ≤ G) (Pb root : Bytes)
    (K0 : X → Z) (Ls : Finset Lab) :
    avg (fun k : X → Z ↦ flag (∃ q ∈ trials, ∃ d ∈ Ls,
      trialXi P data π k q.1 q.2 = rateOut K0 π (hmIn Pb root d))) ≤
      (#trials : ℝ≥0∞) * ((#Ls : ℝ≥0∞) * ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹)) := by
  refine le_trans (avg_mono fun k ↦ flag_mono fun h ↦ ?_)
    ((avg_xiHit_le (P := P) (data := data) hrate
      (Ls.image fun d ↦ rateOut K0 π (hmIn Pb root d))).trans
      (mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast card_image_le) le_rfl)))
  obtain ⟨q, hq, d, hd, e⟩ := h
  exact ⟨q, hq, mem_image.2 ⟨d, hd, e.symm⟩⟩

end scheme

/-! ### Per profile -/

open Model Spec Private Keccak Load in
/-- **Per profile, `Thin π`.** -/
theorem avg_hits_thin_profile (p : Spec.Profile) :
    letI := p.params
    ∀ (A : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z)), Live.Thin π →
      ∀ {Pb root : Bytes} {K0 K0' : X → Z}, HCapLoad8 Pb root K0 K0' π →
      avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ flag (¬#(hits A data π
        (fun d : Lab ↦ capCell K0 K0' π (hmIn Pb root d)) k k') ≤ 8)) ≤ ((2 : ℝ≥0∞) ^ 65)⁻¹ :=
  letI := p.params
  fun _ _ _ ht _ _ _ _ hload ↦ avg_avg_hits_hmsg_le (G := 4) (by norm_num) ht hload
    (keyBound_profile_le p)

open Model Spec Private Keccak Load in
/-- **Per profile, `PermGood π 18`.** -/
theorem avg_hits_permGood_profile (p : Spec.Profile) :
    letI := p.params
    ∀ (A : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z)), PermGood π 18 →
      ∀ {Pb root : Bytes} {K0 K0' : X → Z}, HCapLoad8 Pb root K0 K0' π →
      avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ flag (¬#(hits A data π
        (fun d : Lab ↦ capCell K0 K0' π (hmIn Pb root d)) k k') ≤ 8)) ≤ ((2 : ℝ≥0∞) ^ 65)⁻¹ :=
  letI := p.params
  fun _ _ _ hπ _ _ _ _ hload ↦ avg_avg_hits_hmsg_le (G := 18) (by norm_num) hπ.rate hload
    (keyBound_profile_le p)

end leanSphincs.QuantumGame.Qrpm.FixedTrial

end
