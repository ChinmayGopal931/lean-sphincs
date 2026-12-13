module

public import Proof.Qrpm.Assembly.LoadCount
public import Proof.Quantum.Stopped.Bytes
public import Proof.Quantum.Sponge.KeccakBytes
public import Proof.Transfer.Keccak

@[expose] public section

/-!
# `CapLoad8`: the `H_msg` capacity load at Keccak's sizes

The labels of `H_msg` are a request and a randomizer base, `Lab = Req × Base` (`2^432`,
`card_lab`). Under a public pair `(P, root)` of 18 bytes the input of label `(m, b)` is
`Stopped.addr P root m b` (132 bytes, the bytes `Gen.randomizer` hashes at the base `b` for either
profile: `Stopped.randomizer_grindR`), and its permutation input is the first input of Keccak-256,
`hmIn P root (m, b)` on `X × Z` (zero capacity, `hmIn_snd`). The inputs are injective
(`hmIn_injective`, already on the rate: `hmIn_fst_injective`).

Under any Keccak permutation `σ` the `H_msg` digest of a label is the rate of `spongeView σ` at
`hmIn` (`hashBits_addr`); in the transformed coordinates `spongeView σ = spongePerm (h, k, k') π`
this is `rateOut k π + h (capCell k k' π)` (`hashBits_addr_spongePerm`): label `a` reads `h` at the
cell `capCell k k' π (hmIn P root a)`.

`HStatic8` asks for distinct rates and at most eight labels per cell. For every public pair and
every `k`:

* `avg_not_hRateInj_le`: the rates collide for at most `(2^432)² / 2^1088 = 2^-224` of `π`;
* `avg_not_hCapLoad8_le`: at distinct rates, nine labels share a cell for at most
  `(2^432)^9 / (2^512)^8 = 2^-208` of `k'`;
* `avg_not_hStatic8_le`: `HStatic8` fails for at most `2^-224 + 2^-208` of `(π, k')`, also over all
  transformed coordinates (`avg_not_hStatic8_keys_le`) and beside coordinates `W` that determine the
  public pair (`avg_not_hStatic8_rest_le`).
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Load

open Model Spec Private QuantumBridge Keccak

/-! ## Sizes -/

/-- The labels of `H_msg`: a request and a randomizer base. -/
abbrev Lab : Type := Req × Stopped.Base

theorem card_lab : (Fintype.card Lab : ℝ≥0∞) = 2 ^ 432 := by
  rw [Fintype.card_prod, Nat.cast_mul, card_req, Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_add]

theorem card_rate : Fintype.card X = 2 ^ 1088 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_capacity : Fintype.card Z = 2 ^ 512 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- `2^a / 2^(a + b) = 2^-b`. -/
theorem two_pow_mul_inv (a b : ℕ) :
    (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ (a + b))⁻¹ = ((2 : ℝ≥0∞) ^ b)⁻¹ := by
  have h0 : (2 : ℝ≥0∞) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht : (2 : ℝ≥0∞) ^ a ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [pow_add, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), ← mul_assoc, ENNReal.mul_inv_cancel h0 ht,
    one_mul]

/-- **The rate term**: `|Lab|² / |X| = 2^-224`. -/
theorem rateTerm_eq :
    (Fintype.card Lab : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞) ^ 224)⁻¹ := by
  rw [card_lab, card_rate, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  exact two_pow_mul_inv (432 * 2) 224

/-- **The load term at eight**: `|Lab|^9 / |Z|^8 = 2^-208`. -/
theorem loadTerm_eq :
    (Fintype.card Lab : ℝ≥0∞) ^ (8 + 1) * ((Fintype.card Z : ℝ≥0∞) ^ 8)⁻¹ =
      ((2 : ℝ≥0∞) ^ 208)⁻¹ := by
  rw [card_lab, card_capacity, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul]
  exact two_pow_mul_inv (432 * (8 + 1)) 208

/-- The load term at seven (`--load 7`): `|Lab|^8 / |Z|^7 = 2^-128`. -/
theorem loadTerm7_eq :
    (Fintype.card Lab : ℝ≥0∞) ^ (7 + 1) * ((Fintype.card Z : ℝ≥0∞) ^ 7)⁻¹ =
      ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  rw [card_lab, card_capacity, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul]
  exact two_pow_mul_inv (432 * (7 + 1)) 128

/-! ## The `H_msg` inputs -/

/-- **The permutation input of `H_msg` at label `a`** under the public pair `(P, root)`. -/
def hmIn (P root : Bytes) (a : Lab) : X × Z :=
  keccakStateEquiv (Quantum.Layout.firstInput padFirst (Stopped.addr P root a.1 a.2))

/-- The input is the padded block, at zero capacity. -/
theorem hmIn_eq {P root : Bytes} (hP : P.length = N) (hr : root.length = N) (a : Lab) :
    hmIn P root a = (blockOf (padBlock padFirst (Stopped.addr P root a.1 a.2)), 0) := by
  have hl : (Stopped.addr P root a.1 a.2).length < 136 := by
    rw [Stopped.length_addr hP hr]
    norm_num
  rw [hmIn, Quantum.Layout.firstInput, Quantum.Layout.firstBlock_of_lt hl]
  refine (keccakStateEquiv_xorBlock _ _).trans ?_
  rw [keccakStateEquiv_zero, zero_add]

theorem hmIn_snd {P root : Bytes} (hP : P.length = N) (hr : root.length = N) (a : Lab) :
    (hmIn P root a).2 = 0 := by
  rw [hmIn_eq hP hr]

/-- **Distinct labels have distinct inputs.** -/
theorem hmIn_injective {P root : Bytes} (hP : P.length = N) (hr : root.length = N) :
    Function.Injective (hmIn P root) := by
  intro a b h
  have h1 := keccakStateEquiv.injective h
  rw [Quantum.Layout.firstInput_inj] at h1
  have hl (c : Lab) : (Stopped.addr P root c.1 c.2).length < 136 := by
    rw [Stopped.length_addr hP hr]
    norm_num
  have h2 := (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide) (hl a) (hl b) h1).1
  obtain ⟨hm, hb⟩ := Stopped.addr_inj h2
  exact Prod.ext hm hb

/-- **Distinct labels have distinct input rates** (the `k`-cells). -/
theorem hmIn_fst_injective {P root : Bytes} (hP : P.length = N) (hr : root.length = N) :
    Function.Injective fun a ↦ (hmIn P root a).1 := fun a b h ↦
  hmIn_injective hP hr (Prod.ext h ((hmIn_snd hP hr a).trans (hmIn_snd hP hr b).symm))

/-- `spongeView σ` at the input is the state after `H_msg`'s permutation call. -/
theorem spongeView_hmIn (σ : Equiv.Perm KeccakState) (P root : Bytes) (a : Lab) :
    spongeView σ (hmIn P root a) =
      keccakStateEquiv (σ (Quantum.Layout.firstInput padFirst (Stopped.addr P root a.1 a.2))) := by
  rw [spongeView, Equiv.permCongr_apply, hmIn, Equiv.symm_apply_apply]

/-- **The `H_msg` digest of a label** under a Keccak permutation `σ`: the rate of `spongeView σ`
at its input. -/
theorem hashBits_addr (σ : Equiv.Perm KeccakState) {P root : Bytes} (hP : P.length = N)
    (hr : root.length = N) (a : Lab) :
    hashBits σ (Stopped.addr P root a.1 a.2) = out256 (spongeView σ (hmIn P root a)).1 := by
  have hl : (Stopped.addr P root a.1 a.2).length / Keccak.rate = 0 := by
    rw [Stopped.length_addr hP hr]
    rfl
  rw [hashBits_eq_spongeHash, blocks, hl, hmIn_eq hP hr]
  simp only [blockBytes, List.map_cons, List.map_nil, Quantum.Sponge.spongeHash,
    Quantum.Sponge.absorb, List.foldl_cons, List.foldl_nil, Quantum.Sponge.absorbStep, zero_add]

/-- **The `H_msg` digest in the transformed coordinates**: label `a` reads `h` at
`capCell k k' π (hmIn P root a)`. -/
theorem hashBits_addr_spongePerm (σ : Equiv.Perm KeccakState) (h : Z → X) (k k' : X → Z)
    (π : Equiv.Perm (X × Z)) (hσ : spongeView σ = Quantum.spongePerm (h, k, k') π)
    {P root : Bytes} (hP : P.length = N) (hr : root.length = N) (a : Lab) :
    hashBits σ (Stopped.addr P root a.1 a.2) =
      out256 (rateOut k π (hmIn P root a) + h (capCell k k' π (hmIn P root a))) := by
  rw [hashBits_addr σ hP hr, hσ, spongePerm_cell]

/-! ## `CapLoad8` -/

/-- The `H_msg` rates of all labels are distinct. -/
def HRateInj (P root : Bytes) (k : X → Z) (π : Equiv.Perm (X × Z)) : Prop :=
  RateInj k π (hmIn P root)

/-- **`CapLoad8`**: at most eight labels read `h` at any one cell. -/
def HCapLoad8 (P root : Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z)) : Prop :=
  CapLoad 8 fun a ↦ capCell k k' π (hmIn P root a)

/-- **The `H_msg` static condition**: distinct rates and `CapLoad8`. -/
def HStatic8 (P root : Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z)) : Prop :=
  HRateInj P root k π ∧ HCapLoad8 P root k k' π

/-- The labels at a cell. -/
def cellLabels (P root : Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z)) (z : Z) : Finset Lab :=
  univ.filter fun a ↦ capCell k k' π (hmIn P root a) = z

theorem mem_cellLabels {P root : Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)} {z : Z} {a : Lab} :
    a ∈ cellLabels P root k k' π z ↔ capCell k k' π (hmIn P root a) = z := by
  simp [cellLabels]

/-- Under `CapLoad8` every cell carries at most eight labels. -/
theorem card_cellLabels_le {P root : Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)}
    (h : HCapLoad8 P root k k' π) (z : Z) : (cellLabels P root k k' π z).card ≤ 8 :=
  h z

/-- **Rate collisions on `2^432` labels**: at most `2^-224` of `π`, for every `k`. -/
theorem avg_not_hRateInj_le {P root : Bytes} (hP : P.length = N) (hr : root.length = N)
    (k : X → Z) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬HRateInj P root k π)) ≤ ((2 : ℝ≥0∞) ^ 224)⁻¹ :=
  (avg_not_rateInj_le (hmIn P root) (hmIn_injective hP hr) k).trans_eq rateTerm_eq

/-- **Nine labels at one cell**: at distinct rates, at most `2^-208` of `k'`. -/
theorem avg_not_hCapLoad8_le {P root : Bytes} {k : X → Z} {π : Equiv.Perm (X × Z)}
    (hR : HRateInj P root k π) :
    avg (fun k' : X → Z ↦ flag (¬HCapLoad8 P root k k' π)) ≤ ((2 : ℝ≥0∞) ^ 208)⁻¹ :=
  (avg_not_capLoad_le (hmIn P root) hR 8).trans_eq loadTerm_eq

/-- **`CapLoad8` with distinct rates fails for at most `2^-224 + 2^-208`** of `(π, k')`, for every
public pair and every `k`. -/
theorem avg_not_hStatic8_le {P root : Bytes} (hP : P.length = N) (hr : root.length = N)
    (k : X → Z) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ flag (¬HStatic8 P root k k' π)) ≤
      ((2 : ℝ≥0∞) ^ 224)⁻¹ + ((2 : ℝ≥0∞) ^ 208)⁻¹ := by
  rw [← rateTerm_eq, ← loadTerm_eq]
  exact avg_not_static_le (hmIn P root) (hmIn_injective hP hr) k 8

/-- **Over all transformed coordinates** `((h, k, k'), π)`. -/
theorem avg_not_hStatic8_keys_le {P root : Bytes} (hP : P.length = N) (hr : root.length = N) :
    avg (fun ω : Quantum.SpongeKeys X Z × Equiv.Perm (X × Z) ↦
        flag (¬HStatic8 P root ω.1.2.1 ω.1.2.2 ω.2)) ≤
      ((2 : ℝ≥0∞) ^ 224)⁻¹ + ((2 : ℝ≥0∞) ^ 208)⁻¹ := by
  rw [← rateTerm_eq, ← loadTerm_eq]
  exact avg_not_static_keys_le (hmIn P root) (hmIn_injective hP hr) 8

/-- **Beside coordinates `W` determining the public pair** (e.g. the reparametrized structural
outputs, which fix `P` and `root`), with the transformed coordinates uniform and independent. -/
theorem avg_not_hStatic8_rest_le {W : Type} [Fintype W] [Nonempty W] (P root : W → Bytes)
    (hP : ∀ w, (P w).length = N) (hr : ∀ w, (root w).length = N) :
    avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
        flag (¬HStatic8 (P θ.1) (root θ.1) θ.2.1.2.1 θ.2.1.2.2 θ.2.2)) ≤
      ((2 : ℝ≥0∞) ^ 224)⁻¹ + ((2 : ℝ≥0∞) ^ 208)⁻¹ := by
  rw [← rateTerm_eq, ← loadTerm_eq]
  exact avg_not_static_rest_le (fun w ↦ hmIn (P w) (root w))
    (fun w ↦ hmIn_injective (hP w) (hr w)) 8

end leanSphincs.QuantumGame.Qrpm.Load

end
