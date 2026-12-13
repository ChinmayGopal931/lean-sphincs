module

public import Proof.Qrom.Security
public import Proof.Qrpm.Security
public import Proof.Quantum.Curves.TablesQrom
public import Proof.Quantum.Curves.TablesQrpm
public import Proof.Quantum.Reverse.Security

@[expose] public section

/-!
# Single-user strong unforgeability with quantum adversaries

`QuantumGame.Secure` charges direct oracle calls and signing requests separately. The choice
of a direct port is classical. Coherent port choice uses the same bound at `2*q` queries.
The last eight theorems give explicit bounds throughout the interval `0 ≤ q ≤ 2^64`.
-/

namespace leanSphincs

open QuantumGame QuantumBridge Spec
open scoped ENNReal

/-! ## Independent random functions, queried by XOR -/

section
variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
  (hinj : Set.InjOn enc {m | m.length ≤ 688})
include hinj

theorem qromUnforgeabilityStandard :
    Secure (uniform (QuantumGame.HashWorld D)) quantumHashes (hashHonest enc .standard) 340_000
      (Curves.Qrom.curve .standard) :=
  Qrom.secure_standard enc hinj

theorem qromUnforgeabilityAutomated :
    Secure (uniform (QuantumGame.HashWorld D)) quantumHashes (hashHonest enc .automated) 32_610_000
      (Curves.Qrom.curve .automated) :=
  Qrom.secure_automated enc hinj

end

variable (p : Profile) {q : ℕ}

theorem romWin_le {a : Adversary (romReg Address)} (ha : Bounded a q p.limit) :
    romWin p a ≤ Curves.Qrom.curve p q := Qrom.romWin_le p ha

theorem romWin_half (hq : q ≤ 2^64) {a : Adversary (romReg Address)} (ha : Bounded a q p.limit) :
    romWin p a ≤ 2⁻¹ := Qrom.romWin_half p hq ha

theorem romChoiceWin_le {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg Address)}
    (ha : Bounded a q p.limit) : Choice.romChoiceWin p a ≤ Curves.Qrom.curve p (2*q) :=
  Qrom.romChoiceWin_le p ha

theorem romChoiceWin_half (hq : q ≤ 2^64) {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg Address)}
    (ha : Bounded a q p.limit) : Choice.romChoiceWin p a ≤ 2⁻¹ :=
  Qrom.romChoiceWin_half p hq ha

/-! ## A uniform permutation with forward and inverse XOR ports -/

theorem qrpmUnforgeabilityStandard :
    Secure (uniform PermWorld) quantumPermutation (permHonest .standard) 340_000
      (Curves.Qrpm.curve .standard) := Qrpm.secure_standard

theorem qrpmUnforgeabilityAutomated :
    Secure (uniform PermWorld) quantumPermutation (permHonest .automated) 32_610_000
      (Curves.Qrpm.curve .automated) := Qrpm.secure_automated

/-- `permutationWin` runs `Spec.scheme` over a permutation of the 25 Keccak lanes. -/
theorem permutationWin_le {a : Adversary (rpmReg (X × Z))} (ha : Bounded a q p.limit) :
    permutationWin keccakStateEquiv p a ≤ Curves.Qrpm.curve p q := by
  rw [← sampledWin_qrpm]
  exact Qrpm.secure p q a ha

theorem permutationWin_half (hq : q ≤ 2^64) {a : Adversary (rpmReg (X × Z))}
    (ha : Bounded a q p.limit) : permutationWin keccakStateEquiv p a ≤ 2⁻¹ :=
  (permutationWin_le p ha).trans (Curves.Qrpm.curve_le_half p (hq.trans (by decide)))

theorem rpmChoiceWin_le {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))}
    (ha : Bounded a q p.limit) : Choice.rpmChoiceWin p a ≤ Curves.Qrpm.curve p (2*q) :=
  Qrpm.rpmChoiceWin_le p ha

theorem rpmChoiceWin_half (hq : q ≤ 2^64) {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))}
    (ha : Bounded a q p.limit) : Choice.rpmChoiceWin p a ≤ 2⁻¹ :=
  Qrpm.rpmChoiceWin_half p hq ha

/-! ## The same permutation with measured inputs -/

theorem rpmMeasuredUnforgeabilityStandard :
    Secure (uniform PermWorld) classicalPermutation (permHonest .standard) 340_000
      (fun q ↦ ((q + 829 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 143) := Reverse.secure_standard

theorem rpmMeasuredUnforgeabilityAutomated :
    Secure (uniform PermWorld) classicalPermutation (permHonest .automated) 32_610_000
      (fun q ↦ ((q + 829 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 143) := Reverse.secure_automated

/-! ## Uniform numerical bounds through `2^64` direct or coherent queries -/

private theorem qrom_mono {n : ℕ} (h : q ≤ n) (hn : n ≤ 2^65) :
    Curves.Qrom.curve p q ≤ Curves.Qrom.curve p n := by
  rw [Curves.Qrom.curve_eq p (h.trans hn), Curves.Qrom.curve_eq p hn]
  exact Curves.Qrom.raw_mono p h

private theorem qrpm_mono {n : ℕ} (h : q ≤ n) (hn : n ≤ 2^65) :
    Curves.Qrpm.curve p q ≤ Curves.Qrpm.curve p n := by
  rw [Curves.Qrpm.curve_eq p (h.trans hn), Curves.Qrpm.curve_eq p hn]
  exact Curves.Qrpm.raw_mono p h

theorem romWin_standard_le (hq : q ≤ 2^64) {a : Adversary (romReg Address)}
    (ha : Bounded a q 340_000) : romWin .standard a ≤ 797 / 2^20 :=
  (romWin_le .standard ha).trans ((qrom_mono .standard hq (by decide)).trans
    Curves.Qrom.standard_direct_64)

theorem romChoiceWin_standard_le (hq : q ≤ 2^64) {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg Address)}
    (ha : Bounded a q 340_000) : Choice.romChoiceWin .standard a ≤ 794 / 2^18 :=
  (romChoiceWin_le .standard ha).trans ((qrom_mono .standard (Nat.mul_le_mul_left 2 hq) (by decide)).trans
    Curves.Qrom.standard_coherent_64)

theorem romWin_automated_le (hq : q ≤ 2^64) {a : Adversary (romReg Address)}
    (ha : Bounded a q 32_610_000) : romWin .automated a ≤ 788 / 2^20 :=
  (romWin_le .automated ha).trans ((qrom_mono .automated hq (by decide)).trans
    Curves.Qrom.automated_direct_64)

theorem romChoiceWin_automated_le (hq : q ≤ 2^64) {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg Address)}
    (ha : Bounded a q 32_610_000) : Choice.romChoiceWin .automated a ≤ 787 / 2^18 :=
  (romChoiceWin_le .automated ha).trans ((qrom_mono .automated (Nat.mul_le_mul_left 2 hq) (by decide)).trans
    Curves.Qrom.automated_coherent_64)

theorem permutationWin_standard_le (hq : q ≤ 2^64) {a : Adversary (rpmReg (X × Z))}
    (ha : Bounded a q 340_000) : permutationWin keccakStateEquiv .standard a ≤ 519 / 2^13 :=
  (permutationWin_le .standard ha).trans ((qrpm_mono .standard hq (by decide)).trans
    Curves.Qrpm.standard_direct_64)

theorem rpmChoiceWin_standard_le (hq : q ≤ 2^64) {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))}
    (ha : Bounded a q 340_000) : Choice.rpmChoiceWin .standard a ≤ 517 / 2^11 :=
  (rpmChoiceWin_le .standard ha).trans ((qrpm_mono .standard (Nat.mul_le_mul_left 2 hq) (by decide)).trans
    Curves.Qrpm.standard_coherent_64)

theorem permutationWin_automated_le (hq : q ≤ 2^64) {a : Adversary (rpmReg (X × Z))}
    (ha : Bounded a q 32_610_000) : permutationWin keccakStateEquiv .automated a ≤ 597 / 2^13 :=
  (permutationWin_le .automated ha).trans ((qrpm_mono .automated hq (by decide)).trans
    Curves.Qrpm.automated_direct_64)

theorem rpmChoiceWin_automated_le (hq : q ≤ 2^64) {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))}
    (ha : Bounded a q 32_610_000) : Choice.rpmChoiceWin .automated a ≤ 597 / 2^11 :=
  (rpmChoiceWin_le .automated ha).trans ((qrpm_mono .automated (Nat.mul_le_mul_left 2 hq) (by decide)).trans
    Curves.Qrpm.automated_coherent_64)

end leanSphincs
