module

public import Proof.Quantum.Games.Public
public import Proof.Quantum.Games.Average

@[expose] public section

namespace leanSphincs.QuantumGame

open _root_.Quantum _root_.Quantum.Qrom Model QuantumBridge Spec
open scoped ENNReal

noncomputable def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Distribution Ω :=
  ⟨fun _ ↦ (Fintype.card Ω : ℝ≥0∞)⁻¹, by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by simp) (by simp)]⟩

section Generic

variable {I Ω : Type} {R : I → QReg} [Fintype Ω] [Nonempty Ω]

theorem sampledWin_uniform (O : Ω → QuantumRuntime (directSpec R)) (h : Ω → Honest)
    (a : Adversary R) :
    sampledWin (uniform Ω) O h a = avg fun ω ↦ winOf (O ω) (h ω) a := by
  rw [sampledWin, tsum_fintype, avg, Finset.mul_sum]
  rfl

theorem sampledWin_unitary (act : Ω → Action R) (h : Ω → Honest) (a : Adversary R) :
    sampledWin (uniform Ω) (fun ω ↦ unitaryOracle (act ω)) h a =
      avg fun ω ↦ win (act ω) (h ω) a := sampledWin_uniform _ _ _

theorem measureAndAnswer_basis {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (f : D → Y) (x : D) (y : Y) :
    (measureAndAnswer f).post (SubState.basis (x,y)) () = SubState.basis (x,y + f x) := by
  have he : ((DSubInstrument.classical (B := fun _ ↦ D) (fun _ : D ↦ ()) id).frame Y).post
      (SubState.basis (x,y)) () = SubState.basis (x,y) := by
    apply SubState.ext
    rw [DSubInstrument.matrix_post, SubState.matrix_basis, DSubInstrument.branch_frame_single,
      DSubInstrument.branch_classical_basis]
    simp [Matrix.single_kronecker_single]
  rw [measureAndAnswer, DSubInstrument.post_bind_unit, he, SubInstrument.post_relabel_basis]
  rfl

theorem lossless_measureAndAnswer {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (f : D → Y) : (measureAndAnswer f).Lossless :=
  ((DSubInstrument.lossless_classical _ _).frame Y).bind fun _ ↦ SubInstrument.lossless_relabel _

end Generic

abbrev PermWorld := Equiv.Perm KeccakState × Seed
abbrev HashWorld (D : Type) := (D → DigestResponse) × (D → ExpansionResponse) × Seed

def permHonest (p : Profile) (w : PermWorld) : Honest := rpmHonest p w.2 w.1

def hashHonest {D : Type} (enc : Bytes → D) (p : Profile) (w : HashWorld D) : Honest :=
  honest p w.2.2 (romHashes enc w.1 w.2.1)

noncomputable def classicalPermutation (w : PermWorld) :=
  classicalRpmOracle (keccakStateEquiv.symm.trans (w.1.trans keccakStateEquiv))

noncomputable def quantumPermutation (w : PermWorld) := unitaryOracle (rpmAction w.1)

variable {D : Type} [Fintype D] [DecidableEq D]

noncomputable def classicalHashes (w : HashWorld D) := classicalRomOracle w.1 w.2.1
noncomputable def quantumHashes (w : HashWorld D) := unitaryOracle (romAct w.1 w.2.1)

theorem sampledWin_qrpm (p : Profile) (a : Adversary (rpmReg (X × Z))) :
    sampledWin (uniform PermWorld) quantumPermutation (permHonest p) a =
      permutationWin keccakStateEquiv p a := by
  rw [sampledWin_uniform, avg_prod, permutationWin_eq]
  rfl

theorem sampledWin_qrom (enc : Bytes → D) (p : Profile) (a : Adversary (romReg D)) :
    sampledWin (uniform (HashWorld D)) quantumHashes (hashHonest enc p) a = romAt enc p a := by
  rw [sampledWin_uniform, avg_prod]
  exact avg_congr fun H ↦ avg_prod (fun t ↦ winOf (quantumHashes (D := D) (H,t))
    (hashHonest enc p (H,t)) a)

/-- The only change between RPM and QRPM here is how the direct ports act. -/
theorem sampledWin_rpm (p : Profile) (a : Adversary (rpmReg (X × Z))) :
    sampledWin (uniform PermWorld) classicalPermutation (permHonest p) a =
      avg fun σ ↦ avg fun s ↦ winOf (classicalPermutation (σ,s)) (schemeAt p s σ) a := by
  rw [sampledWin_uniform, avg_prod]
  simp only [schemeAt_eq, permHonest]

theorem sampledWin_rom (enc : Bytes → D) (p : Profile) (a : Adversary (romReg D)) :
    sampledWin (uniform (HashWorld D)) classicalHashes (hashHonest enc p) a =
      avg fun H ↦ avg fun X ↦ avg fun s ↦ winOf (classicalRomOracle H X)
        (honest p s (romHashes enc H X)) a := by
  rw [sampledWin_uniform, avg_prod]
  exact avg_congr fun H ↦ avg_prod (fun t ↦ winOf (classicalHashes (D := D) (H,t))
    (hashHonest enc p (H,t)) a)

end leanSphincs.QuantumGame
