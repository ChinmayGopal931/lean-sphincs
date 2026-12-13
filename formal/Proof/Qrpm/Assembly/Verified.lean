module

public import Proof.Qrpm.Assembly.GraphCapped
public import Proof.Quantum.StaticWave.Verified

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Load

open Spec QuantumBridge Private Stopped StaticWave _root_.Quantum _root_.Quantum.Sponge Paths
open scoped ENNReal

local instance : Fintype Sample :=
  instFintypeProd (Word × Table) (SpongeKeys X Z × Equiv.Perm (X × Z))

variable (p : Profile) (a : Adversary Ports)

noncomputable def paid (θ : Sample) : ℝ≥0∞ :=
  verified p θ.1.1 θ.1.2 (rpmAction (perm θ)) a (publicH (perm θ))

theorem paid_eq : (avg fun P ↦ avg fun T ↦ avg fun π ↦
    verified p P T (rpmAction π) a (publicH π)) = avg (paid p a) := by
  let _ := p.params
  rw [avg_prod (paid p a), avg_prod (T := Word) (S := Table)]
  refine avg_congr fun P ↦ avg_congr fun T ↦ ?_
  let g := fun σ : Permutation ↦ verified p P T (rpmAction σ) a (publicH σ)
  exact calc
    avg g = avg (fun φ : Equiv.Perm (X × Z) ↦ g (sigmaOf φ)) :=
      (avg_equiv keccakStateEquiv.permCongr.symm g).symm
    _ = _ := (avg_fst_perm (fun φ ↦ g (sigmaOf φ))).symm.trans
      (avg_spongePerm (fun φ ↦ g (sigmaOf φ))).symm

noncomputable def admissible (θ : Sample) : ℝ≥0∞ := flag (regular p θ) * paid p a θ

theorem admissible_le (θ : Sample) : admissible p a θ ≤ 1 := by
  unfold admissible paid
  by_cases h : regular p θ
  · rw [flag_true h, one_mul]; exact verified_le ..
  · rw [flag_false h, zero_mul]; exact zero_le

theorem paid_le : avg (paid p a) ≤ avg (admissible p a) + ((2 : ℝ≥0∞)^79)⁻¹ + (2^240)⁻¹ := by
  rw [add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (irregular_le p))
  rw [← avg_add]
  refine avg_mono fun θ ↦ ?_
  unfold admissible
  by_cases h : regular p θ
  · simp [h]
  rw [flag_false h, zero_mul, zero_add, flag_true h]
  exact verified_le ..

/-- The transformed sample, including its own actual root and both its actual key functions,
is tested for regularity. No test on the independent, unpatched background permutation. -/
noncomputable def frozenWin (w : Word × Table) : ℝ≥0∞ :=
  letI := p.params
  let M := Core.material p w.1 w.2
  avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
    flag (Function.Injective (capAt M π y f)) * avg fun t : SpongeKeys X Z ↦
      let θ : Sample := (w, overwrite (frozen M π y f) t, π)
      flag (regular p θ) * onLabels p w.1 w.2 (rpmAction (perm θ)) a (publicH (perm θ)) (lab M y)

theorem patch_le (w : Word × Table) :
    (avg fun z : SpongeKeys X Z × Equiv.Perm (X × Z) ↦ admissible p a (w, z)) ≤
      frozenWin p a w + ((2 : ℝ≥0∞)^358)⁻¹ := by
  let _ := p.params
  let M := Core.material p w.1 w.2
  refine le_trans ?_ (add_le_add le_rfl (mask_cost p M))
  rw [avg_prod, avg_comm]
  unfold frozenWin maskBad
  dsimp only
  rw [← avg_add]
  refine avg_mono fun π ↦ ?_
  let F := fun t : SpongeKeys X Z ↦ admissible p a (w, t, π)
  have he : (avg fun y : Round → X ↦ avg fun f : JointKey ↦
      flag (Function.Injective (capAt M π y f)) * avg fun t : SpongeKeys X Z ↦
        let θ : Sample := (w, overwrite (frozen M π y f) t, π)
        flag (regular p θ) * onLabels p w.1 w.2 (rpmAction (perm θ)) a (publicH (perm θ)) (lab M y)) =
      avg fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun y : Round → X ↦
        let A := Paths.table M π k k'
        flag (A.Inj y) * avg fun h ↦ F (A.fillV y h, k, k') := by
    symm
    conv_lhs => enter [1, k]; rw [avg_comm]
    rw [avg_comm]
    refine avg_congr fun y ↦ ?_
    rw [← avg_keys]
    refine (freeze_law M π y F).trans (avg_congr fun f ↦ ?_)
    by_cases hf : Function.Injective (capAt M π y f)
    · refine congrArg (flag (Function.Injective (capAt M π y f)) * ·) (avg_congr fun t ↦ ?_)
      let θ : Sample := (w, overwrite (frozen M π y f) t, π)
      exact congrArg (flag (regular p θ) * ·)
        (verified_eq p w.1 w.2 (rpmAction (perm θ)) a (publicH (perm θ)) (lab M y)
          fun R ↦ GraphLabels.capped_from_paths p w.1 w.2 R π y hf t)
    · rw [flag_false hf, zero_mul, zero_mul]
  rw [he]
  change avg F ≤ _
  rw [avg_prod F, avg_comm, avg_prod, ← avg_add]
  refine avg_mono fun k ↦ ?_
  rw [← avg_add]
  refine avg_mono fun k' ↦ ?_
  let A := Paths.table M π k k'
  let g := fun h ↦ F (h, k, k')
  change avg g ≤ (avg fun y ↦ flag (A.Inj y) * avg fun h ↦ g (A.fillV y h)) +
    avg fun y ↦ flag (¬A.Inj y)
  rw [← A.avg_mask_fn, ← A.avg_flag_not_tab, ← avg_add]
  refine avg_mono fun h ↦ ?_
  by_cases hi : A.Inj (A.tab h)
  · simp [hi]
  · rw [flag_false hi, zero_mul, zero_add, flag_true hi]
    exact admissible_le p a _

theorem private_le_frozenWin : privateWin p a ≤
    (avg (frozenWin p (Surrogates.forget p a)) + (2 ^ 358)⁻¹ + (2 ^ 79)⁻¹ + (2 ^ 240)⁻¹) +
      Wots.qrpmWotsLoss p + windowLoss p := by
  refine (qrpm_private_le_verified p a).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [paid_eq]
  refine (paid_le p _).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [avg_prod, ← avg_const (T := Word × Table) ((2 : ℝ≥0∞)^358)⁻¹, ← avg_add]
  exact avg_mono (patch_le p _)

end leanSphincs.QuantumGame.Qrpm.Load
