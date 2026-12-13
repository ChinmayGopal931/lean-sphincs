module

public import Proof.Qrpm.Assembly.JudgeBookSupp
public import Proof.Qrpm.Assembly.JudgeCasesLeaf

@[expose] public section

/-!
# The leaf rule of the QRPM book

`leaf`: on a prepared world without surrogate coordinate hit, the paid winning mass of the judge
on every valid account state is at most the account's bound, the `leaf` rule of `Book.play`.
The judge is held in `bad … j j.seen ∪ contactJ` (`JudgeCases.leaf_held`), with the support of
the state's invariants (`supp_of_state`), through `leaf_of_held`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  GraphRuntime.Staged.Pruning _root_.Quantum _root_.Quantum.Sponge
open scoped Classical ENNReal Kronecker

variable {M : Type} [Fintype M] [DecidableEq M]

/-- **The leaf rule of the QRPM book.** -/
theorem leaf (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
    (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (m₀ : M)
    (hP : Prepared π p P T y f t)
    (hSur : letI := p.params; ¬GraphSurrogate.SurrogateHit (material p P T)
      (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y) :
    ∀ (o : Output) h mo q s (ρ : SubState (U × Store p M)),
      (account (M := M) π p P T y f t).valid h o.2 mo q s ρ →
      paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
        (account (M := M) π p P T y f t).bound h q s ρ := by
  let _ : Params := p.params
  exact leaf_of_held π p P T y f t m₀ hP.perm (fun j Wm ↦ Deploy.SafeW π p P T y f j.batches Wm.1)
    (fun j L ↦ JudgeCases.leafI (M := M) π p P T y f t j L) hSur
    (fun hSur o _ _ _ _ _ _ hv hsaved _ _ ↦ JudgeCases.leaf_held o t hP hSur hv.fits hsaved)
    (fun _ _ _ _ _ _ _ ⟨_, _, _, hst⟩ ↦ (supp_of_state π p P T y f t hst).mono
      fun _ hs ↦ ⟨hs.1, hs.2.1, hs.2.1, hs.2.2.1, hs.2.2.2.2⟩)

end leanSphincs.QuantumGame.Qrpm.Book

end
