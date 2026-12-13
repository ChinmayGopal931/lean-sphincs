module

public import Proof.Qrpm.Assembly.JudgePaid
public import Proof.Qrpm.Assembly.ShadowLedger

@[expose] public section

/-!
# The paid part of the QRPM judge against the book event

`paid_le`: at memory-keeping verifier marks, the paid part is bounded by the reserve of the mass
of `Book.bad π p P T y f t j d`.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Security.Graph Security.GraphView Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Judge
  _root_.Quantum.QuantumRuntime Qrom.Assembly.JudgeLeaf FixedSplit
open scoped Classical ENNReal Kronecker ComplexOrder

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (m₀ : M)

/-- **The paid part against the book event.** -/
theorem paid_le (hπ : PermGood π 18) (t : SpongeKeys X Z) (j : @Journal p.params)
    (d : Multiset (@Security.ForsPrice.View p.params))
    (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop) (I : Store p M → Prop)
    (o : Output)
    (hx : letI := p.params
      Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (Book.bad (M := M) π p P T y f t j d ∪ contactJ (M := M) π p P T y f)
          Inv I Won 829 829 829)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [])
    (ρ : SubState (U × Store p M))
    (hs : QuerySupportedOn (fun m : U × Store p M ↦ m.2) {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × Store p M ↦ dbGrade m.2.1) (Set.Iic (2 ^ 72)) ρ.matrix) :
    letI := p.params
    paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass (Book.bad (M := M) π p P T y f t j d) ρ)
        (6 * Event.qrpmRate (2 ^ 79 + (2 ^ 79 - 1)) d * Cut.wt ρ) (Cut.wt ρ) (2 ^ 12)
        ((2 ^ 42)⁻¹) :=
  paid_le_shadow π p P T y f m₀ hπ Inv I o hx ρ hs hg

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
