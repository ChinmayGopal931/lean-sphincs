module

public import Proof.Qrom.Assembly.LeafJournal
public import Proof.Qrom.Assembly.JudgeSqrt
public import Proof.Qrom.Assembly.PrunedGame

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Graph TargetAssignment _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid leanSphincs.Quantum.Fibers
open leanSphincs.Quantum.Selection (xorTable)
open scoped ENNReal

attribute [local instance] storeDec

variable (p : Profile)

/-- The QROM rate is independent of grade. The grade hypothesis of the generic sponge
transport is therefore discharged at the finite supremum, without computing a cardinal. -/
theorem supported_sup {A : Type} [Fintype A] (g : A → ℕ) (ρ : SubState A) :
    QuerySupportedOn g (Set.Iic (Finset.univ.sup g)) ρ.matrix := by
  have h (i : A) : g i ≤ Finset.univ.sup g := Finset.le_sup (f := g) (Finset.mem_univ i)
  exact fun i j _ ↦ ⟨h i,h j⟩

theorem terminal (P : Word) (w : @World p.params) (H : Digests)
    (hc : letI := p.params; Commit.Committed (parameter p P w) (trialData p P w) (xorTable H)) :
    Terminal p P w H := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  intro o j t ρ hf hs
  have hsup := leaf_support p P w H j ρ hs
  unfold Trial.DSupp Trial.Supp Trial.dec at hsup
  rw [MatrixMap.amplifyLeft_conj] at hsup
  have hg := supported_sup (fun a : U × Store ↦ dbGrade a.2.1) ρ
  have h := judge_sqrt_event p P w H j o j.seen le_rfl _ _ (held_journal p P w H j hc o t hf)
    ρ hsup hg
  rw [Cut.reserve, show (2 : ℝ≥0∞)^12 = 4096 by norm_num]
  exact h

theorem pruned_le (q : ℕ) (b : Adversary OnlyH) (hb : Bounded b q p.limit) :
    prunedWin p b ≤ (Curves.Qrom.budget p q).event := by
  let _ := p.params
  exact avg_le fun P ↦ avg_le fun w ↦ reserve_play p P w hb (terminal p P w)

theorem ranked : RankedEstimate p :=
  ranked_of_pruned p fun q _ ↦ pruned_le p q

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
