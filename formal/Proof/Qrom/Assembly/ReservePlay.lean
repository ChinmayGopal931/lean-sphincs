module

public import Proof.Qrom.Assembly.PageMove
public import Proof.Qrom.Assembly.KeepBook

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Graph TargetAssignment _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid leanSphincs.Quantum.Fibers
open leanSphincs.Quantum.Selection (xorTable)
open scoped ENNReal

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests)

def Terminal : Prop :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  ∀ (o : Output) (j : Journal) (t : Cut.Memo) (ρ : SubState (U × Trial.Rt.D)),
    Journal.Fits (pageValid p P w H) (pageReply p P w) j o.2 t → Stable p P w H j ρ →
    (oracle.run₂ .instruments (judge p P w o)).outcomeMeasure ρ Won ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass (event p P w H j j.seen) ρ) (6 * rateH j.seen * Cut.wt ρ)
        (Cut.wt ρ) (2^12) ((2^44)⁻¹)

theorem ready_account (hc : letI := p.params; Commit.Committed (parameter p P w)
    (trialData p P w) (xorTable H)) (ht : Terminal p P w H) : Ready p P w H := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  constructor
  · rintro o j t q s ρ ⟨hl,hi⟩
    refine (ht o j t ρ hl hi).trans (Cut.reserve_mono ?_ ?_ le_rfl le_self_add le_self_add)
    · exact Cut.predicted_current ρ (event_mono p P w H j) _ _
    · exact mul_le_mul_left (Cut.forecast_le monotone_rate) _
  · rintro A o j l t q s ρ ⟨hl,hi⟩
    exact ⟨fun b ↦ ⟨hl,stable_prim p P w H j o ρ hi b⟩,
      Cut.predicted_frame (event p P w H j) j.seen s ρ o⟩
  · rintro A i E e j l t q s ρ _ ⟨hl,hi⟩
    exact ⟨⟨hl,stable_direct p P w H j (hPort i) E e ρ hi⟩,
      bankH_access (parameter p P w) (chains p P w) (forest p P w) (boundaryLabels p P w)
        (rows w) (rootHash p P w) (visited p P w j) (selected p P w H)
        (installed p P w j) (staticAt p P w) j.seen s ρ (hPort i) E e⟩
  · exact request_rule p P w H hc
      (fun j m u ρ hi hm ↦ stable_retain p P w H j m u hm ρ hi)
      (fun e ρ _ _ r ↦ page_complete p P w H e ρ r)

theorem reserve_play {b : Adversary OnlyH} {q : ℕ} (hb : Bounded b q p.limit)
    (ht : letI := p.params; ∀ H, Commit.Committed (parameter p P w) (trialData p P w) (xorTable H) →
      Terminal p P w H) : prunedAt p P w b ≤ (Curves.Qrom.budget p q).event := by
  let _ := p.params
  exact integrate_sectors p P w b q fun H hc ↦ sector_play p P w H hb (ready_account p P w H hc (ht H hc))

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
