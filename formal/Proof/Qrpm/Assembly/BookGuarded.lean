module

public import Proof.Qrpm.Assembly.BookScan

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge Security
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.QuantumRuntime StaticWave.Cut
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial leanSphincs.Quantum.Fibers
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  (us : Req → Mark M) (m₀ : M)

local notation "I₀" => ((∅ : Finset (@Paths.Joint.Coord p.params)), m₀)
local notation "Ac" => account (M := M) π p P T y f t

noncomputable def readAllowance : ℝ≥0∞ := 5 * ((2 : ℝ≥0∞)^120)⁻¹

/-- The inductive estimate for the guarded branches uses no assumption on the
retained message. On a nonzero fresh branch the K rows really are free. -/
def GuardedRule : Prop :=
  letI := p.params
  Prepared π p P T y f t → ∀ {A : QReg} (m : Req) (w : Word) (j : Journal)
    (L : List Trial.Call) (q s n : ℕ) (ρ : SubState (A × Store p M))
    (G : List (Base × HashOutput) → SubState (A × Store p M) → ℝ≥0∞),
    n + 3 * limit p ≤ 2^72 → Trial.Graded π p (material p P T) y f n ρ →
    QuerySupportedOn Prod.snd (Trial.FreshAll (Trial.cells (Trial.dinp p P T y f m)
      (window id (base w) (limit p)))) ρ.matrix →
    (∀ b ∈ window id (base w) (limit p), (frozen (material p P T) π y f).2.1
      (Trial.inState (Trial.dinp p P T y f m b)).1 = none) →
    (∀ tr σ, Trial.Reached I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
      (Trial.dinp p P T y f m) (us m) digestLands (initialHist π L) (window id (base w) (limit p)) ρ tr σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤ (Ac).bound (j.push (page π p P T y f t m w tr)) q s σ) →
    Trial.scanG I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
      (Trial.dinp p P T y f m) (us m) digestLands (initialHist π L) (window id (base w) (limit p)) G ρ
      ^ (2⁻¹ : ℝ) ≤ reserve ((Ac).bank j (s+1) ρ) ((Ac).rate j (s+1) * wt ρ) (wt ρ)
        ((Ac).verify + q) (baseFee s + limit p * readAllowance)

theorem window_of_guarded (h : GuardedRule π p P T y f t us m₀) : WindowRule π p P T y f t us m₀ := by
  let _ := p.params
  intro hp A m w j L q s n ρ G hn hs hg hf hpay hG
  let inp := Trial.dinp p P T y f m
  let bs := window id (base w) (limit p)
  by_cases hw : wt ρ = 0
  · refine (Compare.root_mono ((Trial.payoff_scanV I₀ π inp (us m) digestLands false bs hpay).le ρ)).trans ?_
    rw [hw, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  have hb : limit p ≤ 2^17 := by cases p <;> simp [limit]
  have hnd := Trial.cells_nodup p P T y f m w (n := limit p) (hb.trans (by decide))
  have hc := Trial.scanG_cut I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
    inp (us m) digestLands p (material p P T) y f bs (initialHist π L) hpay hnd hf hg
    (by rw [Trial.length_window]; exact hn : n + 3 * bs.length ≤ 2^72)
    (misses π p P T y f t I₀ inp hp.thin le_rfl bs)
  rw [Trial.length_window] at hc
  have hr := h hp m w j L q s n ρ G hn hg hf (window_off π p P T y f t m w (j := j) hs hf hw) hG
  exact hc.trans ((add_le_add hr le_rfl).trans (absorb (a := readAllowance) le_rfl guards_small hb s _ _ _ _))

end leanSphincs.QuantumGame.Qrpm.Book
