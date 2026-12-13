module

public import Proof.Qrpm.Assembly.BookGuarded
public import Proof.Qrpm.Assembly.BookCross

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

/-- The static table fixes each selection. The post-event ignores precisely the pairs on
this scan. Prices are averaged over its stopped kept view; the remaining cost is uniform. -/
theorem guarded : GuardedRule π p P T y f t us m₀ := by
  let _ := p.params
  let _ : Nonempty ForsPrice.View := ⟨outputKept default⟩
  intro hp A m w j L q s n ρ G hn hg hf hoff hG
  let B := bad (M := M) π p P T y f t
  let r := page π p P T y f t m w
  let inp := Trial.dinp p P T y f m
  let bs := window id (base w) (limit p)
  have hlim : limit p ≤ 2^17 := by cases p <;> simp [limit]
  have hnd := Trial.cells_nodup p P T y f m w (n := limit p) (hlim.trans (by decide))
  have hbb : ∀ tr d, B (j.push (r tr)) d ⊆ B j d :=
    fun _ _ ↦ bad_anti_pages (fun _ hx ↦ List.mem_cons_of_mem _ hx)
  have hbudget : n + 3 * bs.length ≤ 2^72 := by rw [Trial.length_window]; exact hn
  refine (Trial.scan_reserve I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π) inp (us m)
    digestLands p (material p P T) y f (view := outputKept) fibers_landedHit (B j)
    (fun tr ↦ B (j.push (r tr))) hbb price price_mono j.seen s ((Ac).verify + q) (baseFee s)
    (ηK := crossingFee) (ηK' := crossingFee) (ηH := 0) bs (initialHist π L) (G := G)
    hnd hf hg hbudget (fun _ _ hd ↦ mass_subset _ ρ (bad_mono hd)) ?_ ?_).trans ?_
  · exact fun tr d hsub ↦ crossings π p P T y f t hp I₀ (us m) m w j tr d
      (fun b hb ↦ hoff b (hsub b hb))
  · intro tr σ hr _
    have h := hG tr σ hr
    change _ ≤ reserve (predicted (B (j.push (r tr))) (j.push (r tr)).seen s σ)
      (forecast price (j.push (r tr)).seen s * wt σ) (wt σ) ((Ac).verify + q) (baseFee s) at h
    rw [Journal.seen_push] at h
    exact h
  · rw [Trial.length_window]
    exact reserve_mono le_rfl le_rfl le_rfl le_rfl
      (add_le_add le_rfl (mul_le_mul' le_rfl (crossing_small witness_small)))

theorem fresh_rule : FreshRule π p P T y f t us m₀ :=
  fresh_of_window π p P T y f t us m₀
    (window_of_guarded π p P T y f t us m₀ (guarded π p P T y f t us m₀))

end leanSphincs.QuantumGame.Qrpm.Book
