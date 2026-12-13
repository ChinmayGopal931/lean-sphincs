module

public import Proof.Qrom.Assembly.ReserveBook

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Graph TargetAssignment _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid leanSphincs.Quantum.Fibers
open Base.Domination
open scoped ENNReal Classical

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests)
  {A E : QReg} (e : A ≃ U × E) (m : Req) (u : Word) (ρ : SubState (A × (@Trial.Rt p.params).D))
  (k : Resp → SubState ((U × E) × (@Trial.Rt p.params).D) → ℝ≥0∞) (hk : ∀ a, Cut.Payoff (k a))
  (j : @Journal p.params) (q s : ℕ)

noncomputable def residual (tr : List (Base × HashOutput)) :=
  ∑' a, k a ((Trial.tailRun p P w e tr).post (Trial.scanned p P w m u ρ tr) a)

include hk in
theorem residual_sum : letI := p.params
    (∑' a, k a ((Cut.request Trial.Rt w (issue p P w) m E e u).post ρ a)) =
      ∑' tr, residual p P w e m u ρ k tr := by
  let _ := p.params
  rw [Trial.request_eq, Cut.Payoff.bind_sum _ _ k hk, tsum_fintype, Fintype.sum_unique]
  exact Cut.Payoff.bind_sum _ _ _ hk _

include hk in
theorem residual_le (tr : List (Base × HashOutput)) :
    residual p P w e m u ρ k tr ≤ Cut.wt (Trial.scanned p P w m u ρ tr) :=
  (Cut.Payoff.instrument (Trial.tailRun p P w e tr) k hk).le _

theorem monotone_rate [Params] : Monotone' (fun d ↦ 6 * rateH d) :=
  fun d d' h ↦ mul_le_mul_right (add_le_add le_rfl (ForsPrice.price_mono d d' h)) _

theorem monotone_bank : letI := p.params
    Monotone' (fun d ↦ Cut.mass (event p P w H j d) ρ) := by
  let _ := p.params
  intro d d' hd
  exact Cut.mass_subset _ ρ (badH_increase _ _ _ _ _ _ _ _ _ _ hd)

theorem prob_support (tr : List (Base × HashOutput)) (ht : Trial.prob p u tr ≠ 0) :
    letI := p.params
    ∃ g, tr = grindR digestLands g (window id (base u) (limit p)) := by
  let _ := p.params
  by_contra! h
  apply ht
  unfold Trial.prob Cut.trajectory
  exact (avg_congr (g := fun _ : Base → HashOutput ↦ (0 : ℝ≥0∞))
    fun g ↦ ite_eq_right (Ne.symm (h g))).trans (avg_const _)

include hk in
/-- Each continuation on a nonzero first-visit scan spends the next page's
reserve. Integrate over the *entire* stopped scan, not only its final cell. -/
theorem fresh_reserve (hc : letI := p.params; Commit.Committed (parameter p P w)
      (trialData p P w) (leanSphincs.Quantum.Selection.xorTable H))
    (hf : Trial.readyScan p P w m u ρ)
    (h : letI := p.params; ∀ r : Page, r.msg = m → r.word = u → pageValid p P w H r →
      residual p P w e m u ρ k r.scan ^ (2⁻¹ : ℝ) ≤
        (account p P w H).bound (j.push r) q s (Trial.scanned p P w m u ρ r.scan)) :
    letI := p.params
    (∑' a, k a ((Cut.request Trial.Rt w (issue p P w) m E e u).post ρ a)) ^ (2⁻¹ : ℝ) ≤
      (account p P w H).bound j q (s+1) ρ := by
  let _ := p.params
  rw [residual_sum _ _ _ _ _ _ _ _ hk]
  have hn := List.Nodup.of_map _ (Trial.cells_nodup p P w m u)
  refine Cut.reserve_trajectory (hit := digestLands) (view := outputKept) fibers_landedHit hn
    (monotone_bank p P w H ρ j) monotone_rate (d := j.seen) (n := s) ?_
  intro tr
  by_cases ht : Trial.prob p u tr = 0
  · have hz := residual_le p P w e m u ρ k hk tr
    rw [Trial.scan_weight _ _ _ _ _ _ hf, ht, zero_mul] at hz
    rw [nonpos_iff_eq_zero.mp hz, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  obtain ⟨b,hb⟩ := make_page p P w H hc m u tr (prob_support p u tr ht)
  let r : Page := ⟨m,u,tr,b⟩
  refine (h r rfl rfl hb).trans ?_
  change Cut.reserve (Cut.predicted (event p P w H (j.push r)) (j.push r).seen s _)
    (Cut.forecast (fun d ↦ 6 * rateH d) (j.push r).seen s * _) _ _ _ ≤ _
  rw [Journal.seen_push]
  have hw := Trial.scan_weight p P w m u ρ hf tr
  refine Cut.reserve_mono (scanned_fresh p P w H j r ρ _ _ hf) ?_ hw.le le_rfl ?_
  · rw [hw, mul_left_comm]
    exact le_rfl
  · exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.mpr (Nat.le_succ s)) _)

include hk in
theorem repeat_reserve (r : @Page p.params) (hr : letI := p.params; r ∈ j.pages)
    (hs : letI := p.params; r.Sound (limit p)) (hi : Stable p P w H j ρ)
    (h : letI := p.params; residual p P w e r.msg r.word ρ k r.scan ^ (2⁻¹ : ℝ) ≤
      (account p P w H).bound j q s (Trial.scanned p P w r.msg r.word ρ r.scan)) :
    letI := p.params
    (∑' a, k a ((Cut.request Trial.Rt w (issue p P w) r.msg E e r.word).post ρ a)) ^ (2⁻¹ : ℝ) ≤
      (account p P w H).bound j q (s+1) ρ := by
  let _ := p.params
  obtain ⟨g,hg⟩ := hs.1
  have hrep := hi.reads r hr
  rw [hg] at hrep
  have ho (tr) (ht : tr ≠ r.scan) : residual p P w e r.msg r.word ρ k tr = 0 := by
    rw [hg] at ht
    have he := Trial.scanned_fixed p P w r.msg r.word ρ g hrep tr ht
    refine nonpos_iff_eq_zero.mp ((residual_le p P w e r.msg r.word ρ k hk tr).trans ?_)
    simp only [Cut.wt, he, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero, le_refl]
  rw [residual_sum _ _ _ _ _ _ _ _ hk, tsum_eq_single r.scan ho]
  have hw := Trial.wt_scanned_fixed p P w r.msg r.word ρ g hrep
  rw [← hg] at hw
  refine h.trans (Cut.reserve_mono ?_ ?_ hw.le le_rfl ?_)
  · exact (scanned_repeat p P w H j r ρ j.seen s hr).trans
      (Cut.forecast_weaken (monotone_bank p P w H ρ j))
  · exact mul_le_mul' (Cut.forecast_weaken monotone_rate) hw.le
  · exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.mpr (Nat.le_succ s)) _)

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
