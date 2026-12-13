module

public import Proof.Qrom.Assembly.RequestReserve
public import Proof.Qrom.Assembly.EntryReserve

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Graph TargetAssignment _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid leanSphincs.Quantum.Fibers
open leanSphincs.Quantum.Selection (xorTable)
open scoped ENNReal

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests) {A E : QReg}
  (e : A ≃ U × E) (ρ : SubState (A × (@Trial.Rt p.params).D))
  (j j' : @Journal p.params) (r : @Page p.params)

noncomputable def scannedPage := letI := p.params; Trial.scanned p P w r.msg r.word ρ r.scan

noncomputable def lastState (a : Resp) := letI := p.params
  (Trial.tailRun p P w e r.scan).post (scannedPage p P w ρ r) a

def Extension := letI := p.params; ∀ x, x ∈ j'.pages ↔ x = r ∨ x ∈ j.pages

/-- Only the physical post-state of the actual response matters, including `none`.
The potential comparison holds with *every* final disclosure multiset. -/
structure FinalState : Prop where
  unique : ∀ a, a ≠ pageReply p P w r → (lastState p P w e ρ r a).matrix = 0
  holds : Stable (A := QReg.of (U × E)) p P w H j' (lastState p P w e ρ r (pageReply p P w r))
  move : letI := p.params; ∀ d, Cut.mass (event p P w H j' d)
    (lastState p P w e ρ r (pageReply p P w r)) ≤ Cut.mass (event p P w H j' d) (scannedPage p P w ρ r)

theorem final_reserve (hf : FinalState p P w H e ρ j' r) (q s : ℕ)
    (k : Resp → SubState ((U × E) × (@Trial.Rt p.params).D) → ℝ≥0∞) (hk : ∀ a, Cut.Payoff (k a))
    (hh : ∀ σ, Stable (A := QReg.of (U × E)) p P w H j' σ →
      k (pageReply p P w r) σ ^ (2⁻¹ : ℝ) ≤ (account p P w H).bound (A := QReg.of (U × E)) j' q s σ) :
    letI := p.params
    residual p P w e r.msg r.word ρ k r.scan ^ (2⁻¹ : ℝ) ≤
      (account p P w H).bound j' q s (scannedPage p P w ρ r) := by
  let _ := p.params
  let a := pageReply p P w r
  have ho (b) (hb : b ≠ a) : k b (lastState p P w e ρ r b) = 0 := by
    refine nonpos_iff_eq_zero.mp (((hk b).le _).trans ?_)
    simp only [Cut.wt, hf.unique b hb, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero, le_refl]
  have hw : Cut.wt (lastState p P w e ρ r a) ≤ Cut.wt (scannedPage p P w ρ r) :=
    le_trans (le_tsum (f := fun b ↦ Cut.wt ((Trial.tailRun p P w e r.scan).post
      (scannedPage p P w ρ r) b)) a) (Cut.sumPost _ _)
  change (∑' b, k b (lastState p P w e ρ r b)) ^ (2⁻¹ : ℝ) ≤ _
  rw [tsum_eq_single a ho]
  exact (hh _ hf.holds).trans (Cut.reserve_mono (avg_mono fun _ ↦ hf.move _)
    (mul_le_mul_right hw _) hw le_rfl le_rfl)

theorem bound_retain (q s : ℕ) (G : Set (A × (@Trial.Rt p.params).D)) :
    (account p P w H).bound j q s (Cut.retain G ρ) ≤ (account p P w H).bound j q s ρ := by
  let _ := p.params
  exact Cut.reserve_mono (Cut.predicted_drop ρ _ _ _ G)
    (mul_le_mul_right (Cut.retain_le G ρ) _) (Cut.retain_le G ρ) le_rfl le_rfl

theorem request_rule (hc : letI := p.params; Commit.Committed (parameter p P w)
      (trialData p P w) (xorTable H))
    (hclear : letI := p.params; ∀ {A : QReg} (j : Journal) m u (ρ : SubState (A × Trial.Rt.D)),
      Stable p P w H j ρ → (∀ r ∈ j.pages, r.msg ≠ m) →
      Stable p P w H j (@Cut.retain (A × Trial.Rt.D) _ _ (openings p P w A m u) ρ))
    (hfinal : letI := p.params; ∀ {A E : QReg} (e : A ≃ U × E) (ρ : SubState (A × Trial.Rt.D)) j j' r,
      Stable p P w H j ρ → Extension p j j' r → pageValid p P w H r → FinalState p P w H e ρ j' r) :
    letI := p.params
    Cut.IssueRule oracle w (issue p P w) (openings p P w) (account p P w H) := by
  let _ := p.params
  intro A m E e j l t q n ρ hn hi k hk hh
  obtain ⟨hl,hs⟩ := hi
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ s =>
    change Journal.Fits (pageValid p P w H) (pageReply p P w) j l t at hl
    unfold Cut.issue
    cases hm : t m with
    | none =>
      refine le_trans (Compare.root_mono (avg_le (c := ((account p P w H).bound j q (s+1) ρ)^2) ?_))
        (Stopped.Grades.rpow_inv_two_sq _).le
      intro u
      let σ := @Cut.retain (A × Trial.Rt.D) _ _ (openings p P w A m u) ρ
      have hf : Trial.readyScan p P w m u σ := fun b hb ↦ Trial.fresh_clear p P w m u ρ b hb
      have hi' := hclear j m u ρ hs fun x hx he ↦ by
        have hx' := hl.word x hx
        rw [he, hm] at hx'
        cases hx'
      have hstep := fresh_reserve p P w H e m u σ (k (Function.update t m (some u)))
        (hk _) j q s hc hf
      have hbound : (account p P w H).bound j q (s+1) σ ≤
          (account p P w H).bound j q (s+1) ρ :=
        bound_retain p P w H ρ j q (s+1) (openings p P w A m u)
      refine (Stopped.Grades.sq_rpow_inv_two _).symm.le.trans
        (pow_le_pow_left' ((hstep ?_).trans hbound) 2)
      intro r he hw hv
      subst m u
      have hf' := hfinal e σ j (j.push r) r hi' (fun _ ↦ List.mem_cons) hv
      refine final_reserve p P w H e σ (j.push r) r hf' q s _ (hk _) ?_
      exact fun τ ht ↦ hh _ _ (j.push r) τ ⟨hl.push r hv hm,ht⟩
    | some u =>
      obtain ⟨r,hr,he,hw⟩ := hl.used m u hm
      subst m u
      have hrep : Extension p j j r := fun x ↦ ⟨Or.inr, fun h ↦ h.elim (fun he ↦ he.symm ▸ hr) id⟩
      have hfin := hfinal e ρ j j r hs hrep (hl.pages r hr)
      refine repeat_reserve p P w H e ρ (k t) (hk _) j q s r hr (hl.pages r hr).1 hs ?_
      exact final_reserve p P w H e ρ j r hfin q s (k t) (hk _) fun τ ht ↦
        hh t _ j τ ⟨hl.reuse hr,ht⟩

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
