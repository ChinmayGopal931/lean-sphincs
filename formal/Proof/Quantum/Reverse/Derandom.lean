module

public import Proof.Quantum.Reverse.DerandomStep
public import Proof.Quantum.Reverse.Split
public import Proof.Quantum.Reverse.Strategy

@[expose] public section

/-!
# Derandomizing a quantum adversary against the measured permutation oracle

Against `classicalPermutation`, every direct call measures its input. At a fixed public key, a
quantum adversary is therefore dominated by one deterministic classical strategy (`Tree`) with the
same budgets, uniformly over the worlds with that key (`derandomize`).

The induction (`core`) runs the program from a substate `ρ` that is common to a weighted set of
worlds `c`: the worlds agreeing with the answers seen so far share the same post-measurement state.
It finds a tree whose weighted wins, scaled by the trace of `ρ`, dominate the weighted winning mass.
A local operation keeps the worlds and splits `ρ` into outcome branches; the tree follows the best
branch, since the weighted win counts take finitely many values. A direct call splits `ρ` into the
measured inputs `x` (`Split`), whose masses do not depend on the oracle; the tree asks the best
input and, on each answer `y`, continues with the tree built for the worlds answering `y`. A
signing call leaves one substate; the tree continues on each reply with the tree built for the
worlds giving that reply.
-/

namespace leanSphincs.QuantumGame.Reverse

open QuantumBridge _root_.Quantum Spec IPFunctor MeasureTheory
open scoped ENNReal

/-- Regroup a sum over worlds by the value of `g`. -/
theorem sum_fiber {Ω β : Type*} [Fintype Ω] [DecidableEq β] (s : Finset β) (g : Ω → β)
    (hg : ∀ w, g w ∈ s) (c : Ω → ℝ≥0∞) (F : Ω → β → ℝ≥0∞) :
    ∑ w, c w * F w (g w) = ∑ y ∈ s, ∑ w, (if g w = y then c w else 0) * F w y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [ite_mul, Finset.sum_ite_eq, hg w]

/-- `sum_fiber` over the image of `g`. -/
theorem sum_fiber_image {Ω β : Type*} [Fintype Ω] [DecidableEq β] (g : Ω → β) (c : Ω → ℝ≥0∞)
    (F : Ω → β → ℝ≥0∞) :
    ∑ w, c w * F w (g w) =
      ∑ y ∈ Finset.univ.image g, ∑ w, (if g w = y then c w else 0) * F w y :=
  sum_fiber _ g (fun w ↦ Finset.mem_image_of_mem g (Finset.mem_univ w)) c F

theorem tsum_trace_post_le {A ι : Type*} [Fintype A] {B : ι → Type*} [∀ i, Fintype (B i)]
    (q : DSubInstrument A ι B) (ρ : SubState A) :
    ∑' i, ENNReal.ofReal (q.post ρ i).matrix.trace.re ≤ ENNReal.ofReal ρ.matrix.trace.re := by
  show ∑' i, ENNReal.ofReal (q.branch i ρ.matrix).trace.re ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ q.trace_re_branch_apply_nonneg i ρ.posSemidef)
    (q.isCPTNIFamily.summable_trace_re_apply ρ.posSemidef)]
  exact ENNReal.ofReal_le_ofReal (q.tsum_trace_re_le ρ.posSemidef)

variable (p : Profile)

/-- The weighted wins of a tree. -/
noncomputable abbrev score (c : PermWorld → ℝ≥0∞) (log : Log) (t : Tree) : ℝ≥0∞ :=
  ∑ w, c w * flag (wins (permHonest p w) (t.run p w log))

/-- The induction hypothesis at a program, a log, a substate and a budget. -/
def Dominated {A : QReg} (x : Prog A) (log : Log) (ρ : SubState (A × U)) (q s : ℕ) : Prop :=
  ∀ c : PermWorld → ℝ≥0∞, ∃ t : Tree, t.Fits q s ∧
    ∑ w, c w * value p w x log ρ ≤ ENNReal.ofReal ρ.matrix.trace.re * score p c log t

theorem prim_step {A : QReg} {β : Type} (x : Prog A) (K : β → QReg) (k : ∀ b, Prog (K b))
    (log : Log) (ρ : SubState (A × U)) (post : ∀ b, SubState (K b × U))
    (hsum : ∑' b, ENNReal.ofReal (post b).matrix.trace.re ≤ ENNReal.ofReal ρ.matrix.trace.re)
    (hx : ∀ w, value p w x log ρ = ∑' b, value p w (k b) log (post b)) {q s : ℕ}
    (ih : ∀ b, Dominated p (k b) log (post b) q s) : Dominated p x log ρ q s := by
  intro c
  rcases isEmpty_or_nonempty β with hβ | hβ
  · refine ⟨.done default, trivial, ?_⟩
    simp_rw [hx, tsum_empty, mul_zero, Finset.sum_const_zero]
    exact bot_le
  · choose T hT hV using fun b ↦ ih b c
    obtain ⟨b, hb⟩ := exists_best (fun b ↦ ENNReal.ofReal (post b).matrix.trace.re)
      (fun b ↦ score p c log (T b)) hsum
      ((finite_range_weighted c fun t w ↦ wins (permHonest p w) (Tree.run t p w log)).subset
        (by rintro _ ⟨b, rfl⟩; exact ⟨T b, rfl⟩))
    refine ⟨T b, hT b, ?_⟩
    calc ∑ w, c w * value p w x log ρ
        = ∑' b, ∑ w, c w * value p w (k b) log (post b) := by
          simp_rw [hx, ← ENNReal.tsum_mul_left]
          exact (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
      _ ≤ ∑' b, ENNReal.ofReal (post b).matrix.trace.re * score p c log (T b) :=
          tsum_le_tsum hV
      _ ≤ _ := hb

theorem direct_step {A K : QReg} (x : Prog A) (k : Prog K) (b : Bool) (log : Log)
    (ρ : SubState (A × U)) (post : X × Z → X × Z → SubState (K × U)) (mass : X × Z → ℝ≥0∞)
    (hmass : ∀ x₀ y, ENNReal.ofReal (post x₀ y).matrix.trace.re = mass x₀)
    (hsum : ∑ x₀, mass x₀ ≤ ENNReal.ofReal ρ.matrix.trace.re)
    (hx : ∀ w, value p w x log ρ = ∑ x₀, value p w k log (post x₀ (ans w b x₀))) {q s : ℕ}
    (hq : 1 ≤ q) (ih : ∀ x₀ y, Dominated p k log (post x₀ y) (q - 1) s) :
    Dominated p x log ρ q s := by
  classical
  intro c
  choose T hT hV using fun x₀ y ↦ ih x₀ y fun w ↦ if ans w b x₀ = y then c w else 0
  let H : X × Z → ℝ≥0∞ := fun x₀ ↦ score p c log (.direct b x₀ (T x₀))
  have hH : ∀ x₀, H x₀ = ∑ y, score p (fun w ↦ if ans w b x₀ = y then c w else 0) log (T x₀ y) :=
    fun x₀ ↦ sum_fiber Finset.univ (fun w ↦ ans w b x₀) (fun _ ↦ Finset.mem_univ _) c
      fun w y ↦ flag (wins (permHonest p w) ((T x₀ y).run p w log))
  obtain ⟨x₀, hx₀⟩ := exists_best mass H (M := ENNReal.ofReal ρ.matrix.trace.re)
    (by rwa [tsum_fintype]) (Set.finite_range H)
  refine ⟨.direct b x₀ (T x₀), ⟨hq, fun y ↦ hT x₀ y⟩, ?_⟩
  calc ∑ w, c w * value p w x log ρ
      = ∑ x₀, ∑ y, ∑ w, (if ans w b x₀ = y then c w else 0) * value p w k log (post x₀ y) := by
        simp_rw [hx, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x₀ _ ↦ sum_fiber Finset.univ (fun w ↦ ans w b x₀)
          (fun _ ↦ Finset.mem_univ _) c fun w y ↦ value p w k log (post x₀ y)
    _ ≤ ∑ x₀, ∑ y, mass x₀ *
          score p (fun w ↦ if ans w b x₀ = y then c w else 0) log (T x₀ y) :=
        Finset.sum_le_sum fun x₀ _ ↦ Finset.sum_le_sum fun y _ ↦
          (hV x₀ y).trans_eq (by rw [hmass])
    _ = ∑' x₀, mass x₀ * H x₀ := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun x₀ _ ↦ by rw [← Finset.mul_sum, hH]
    _ ≤ _ := hx₀

theorem sign_step' {A K : QReg} (x : Prog A) (m : Req) (k : Resp → Prog K) (log : Log)
    (ρ : SubState (A × U)) (σ : SubState (K × U))
    (hσ : ENNReal.ofReal σ.matrix.trace.re ≤ ENNReal.ofReal ρ.matrix.trace.re)
    (hx : ∀ w, value p w x log ρ = value p w (k ((permHonest p w).sign m))
      (log ++ [(m, (permHonest p w).sign m)]) σ) {q s : ℕ} (hs : 1 ≤ s)
    (ih : ∀ r, Dominated p (k r) (log ++ [(m, r)]) σ q (s - 1)) :
    Dominated p x log ρ q s := by
  classical
  intro c
  choose T hT hV using fun r ↦ ih r fun w ↦ if (permHonest p w).sign m = r then c w else 0
  refine ⟨.sign m T, ⟨hs, hT⟩, ?_⟩
  calc ∑ w, c w * value p w x log ρ
      = ∑ r ∈ Finset.univ.image fun w : PermWorld ↦ (permHonest p w).sign m, ∑ w, (if (permHonest p w).sign m = r then c w else 0) *
          value p w (k r) (log ++ [(m, r)]) σ := by
        simp_rw [hx]
        exact sum_fiber_image (fun w ↦ (permHonest p w).sign m) c
          fun w r ↦ value p w (k r) (log ++ [(m, r)]) σ
    _ ≤ ∑ r ∈ Finset.univ.image fun w : PermWorld ↦ (permHonest p w).sign m, ENNReal.ofReal σ.matrix.trace.re *
          score p (fun w ↦ if (permHonest p w).sign m = r then c w else 0)
            (log ++ [(m, r)]) (T r) :=
        Finset.sum_le_sum fun r _ ↦ hV r
    _ ≤ ∑ r ∈ Finset.univ.image fun w : PermWorld ↦ (permHonest p w).sign m, ENNReal.ofReal ρ.matrix.trace.re *
          score p (fun w ↦ if (permHonest p w).sign m = r then c w else 0)
            (log ++ [(m, r)]) (T r) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_left hσ _
    _ = _ := by
        rw [← Finset.mul_sum]
        exact congrArg (ENNReal.ofReal ρ.matrix.trace.re * ·)
          (sum_fiber_image (fun w ↦ (permHonest p w).sign m) c fun w r ↦
            flag (wins (permHonest p w) ((T r).run p w (log ++ [(m, r)])))).symm

theorem value_direct_false (w : PermWorld) {A : QReg} (E : QReg)
    (ℓ : A ≃ (spec (rpmReg (X × Z))).In (Port.direct false) × E)
    (k : ULift.{0} Unit → Prog (QReg.of ((spec (rpmReg (X × Z))).Out (Port.direct false) × E)))
    (log : Log) (ρ : SubState (A × U)) :
    value p w (IFreeM.liftBind (QuantumComp.Cmd.query (Port.direct false) E ℓ) k) log ρ =
      ∑ x, value p w (k (ULift.up ())) log (splitPost ℓ x (ans w false x) ρ) := by
  let : MeasurableSpace Out := ⊤
  unfold value
  change (DSubInstrument.bind ((rt p w).queryStep (Port.direct false) E ℓ) fun r ↦
    (rt p w).run .instruments (logSigns tag (k (ULift.up r)) log)).outcomeMeasure ρ _ = _
  refine (congrArg (fun μ : Measure Out ↦ μ {o | wins (permHonest p w) o.2.2})
    (outcomeMeasure_bind_queryStep_false (perm w) (permHonest p w).sign E ℓ _ ρ)).trans ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  rfl

theorem value_direct_true (w : PermWorld) {A : QReg} (E : QReg)
    (ℓ : A ≃ (spec (rpmReg (X × Z))).In (Port.direct true) × E)
    (k : ULift.{0} Unit → Prog (QReg.of ((spec (rpmReg (X × Z))).Out (Port.direct true) × E)))
    (log : Log) (ρ : SubState (A × U)) :
    value p w (IFreeM.liftBind (QuantumComp.Cmd.query (Port.direct true) E ℓ) k) log ρ =
      ∑ x, value p w (k (ULift.up ())) log (splitPost ℓ x (ans w true x) ρ) := by
  let : MeasurableSpace Out := ⊤
  unfold value
  change (DSubInstrument.bind ((rt p w).queryStep (Port.direct true) E ℓ) fun r ↦
    (rt p w).run .instruments (logSigns tag (k (ULift.up r)) log)).outcomeMeasure ρ _ = _
  refine (congrArg (fun μ : Measure Out ↦ μ {o | wins (permHonest p w) o.2.2})
    (outcomeMeasure_bind_queryStep_true (perm w) (permHonest p w).sign E ℓ _ ρ)).trans ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  rfl

/-- **The induction.** A program within the budgets, run from a substate shared by weighted
worlds, is dominated by one tree within the same budgets. -/
theorem core {A : QReg} (x : Prog A) : ∀ (q s : ℕ),
    IFreeM.IsChargeBound x (charge direct) q → IFreeM.IsChargeBound x (charge signing) s →
    ∀ (log : Log) (ρ : SubState (A × U)), Dominated p x log ρ q s := by
  induction x using IFreeM.inductionOn with
  | pure A l =>
    intro q s _ _ log ρ c
    refine ⟨.done l.2, trivial, le_of_eq ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [value_pure, mul_left_comm]
    rfl
  | liftBind A cmd k ih =>
    intro q s hq hs log ρ
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    cases cmd with
    | prim o =>
      exact prim_step p _ (fun b ↦ LocalSig.instruments.next o b) (fun b ↦ k (ULift.up b)) log ρ
        (primPost o ρ) (tsum_trace_post_le _ ρ) (fun w ↦ value_prim p w o k log ρ)
        fun b ↦ ih (ULift.up b) q s (hq.2 _) (hs.2 _) log _
    | query i E ℓ =>
      cases i with
      | direct b =>
        cases b with
        | false =>
          exact direct_step p _ (k (ULift.up ())) false log ρ (fun x₀ y ↦ splitPost ℓ x₀ y ρ)
            (fun x₀ ↦ inMass ℓ x₀ ρ) (fun x₀ y ↦ ofReal_trace_splitPost ℓ x₀ y ρ)
            (sum_inMass_le ℓ ρ) (fun w ↦ value_direct_false p w E ℓ k log ρ) hq.1
            fun _ _ ↦ ih (ULift.up ()) (q - 1) s (hq.2 _) (hs.2 _) log _
        | true =>
          exact direct_step p _ (k (ULift.up ())) true log ρ (fun x₀ y ↦ splitPost ℓ x₀ y ρ)
            (fun x₀ ↦ inMass ℓ x₀ ρ) (fun x₀ y ↦ ofReal_trace_splitPost ℓ x₀ y ρ)
            (sum_inMass_le ℓ ρ) (fun w ↦ value_direct_true p w E ℓ k log ρ) hq.1
            fun _ _ ↦ ih (ULift.up ()) (q - 1) s (hq.2 _) (hs.2 _) log _
      | sign m =>
        exact sign_step' p _ m (fun r ↦ k (ULift.up r)) log ρ (signPost ℓ ρ)
          (trace_signPost_le ℓ ρ) (fun w ↦ value_sign p w m E ℓ k log ρ) hs.1
          fun r ↦ ih (ULift.up r) q (s - 1) (hq.2 _) (hs.2 _) _ _

/-- **Derandomization.** Against the measured permutation oracle, a quantum adversary within the
budgets wins no more often than a deterministic classical strategy per public key within the same
budgets. -/
theorem derandomize {q s : ℕ} {a : Adversary (rpmReg (X × Z))} (ha : Bounded a q s) :
    ∃ t : PK → Tree, (∀ pk, (t pk).Fits q s) ∧
      sampledWin (uniform PermWorld) classicalPermutation (permHonest p) a ≤
        avg fun w : PermWorld ↦ flag (wins (permHonest p w) ((t (permHonest p w).pk).run p w [])) := by
  classical
  let ρ₀ : SubState (U × U) := (SubState.basis ()).prod (SubState.basis ())
  choose t ht hv using fun pk ↦ core p (prog (a pk)) q s (ha pk).1 (ha pk).2 [] ρ₀
    fun w ↦ if (permHonest p w).pk = pk then 1 else 0
  refine ⟨t, ht, ?_⟩
  have h₁ : ENNReal.ofReal ρ₀.matrix.trace.re ≤ 1 := ENNReal.ofReal_le_one.mpr ρ₀.trace_re_le_one
  rw [sampledWin_uniform, avg, avg]
  refine mul_le_mul_right ?_ _
  calc ∑ w, winOf (classicalPermutation w) (permHonest p w) a
      = ∑ w, (fun _ ↦ (1 : ℝ≥0∞)) w * value p w (prog (a (permHonest p w).pk)) [] ρ₀ := by
        simp_rw [winOf_eq_value, one_mul]
        rfl
    _ = ∑ pk ∈ Finset.univ.image fun w : PermWorld ↦ (permHonest p w).pk, ∑ w, (if (permHonest p w).pk = pk then 1 else 0) *
          value p w (prog (a pk)) [] ρ₀ :=
        sum_fiber_image (fun w ↦ (permHonest p w).pk) _ fun w pk ↦ value p w (prog (a pk)) [] ρ₀
    _ ≤ ∑ pk ∈ Finset.univ.image fun w : PermWorld ↦ (permHonest p w).pk, ∑ w, (if (permHonest p w).pk = pk then 1 else 0) *
          flag (wins (permHonest p w) ((t pk).run p w [])) :=
        Finset.sum_le_sum fun pk _ ↦ (hv pk).trans ((mul_le_mul_left h₁ _).trans_eq (one_mul _))
    _ = ∑ w, (fun _ ↦ (1 : ℝ≥0∞)) w *
          flag (wins (permHonest p w) ((t (permHonest p w).pk).run p w [])) :=
        (sum_fiber_image (fun w ↦ (permHonest p w).pk) _ fun w pk ↦ flag (wins (permHonest p w) ((t pk).run p w []))).symm
    _ = _ := by simp_rw [one_mul]

end leanSphincs.QuantumGame.Reverse
