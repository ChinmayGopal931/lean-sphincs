module

public import Proof.Qrom.NoDirect.Tree
public import Proof.Quantum.Reverse.Derandom

@[expose] public section

/-!
# Derandomizing a signing-only quantum adversary

An adversary with a zero direct-call budget never touches the direct ports, so at every world
its winning mass depends only on the honest signer and verifier. At a fixed public key it is
dominated by one deterministic signing-only strategy (`Reverse.Tree` with `Fits 0`), uniformly
over the worlds with that key (`derandomize_unitary`); for the QROM game this is `derandomize`.

The induction (`core`) follows `Reverse.core`: a local operation splits the common substate into
outcome branches and the tree follows the best branch; a signing call leaves one substate and the
tree continues on each reply with the tree built for the worlds giving that reply. The direct
case is ruled out by the zero budget.
-/

namespace leanSphincs.QuantumGame.Qrom.NoDirect

open QuantumBridge _root_.Quantum Spec IPFunctor MeasureTheory
open scoped ENNReal

variable {Ω I : Type} {R : I → QReg}

/-- Programs of an adversary on the direct registers `R`, from any register. -/
abbrev Prog (R : I → QReg) := IFreeM (SignTree (spec R)) (QuantumComp₂.Leaf U F)

/-- The adversary's program, as a program tree. -/
def prog (x : QComp (spec R) U U F) : Prog R U := x

variable (act : Ω → Action R) (hh : Ω → Honest)

/-- The game runtime at the world `w`. -/
noncomputable abbrev rt (w : Ω) : QuantumRuntime (spec R) :=
  runtimeOf (unitaryOracle (act w)) (hh w).sign

/-- The winning mass of `x` run from `ρ` at the world `w` after the log `log`. -/
noncomputable def value (w : Ω) {A : QReg} (x : Prog R A) (log : Log)
    (ρ : SubState (A × U)) : ℝ≥0∞ :=
  letI : MeasurableSpace Reverse.Out := ⊤
  ((rt act hh w).run .instruments (logSigns Reverse.tag x log)).outcomeMeasure ρ
    {o | wins (hh w) o.2.2}

theorem value_eq_tsum (w : Ω) {A : QReg} (x : Prog R A) (log : Log) (ρ : SubState (A × U)) :
    value act hh w x log ρ = ∑' o : Reverse.Out, ENNReal.ofReal
      (((rt act hh w).run .instruments (logSigns Reverse.tag x log)).branch o ρ.matrix).trace.re *
        {o : Reverse.Out | wins (hh w) o.2.2}.indicator 1 o := by
  let : MeasurableSpace Reverse.Out := ⊤
  exact DSubInstrument.outcomeMeasure_apply _ _ (MeasurableSpace.measurableSet_top)

theorem winOf_eq_value (w : Ω) (a : Adversary R) :
    winOf (unitaryOracle (act w)) (hh w) a =
      value act hh w (prog (a (hh w).pk)) [] ((SubState.basis ()).prod (SubState.basis ())) := by
  let : MeasurableSpace Output := ⊤
  unfold winOf lawOf QuantumRuntime.evalDist₂
  rw [DSubInstrument.outcomeMeasure_apply _ _ (MeasurableSpace.measurableSet_top), value_eq_tsum,
    ← (QuantumComp₂.leafEquiv U Output).tsum_eq]
  rfl

theorem value_pure (w : Ω) {A : QReg} (l : QuantumComp₂.Leaf U F A) (log : Log)
    (ρ : SubState (A × U)) :
    value act hh w (IFreeM.pure l) log ρ =
      ENNReal.ofReal ρ.matrix.trace.re * flag (wins (hh w) (l.2, log)) := by
  let : MeasurableSpace Reverse.Out := ⊤
  unfold value
  change (DSubInstrument.ret (fun o : Reverse.Out ↦ o.1 × U)
    ⟨A, Reverse.tag A l log⟩).outcomeMeasure ρ _ = _
  rw [DSubInstrument.outcomeMeasure_ret, smul_apply,
    Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top), smul_eq_mul]
  by_cases hw : wins (hh w) (l.2, log)
  · rw [flag_true hw,
      Set.indicator_of_mem (show _ ∈ {o : Reverse.Out | wins (hh w) o.2.2} from hw)]
    rfl
  · rw [flag_false hw, Set.indicator_of_notMem
      (show _ ∉ {o : Reverse.Out | wins (hh w) o.2.2} from hw)]

theorem value_prim (w : Ω) {A : QReg} (o : LocalSig.instruments.Op A)
    (k : (b : (QuantumComp.Cmd.prim (spec := spec R) o).Resp) →
      Prog R ((QuantumComp.Cmd.prim (spec := spec R) o).next b))
    (log : Log) (ρ : SubState (A × U)) :
    value act hh w (IFreeM.liftBind (QuantumComp.Cmd.prim o) k) log ρ =
      ∑' b, value act hh w (k (ULift.up b)) log (Reverse.primPost o ρ b) := by
  let : MeasurableSpace Reverse.Out := ⊤
  unfold value
  change (((LocalSig.Interp.instruments o).frame U).bind fun b ↦
    (rt act hh w).run .instruments (logSigns Reverse.tag (k (ULift.up b)) log)).outcomeMeasure
      ρ _ = _
  refine (congrArg (fun μ : Measure Reverse.Out ↦ μ {o | wins (hh w) o.2.2})
    (DSubInstrument.outcomeMeasure_bind _ _ ρ)).trans ?_
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top)]
  rfl

theorem value_sign (w : Ω) {A : QReg} (m : Req) (E : QReg)
    (ℓ : A ≃ U × E) (k : ULift.{0} Resp → Prog R (QReg.of (U × E)))
    (log : Log) (ρ : SubState (A × U)) :
    value act hh w (IFreeM.liftBind (QuantumComp.Cmd.query (Port.sign m) E ℓ) k) log ρ =
      value act hh w (k (ULift.up ((hh w).sign m)))
        (log ++ [(m, (hh w).sign m)]) (Reverse.signPost ℓ ρ) := by
  let : MeasurableSpace Reverse.Out := ⊤
  unfold value
  change (DSubInstrument.bind ((rt act hh w).queryStep (Port.sign m) E ℓ) fun r ↦
    (rt act hh w).run .instruments
      (logSigns Reverse.tag (k (ULift.up r)) (log ++ [(m, r)]))).outcomeMeasure ρ _ = _
  refine (congrArg (fun μ : Measure Reverse.Out ↦ μ {o | wins (hh w) o.2.2})
    (DSubInstrument.outcomeMeasure_bind _ _ ρ)).trans ?_
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top), QuantumGame.sign_step]
  rw [tsum_eq_single ((hh w).sign m) fun r hr ↦ by
    rw [Reverse.outcomeMeasure_eq_zero]
    · rfl
    · show ((reply ℓ ((hh w).sign m)).frame U).branch r ρ.matrix = 0
      rw [Reverse.branch_reply_frame]
      simp only [hr, ↓reduceIte]
      rfl]
  congr 2
  apply SubState.ext
  show ((reply ℓ ((hh w).sign m)).frame U).branch ((hh w).sign m) ρ.matrix =
    ((SubInstrument.relabel ℓ).frame U).branch () ρ.matrix
  rw [Reverse.branch_reply_frame]
  simp

variable [Fintype Ω]

/-- The weighted wins of a signing-only tree. -/
noncomputable abbrev score (c : Ω → ℝ≥0∞) (log : Log) (t : Reverse.Tree) : ℝ≥0∞ :=
  ∑ w, c w * flag (wins (hh w) (run t (hh w) log))

/-- The induction hypothesis at a program, a log, a substate and a signing budget. -/
def Dominated {A : QReg} (x : Prog R A) (log : Log) (ρ : SubState (A × U)) (s : ℕ) : Prop :=
  ∀ c : Ω → ℝ≥0∞, ∃ t : Reverse.Tree, t.Fits 0 s ∧
    ∑ w, c w * value act hh w x log ρ ≤ ENNReal.ofReal ρ.matrix.trace.re * score hh c log t

theorem prim_step {A : QReg} {β : Type} (x : Prog R A) (K : β → QReg) (k : ∀ b, Prog R (K b))
    (log : Log) (ρ : SubState (A × U)) (post : ∀ b, SubState (K b × U))
    (hsum : ∑' b, ENNReal.ofReal (post b).matrix.trace.re ≤ ENNReal.ofReal ρ.matrix.trace.re)
    (hx : ∀ w, value act hh w x log ρ = ∑' b, value act hh w (k b) log (post b)) {s : ℕ}
    (ih : ∀ b, Dominated act hh (k b) log (post b) s) : Dominated act hh x log ρ s := by
  intro c
  rcases isEmpty_or_nonempty β with hβ | hβ
  · refine ⟨.done default, trivial, ?_⟩
    simp_rw [hx, tsum_empty, mul_zero, Finset.sum_const_zero]
    exact bot_le
  · choose T hT hV using fun b ↦ ih b c
    obtain ⟨b, hb⟩ := Reverse.exists_best (fun b ↦ ENNReal.ofReal (post b).matrix.trace.re)
      (fun b ↦ score hh c log (T b)) hsum
      ((Reverse.finite_range_weighted c fun t w ↦ wins (hh w) (run t (hh w) log)).subset
        (by rintro _ ⟨b, rfl⟩; exact ⟨T b, rfl⟩))
    refine ⟨T b, hT b, ?_⟩
    calc ∑ w, c w * value act hh w x log ρ
        = ∑' b, ∑ w, c w * value act hh w (k b) log (post b) := by
          simp_rw [hx, ← ENNReal.tsum_mul_left]
          exact (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
      _ ≤ ∑' b, ENNReal.ofReal (post b).matrix.trace.re * score hh c log (T b) :=
          tsum_le_tsum hV
      _ ≤ _ := hb

theorem sign_step' {A K : QReg} (x : Prog R A) (m : Req) (k : Resp → Prog R K) (log : Log)
    (ρ : SubState (A × U)) (σ : SubState (K × U))
    (hσ : ENNReal.ofReal σ.matrix.trace.re ≤ ENNReal.ofReal ρ.matrix.trace.re)
    (hx : ∀ w, value act hh w x log ρ =
      value act hh w (k ((hh w).sign m)) (log ++ [(m, (hh w).sign m)]) σ) {s : ℕ} (hs : 1 ≤ s)
    (ih : ∀ r, Dominated act hh (k r) (log ++ [(m, r)]) σ (s - 1)) :
    Dominated act hh x log ρ s := by
  classical
  intro c
  choose T hT hV using fun r ↦ ih r fun w ↦ if (hh w).sign m = r then c w else 0
  refine ⟨.sign m T, ⟨hs, hT⟩, ?_⟩
  calc ∑ w, c w * value act hh w x log ρ
      = ∑ r ∈ Finset.univ.image fun w ↦ (hh w).sign m,
          ∑ w, (if (hh w).sign m = r then c w else 0) *
            value act hh w (k r) (log ++ [(m, r)]) σ := by
        simp_rw [hx]
        exact Reverse.sum_fiber_image (fun w ↦ (hh w).sign m) c
          fun w r ↦ value act hh w (k r) (log ++ [(m, r)]) σ
    _ ≤ ∑ r ∈ Finset.univ.image fun w ↦ (hh w).sign m, ENNReal.ofReal σ.matrix.trace.re *
          score hh (fun w ↦ if (hh w).sign m = r then c w else 0) (log ++ [(m, r)]) (T r) :=
        Finset.sum_le_sum fun r _ ↦ hV r
    _ ≤ ∑ r ∈ Finset.univ.image fun w ↦ (hh w).sign m, ENNReal.ofReal ρ.matrix.trace.re *
          score hh (fun w ↦ if (hh w).sign m = r then c w else 0) (log ++ [(m, r)]) (T r) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_left hσ _
    _ = _ := by
        rw [← Finset.mul_sum]
        exact congrArg (ENNReal.ofReal ρ.matrix.trace.re * ·)
          (Reverse.sum_fiber_image (fun w ↦ (hh w).sign m) c fun w r ↦
            flag (wins (hh w) (run (T r) (hh w) (log ++ [(m, r)])))).symm

/-- **The induction.** A program without direct calls and within the signing budget, run from a
substate shared by weighted worlds, is dominated by one signing-only tree within that budget. -/
theorem core {A : QReg} (x : Prog R A) : ∀ s : ℕ,
    IFreeM.IsChargeBound x (charge direct) 0 → IFreeM.IsChargeBound x (charge signing) s →
    ∀ (log : Log) (ρ : SubState (A × U)), Dominated act hh x log ρ s := by
  induction x using IFreeM.inductionOn with
  | pure A l =>
    intro s _ _ log ρ c
    refine ⟨.done l.2, trivial, le_of_eq ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [value_pure, mul_left_comm]
    rfl
  | liftBind A cmd k ih =>
    intro s hq hs log ρ
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    cases cmd with
    | prim o =>
      exact prim_step act hh _ (fun b ↦ LocalSig.instruments.next o b) (fun b ↦ k (ULift.up b))
        log ρ (Reverse.primPost o ρ) (Reverse.tsum_trace_post_le _ ρ)
        (fun w ↦ value_prim act hh w o k log ρ)
        fun b ↦ ih (ULift.up b) s (hq.2 _) (hs.2 _) log _
    | query i E ℓ =>
      cases i with
      | direct b => exact (Nat.not_succ_le_zero 0 hq.1).elim
      | sign m =>
        exact sign_step' act hh _ m (fun r ↦ k (ULift.up r)) log ρ (Reverse.signPost ℓ ρ)
          (Reverse.trace_signPost_le ℓ ρ) (fun w ↦ value_sign act hh w m E ℓ k log ρ) hs.1
          fun r ↦ ih (ULift.up r) (s - 1) (hq.2 _) (hs.2 _) _ _

/-- **Derandomization without direct calls.** Against any unitary oracle family, a quantum
adversary with no direct calls wins no more often than a deterministic signing-only strategy per
public key within the same signing budget. -/
theorem derandomize_unitary [Nonempty Ω] {s : ℕ} {a : Adversary R} (ha : Bounded a 0 s) :
    ∃ t : PK → Reverse.Tree, (∀ pk, (t pk).Fits 0 s) ∧
      sampledWin (uniform Ω) (fun w ↦ unitaryOracle (act w)) hh a ≤
        avg fun w ↦ flag (wins (hh w) (run (t (hh w).pk) (hh w) [])) := by
  classical
  let ρ₀ : SubState (U × U) := (SubState.basis ()).prod (SubState.basis ())
  choose t ht hv using fun pk ↦ core act hh (prog (a pk)) s (ha pk).1 (ha pk).2 [] ρ₀
    fun w ↦ if (hh w).pk = pk then 1 else 0
  refine ⟨t, ht, ?_⟩
  have h₁ : ENNReal.ofReal ρ₀.matrix.trace.re ≤ 1 := ENNReal.ofReal_le_one.mpr ρ₀.trace_re_le_one
  rw [sampledWin_uniform, avg, avg]
  refine mul_le_mul_right ?_ _
  calc ∑ w, winOf (unitaryOracle (act w)) (hh w) a
      = ∑ w, (fun _ ↦ (1 : ℝ≥0∞)) w * value act hh w (prog (a (hh w).pk)) [] ρ₀ := by
        simp_rw [winOf_eq_value, one_mul]
        rfl
    _ = ∑ pk ∈ Finset.univ.image fun w ↦ (hh w).pk,
          ∑ w, (if (hh w).pk = pk then 1 else 0) * value act hh w (prog (a pk)) [] ρ₀ :=
        Reverse.sum_fiber_image (fun w ↦ (hh w).pk) _ fun w pk ↦
          value act hh w (prog (a pk)) [] ρ₀
    _ ≤ ∑ pk ∈ Finset.univ.image fun w ↦ (hh w).pk,
          ∑ w, (if (hh w).pk = pk then 1 else 0) * flag (wins (hh w) (run (t pk) (hh w) [])) :=
        Finset.sum_le_sum fun pk _ ↦ (hv pk).trans ((mul_le_mul_left h₁ _).trans_eq (one_mul _))
    _ = ∑ w, (fun _ ↦ (1 : ℝ≥0∞)) w * flag (wins (hh w) (run (t (hh w).pk) (hh w) [])) :=
        (Reverse.sum_fiber_image (fun w ↦ (hh w).pk) _ fun w pk ↦
          flag (wins (hh w) (run (t pk) (hh w) []))).symm
    _ = _ := by simp_rw [one_mul]

/-- **Derandomization in the QROM without direct calls.** A quantum adversary against the QROM
game with no hash queries and at most `p.limit` signing requests wins no more often than a
signing-only strategy per public key within the same signing budget. -/
theorem derandomize (p : Spec.Profile) {a : Adversary (romReg Address)}
    (ha : Bounded a 0 p.limit) :
    ∃ t : PK → Reverse.Tree, (∀ pk, (t pk).Fits 0 p.limit) ∧
      sampledWin (uniform (HashWorld Address)) quantumHashes (hashHonest address p) a ≤
        avg fun w : HashWorld Address ↦
          let h := hashHonest address p w
          flag (wins h (run (t h.pk) h [])) :=
  derandomize_unitary (fun w : HashWorld Address ↦ romAct w.1 w.2.1) (hashHonest address p) ha

end leanSphincs.QuantumGame.Qrom.NoDirect
