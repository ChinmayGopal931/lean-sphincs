module

public import Proof.Quantum.Stopped.Instrument
public import Proof.Quantum.Stopped.Persistence
public import Proof.Quantum.Stopped.Stream
public import Proof.Quantum.Stopped.Comparison

@[expose] public section

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Stopped.Instrument

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid

variable {X Z V M E W : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]

/-- These records are read on the diagonal only. This predicate is not a measurement
of the database in the real game. -/
def records (a : Reg X Z M E) : Finset Z := Finset.univ.filter fun z ↦ ¬FreshH z a.1.2

def safe (ds : List Z) : Set (Reg X Z M E) := {a | ∀ z ∈ ds, FreshH z a.1.2}

theorem unsafe_iff (a : Reg X Z M E) (ds : List Z) :
    a ∉ safe ds ↔ ∃ z ∈ records a, z ∈ ds := by
  simp [safe, records, and_comm]

noncomputable def prune (ds : List Z) (ρ : Op X Z M E) : Op X Z M E :=
  MatrixMap.conj (setProj (safe ds)) ρ

theorem free_prune {ds : List Z} {z : Z} (hz : z ∈ ds) (ρ : Op X Z M E) :
    Free z (prune ds ρ) := by
  let U : Set (Reg X Z M E) := safe ds
  let P := ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj (X := X) (M := M) z) ⊗ₖ (1 : Matrix E E ℂ)
  have hp : P * setProj U = setProj U := by
    ext i j
    rw [setProj, mul_diagonal]
    by_cases hj : j ∈ U
    · have h := hj z hz
      by_cases he : i = j
      · subst i; simp [P, freshProj, kroneckerMap_apply, hj, h]
      · have hP : P i j = 0 := by
          simp only [P, kroneckerMap_apply, freshProj]
          by_cases h₁ : i.1.2 = j.1.2
          · have h₂ : i.2 ≠ j.2 := fun h₂ ↦ he (Prod.ext (Prod.ext (Subsingleton.elim _ _) h₁) h₂)
            simp [Matrix.one_apply_ne h₂]
          · simp [diagonal_apply_ne _ h₁]
        simp [hP, diagonal_apply_ne _ he]
    · by_cases he : i = j
      · subst i; simp [hj]
      · simp [hj, diagonal_apply_ne _ he]
  rw [Free, MatrixMap.amplify_conj, prune, ← LinearMap.comp_apply, ← MatrixMap.conj_mul, hp]

theorem weight_prune (ds : List Z) {ρ : Op X Z M E} (h : ρ.PosSemidef) :
    weight (prune ds ρ) = diagMass (safe ds) ρ := by
  rw [weight, prune, MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self,
    ofReal_trace_setProj_mul _ h]

/-- The removed mass is exactly the mass of prior records, not a union bound over
pairs of queries. The message can vary with the incoming prefix. -/
theorem weight_split (ds : List Z) {ρ : Op X Z M E} (h : ρ.PosSemidef) :
    weight (prune ds ρ) + diagMass {a | ∃ z ∈ records a, z ∈ ds} ρ = weight ρ := by
  have he : ρ.trace.re = ∑ i, (ρ i i).re := by simp only [trace, Matrix.diag, Complex.re_sum]
  rw [weight_prune ds h, weight, he, ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ (Complex.nonneg_iff.1 (h.diag_nonneg (i := i))).1), diagMass, diagMass,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ safe ds
  · simp [ha, ← unsafe_iff]
  · simp [ha, ← unsafe_iff]

variable [Nonempty X] (e : Engine Z X V)

/-- Evaluate a signing cut over the real read operators after pruning. Only their
successful subdistribution is kept. Pruning is done *after* the private draw. -/
noncomputable def request (upd : Z → M → Option X → M) (ρ : Op X Z M E)
    (s : State Z X V) (m : Req) (k : State Z X V → ℝ≥0∞) : ℝ≥0∞ :=
  match s.cache m with
  | some t => k (Engine.repeatAt s m t)
  | none => avg fun b ↦ scan upd e.hit 0 (e.cells m b) (prune (e.cells m b) ρ)
      fun tr ↦ k (e.commit s m (e.ticket m b tr))

theorem request_le (hi : ∀ m, Function.Injective (e.addr m)) (upd : Z → M → Option X → M)
    {ρ : Op X Z M E} (hρ : ρ.PosSemidef) (htr : weight ρ ≤ 1)
    (s : State Z X V) (m : Req) {k g : State Z X V → ℝ≥0∞}
    (hk : ∀ b f, k (e.step s m b f) ≤ g (e.step s m b f)) :
    request e upd ρ s m k ≤ e.fresh s m (fun s' _ ↦ g s') := by
  unfold request Engine.fresh
  cases hm : s.cache m with
  | some t => simpa only [e.step_cached s m 0 s.table hm] using hk 0 s.table
  | none =>
    refine avg_mono fun b ↦ ?_
    rw [scan_eq upd e.hit 0 _ (e.cells_nodup hi m b) _ (fun _ hz ↦ free_prune hz _),
      weight_prune _ hρ]
    refine (mul_le_of_le_one_left' ((diagMass_le _ hρ).trans htr)).trans (avg_mono fun f ↦ ?_)
    simpa only [e.step_new s m b f hm, Engine.scan] using hk b f

/-- A prefix supplies its residual matrix before a base is chosen. It can depend on all
classical outcomes and on which request the adversary makes. -/
structure Cut (X Z V M E W : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E] where
  policy : Policy Z X V W
  upd : Z → M → Option X → M
  state : State Z X V → W → Req → W → Op X Z M E
  pos : ∀ s w m x, (state s w m x).PosSemidef
  mass : ∀ s w m x, weight (state s w m x) ≤ 1

noncomputable def play (a : Cut X Z V M E W) (k : State Z X V → W → ℝ≥0∞) :
    ℕ → State Z X V → W → ℝ≥0∞
  | 0, s, w => k s w
  | n+1, s, w => ∑' r, a.policy.next s w r * match r with
    | none => k s w
    | some (m,x) => request e a.upd (a.state s w m x) s m (fun s' ↦ play a k n s' x)

theorem play_le (hi : ∀ m, Function.Injective (e.addr m)) (hs : e.Separate) (a : Cut X Z V M E W)
    (k g : State Z X V → W → ℝ≥0∞) (hk : ∀ s w, e.Valid s → k s w ≤ g s w)
    (n : ℕ) (s : State Z X V) (w : W) (h : e.Valid s) :
    play e a k n s w ≤ e.run a.policy g n s w := by
  induction n generalizing s w with
  | zero => exact hk s w h
  | succ n ih =>
    rw [play, Engine.run]
    refine tsum_le_tsum fun r ↦ mul_le_mul_right ?_ _
    rcases r with _ | ⟨m,x⟩
    · exact hk _ _ h
    · exact request_le e hi a.upd (a.pos _ _ _ _) (a.mass _ _ _ _) s m fun b f ↦
        ih _ x (e.valid_step hs s h m b f)

/-- Adaptive stopped-search domination against the full stream. `k` may inspect all
logged failures, replays, rejected values and the current programmed table. -/
theorem stream [Fintype V] [Nonempty V] (hi : ∀ m, Function.Injective (e.addr m)) (hs : e.Separate)
    {c : ℕ} (hc : Fibers e.hit e.view c) (a : Cut X Z V M E W)
    (k : State Z X V → W → ℝ≥0∞) (g : Multiset V → ℝ≥0∞) (hg : Monotone g)
    (hk : ∀ s w, e.Valid s → k s w ≤ g s.seen) (n : ℕ) (f : Z → X) (w : W) :
    play e a k n (start f) w ≤ avg fun vs : Fin n → V ↦ g (List.ofFn vs) :=
  (play_le e hi hs a k (fun s _ ↦ g s.seen) hk n _ _ (e.valid_start _)).trans
    (e.run_le (e.balanced hi hc) a.policy n f w g hg)

end leanSphincs.QuantumGame.Stopped.Instrument
