module

public import Proof.Quantum.RomAverage.Internal

@[expose] public section

/-!
# The charge of the internalized adversary

A short hash query of the adversary becomes one query to a short port, a long one only coin draws, a
coin draw one coin draw and a signing request one signing request. So an adversary that makes at most `q`
hash queries on every path (`Game.HasOwnQueryBound`) gives an internalized adversary that makes at most
`q` short-port queries on every path (`internalize_cost`).
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum.RomAverage

open Security.Short (IsShort)

variable [Params]

/-- One for each query to a short port. -/
def shortCost : (W + SigningSpec).Domain → ℕ
  | .inl (.inr _) => 1
  | _ => 0

theorem queryCost_bind {γ δ : Type} {oa : OracleComp (W + SigningSpec) γ}
    {ob : γ → OracleComp (W + SigningSpec) δ} {b₁ b₂ : ℕ}
    (h₁ : Model.QueryCostAtMost oa shortCost b₁) (h₂ : ∀ x, Model.QueryCostAtMost (ob x) shortCost b₂) :
    Model.QueryCostAtMost (oa >>= ob) shortCost (b₁ + b₂) :=
  isQueryBound_bind (· + ·) (fun _ _ _ _ h => ⟨by omega, by omega⟩)
    (fun _ _ _ _ h => ⟨by omega, by omega⟩) h₁ h₂

theorem queryCost_priv {γ : Type} (p : ProbComp γ) (b : ℕ) :
    Model.QueryCostAtMost (priv p) shortCost b := by
  induction p using OracleComp.inductionOn with
  | pure a => exact isQueryBound_pure _ _ _ _
  | query_bind n k ih =>
      simp only [priv, simulateQ_bind, simulateQ_spec_query, coins] at ih ⊢
      rw [Model.QueryCostAtMost, isQueryBound_query_bind_iff]
      exact ⟨Nat.zero_le _, fun u => ih u⟩

variable (eH : _root_.Quantum.Qrom.DigestResponse ≃ HashOutput)
  (eX : _root_.Quantum.Qrom.ExpansionResponse ≃ ShakeOutput)

theorem queryCost_step (t : (HashWorld + SigningSpec).Domain) (c : Cache) :
    Model.QueryCostAtMost ((internalImpl eH eX t).run c) shortCost (Game.ownHashCost t) := by
  rcases t with (n | (x | x)) | m
  · rw [internalImpl_draw_run, Model.QueryCostAtMost, isQueryBound_query_bind_iff]
    exact ⟨Nat.zero_le _, fun _ => isQueryBound_pure _ _ _ _⟩
  · by_cases hx : IsShort x
    · rw [internalImpl_keccak_short_run eH eX hx, Model.QueryCostAtMost, isQueryBound_query_bind_iff]
      exact ⟨le_refl _, fun _ => isQueryBound_pure _ _ _ _⟩
    · rw [internalImpl_keccak_long_run eH eX hx]
      exact queryCost_priv _ _
  · by_cases hx : IsShort x
    · rw [internalImpl_shake_short_run eH eX hx, Model.QueryCostAtMost, isQueryBound_query_bind_iff]
      exact ⟨le_refl _, fun _ => isQueryBound_pure _ _ _ _⟩
    · rw [internalImpl_shake_long_run eH eX hx]
      exact queryCost_priv _ _
  · rw [internalImpl_sign_run, Model.QueryCostAtMost, isQueryBound_query_bind_iff]
    exact ⟨Nat.zero_le _, fun _ => isQueryBound_pure _ _ _ _⟩

/-- The internalized adversary from any table of long answers makes at most as many short-port
queries as the adversary makes hash queries. -/
theorem queryCost_run {β : Type} (A : OracleComp (HashWorld + SigningSpec) β) (q : ℕ)
    (h : Model.QueryCostAtMost A Game.ownHashCost q) (c : Cache) :
    Model.QueryCostAtMost ((simulateQ (internalImpl eH eX) A).run c) shortCost q :=
  IsQueryBound.simulateQ_run_of_step (mapBudget := id) (combine := (· + ·))
    (stepBudget := fun t _ => Game.ownHashCost t) h (fun h₁ h₂ => queryCost_bind h₁ h₂)
    (fun t _ s _ => queryCost_step eH eX t s) (fun _ _ h => by simp only [id]; omega) c

/-- **The charge.** An adversary with at most `q` own hash queries on every path internalizes to one
with at most `q` short-port queries on every path. -/
theorem internalize_cost (adv : Game.Adversary) (q : ℕ) (h : Game.HasOwnQueryBound adv q)
    (pk : PublicKey) : Model.QueryCostAtMost (internalize eH eX adv pk) shortCost q := by
  rw [internalize, StateT.run'_eq, Model.QueryCostAtMost, isQueryBound_map_iff]
  exact queryCost_run eH eX (adv.main pk) q (h pk) ∅

end leanSphincs.Quantum.RomAverage
