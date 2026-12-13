module

public import Proof.Quantum.RpmClassical.Game

@[expose] public section

namespace leanSphincs.QuantumGame.RpmClassical

open Model Spec Transfer Signing OracleComp OracleSpec

/-- Keep the transcript and the forgery instead of projecting to the statement's winning bit. -/
noncomputable def transcript (p : Profile) (a : OneKey) :
    OracleComp RandomPermutationOracles (Output × ℕ × ℕ) := do
  let seed ← liftM (scheme p).sampleSeed
  let r ← withQueryCost permutationCallCost ((scheme p).generateKeys seed)
  (fun z ↦ ((z.1, toLog z.2.1), z.2.2 .direct, z.2.2 .sign)) <$>
    (simulateQ (SingleUser.countedOracles (scheme p) r.1.2) (a r.1.1)).run ([], 0)

theorem transcript_fixed (p : Profile) (σ : Equiv.Perm KeccakState) (a : OneKey) :
    simulateQ (permutationImpl σ) (transcript p a) = ($ᵗ Seed) >>= fun s ↦ joint p σ s a := by
  simp only [transcript, simulateQ_bind, simulateQ_permutationImpl_liftM, keygen_cost, pure_bind,
    simulateQ_map]
  refine bind_congr fun s ↦ ?_
  exact phase_fixed p (Gen.keygen (hashesOf σ) s.toList p.b).run.2 σ
    (a (Gen.keygen (hashesOf σ) s.toList p.b).run.1) [] 0

theorem avg_countLaw_embed (p : Profile) (adv : Model.Adversary 1 PK Req Bytes)
    (S : Set (Output × ℕ × ℕ)) :
    (avg fun σ ↦ avg fun s ↦ countLaw (rpmAction σ) (rpmHonest p s σ)
      (calls.embed (oneKeyAdversary adv)) S) =
      Pr{let z ← runWithRandomPermutation (transcript p (oneKeyAdversary adv))}[z ∈ S] := by
  rw [randomPermutationModelEquiv_prEvent, uniformPermutation,
    @prEvent_uniform_bind _ _ (SampleableType.ofFintype _) _]
  refine avg_congr fun σ ↦ ?_
  rw [transcript_fixed, prEvent_uniform_bind]
  exact avg_congr fun s ↦ countLaw_embed_fixed_apply p σ s _ S

end leanSphincs.QuantumGame.RpmClassical
