module

public import Proof.Transfer.SingleUser

@[expose] public section

/-!
# Counting modes by inclusion

Work in a counting mode is the sum of the counts of its kinds, so a larger mode charges more and a
bound in it is harder to meet. The classical advantages are therefore antitone in the mode
(`Model.advantage_mono_mode`, `Model.SingleUser.advantage_mono_mode`). In particular the local
mode `{direct, verifier}`, which also charges the final verification, has at most the advantage of
the mode `{direct}` of the quantum games, which charge the adversary's direct calls only
(`advantage_directVerifier_le_direct`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- Work is monotone in the counting mode. -/
theorem QueryCounts.work_mono (counts : QueryCounts) {mode mode' : Finset QueryKind}
    (h : mode ⊆ mode') : counts.work mode ≤ counts.work mode' :=
  Finset.sum_le_sum_of_subset h

/-- A larger counting mode has at most the advantage. -/
theorem advantage_mono_mode [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (bounds : List (Finset QueryKind × ℕ)) {mode mode' : Finset QueryKind} (h : mode ⊆ mode')
    (q : ℕ) (adversary : Adversary numUsers PublicKey Message Signature) :
    advantage scheme bounds mode' q adversary ≤ advantage scheme bounds mode q adversary :=
  prEvent_mono_of_support _ _ _ fun r _ hr ↦
    ⟨hr.1, (r.counts.work_mono h).trans hr.2.1, hr.2.2⟩

/-- `{direct, verifier}` has at most the advantage of `{direct}`. -/
theorem advantage_directVerifier_le_direct [DecidableEq Message] [DecidableEq Signature]
    {numUsers : ℕ} (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (bounds : List (Finset QueryKind × ℕ)) (q : ℕ)
    (adversary : Adversary numUsers PublicKey Message Signature) :
    advantage scheme bounds {.direct, .verifier} q adversary ≤
      advantage scheme bounds {.direct} q adversary :=
  advantage_mono_mode scheme bounds (by simp) q adversary

namespace SingleUser

/-- A larger counting mode has at most the advantage. -/
theorem advantage_mono_mode [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) (maxSignings : ℕ)
    {mode mode' : Finset QueryKind} (h : mode ⊆ mode') (q : ℕ)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature)) :
    advantage scheme maxSignings mode' q adversary ≤
      advantage scheme maxSignings mode q adversary :=
  prEvent_mono_of_support _ _ _ fun _ _ hr ↦
    ⟨hr.1, (Finset.sum_le_sum_of_subset h).trans hr.2.1, hr.2.2⟩

/-- `{direct, verifier}` has at most the advantage of `{direct}`. -/
theorem advantage_directVerifier_le_direct [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) (maxSignings q : ℕ)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature)) :
    advantage scheme maxSignings {.direct, .verifier} q adversary ≤
      advantage scheme maxSignings {.direct} q adversary :=
  advantage_mono_mode scheme maxSignings (by simp) q adversary

end SingleUser

end leanSphincs.Model

end
