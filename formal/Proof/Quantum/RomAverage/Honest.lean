module

public import Proof.Quantum.RomAverage.Split
public import Proof.Rpm.Correctness
public import Proof.Rpm.TwoHashes

@[expose] public section

/-!
# The honest algorithms against the split oracles

Key generation, the signer and the verifier ask only short hash inputs (`Proof/Reduction/ShortInputs.lean`),
so against `splitImpl f g` they run deterministically, leave the cache of long answers unchanged and
return their values at the fixed functions `f` and `g` (`keygen_split`, `sign_split`, `verify_split`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum.RomAverage

open Security.Natural Rpm
open Security.Short (IsShort bound bound_ge)

variable [Params]

/-- Keccak-256 as a fixed function. -/
def keccakImpl (f : HashInput → HashOutput) : QueryImpl HashSpec Id := f

/-- SHAKE256 as a fixed function. -/
def shakeImpl (g : HashInput → ShakeOutput) : QueryImpl ShakeSpec Id := g

/-- The two hashes as fixed functions. -/
def fixedImpl (f : HashInput → HashOutput) (g : HashInput → ShakeOutput) :
    QueryImpl HashesSpec Id :=
  keccakImpl f + shakeImpl g

/-- A computation over the two hashes whose one-oracle form asks only short inputs runs against the
split oracles as its value at the fixed functions. -/
theorem hashSplit_run_of_only (f : HashInput → HashOutput) (g : HashInput → ShakeOutput)
    {β : Type} (oa : OracleComp HashesSpec β)
    (h : Security.Short.Only (simulateQ (@tableImpl _ ⟨g⟩) oa)) (s : Cache) :
    (simulateQ (hashSplit f g) oa).run s = pure (simulateQ (fixedImpl f g) oa, s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure b => rfl
  | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_spec_query] at h
      rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind]
      rcases t with x | x
      · change Security.Short.Only (liftM (HashSpec.query x) >>= _) at h
        rw [Security.Short.Only, isQueryBoundP_query_bind_iff] at h
        have hx : IsShort x := by
          rcases h.1 with hnot | hzero
          · simpa using hnot
          · omega
        have hk : Security.Short.Only (simulateQ (@tableImpl _ ⟨g⟩) (k (f x))) := by
          have := h.2 (f x)
          simpa [hx, Security.Short.Only] using this
        simp only [hashSplit, hx, ↓reduceIte, StateT.run_pure, pure_bind]
        show _ = pure (simulateQ (fixedImpl f g) (k (f x)), s)
        exact ih (f x) hk s
      · change Security.Short.Only (@tableQuery _ ⟨g⟩ x >>= _) at h
        simp only [tableQuery, bind_assoc, pure_bind] at h
        rw [Security.Short.Only, isQueryBoundP_query_bind_iff] at h
        have hx : IsShort x := by
          rcases h.1 with hnot | hzero
          · simpa using hnot
          · omega
        have hk : Security.Short.Only (simulateQ (@tableImpl _ ⟨g⟩) (k (g x))) := by
          have := h.2 (f x)
          simpa [hx, Security.Short.Only] using this
        simp only [hashSplit, hx, ↓reduceIte, StateT.run_pure, pure_bind]
        show _ = pure (simulateQ (fixedImpl f g) (k (g x)), s)
        exact ih (g x) hk s

/-- The same for a computation over the two hashes run inside the game's oracles. -/
theorem splitImpl_run_liftM_of_only (f : HashInput → HashOutput) (g : HashInput → ShakeOutput)
    {β : Type} (oa : OracleComp HashesSpec β)
    (h : Security.Short.Only (simulateQ (@tableImpl _ ⟨g⟩) oa)) (s : Cache) :
    (simulateQ (splitImpl f g) (liftM oa : OracleComp HashWorld β)).run s =
      pure (simulateQ (fixedImpl f g) oa, s) := by
  rw [splitImpl, QueryImpl.simulateQ_add_liftM_right]
  exact hashSplit_run_of_only f g oa h s

theorem liftM_hash_eq {β : Type} (v : OracleComp HashSpec β) :
    (liftM v : OracleComp HashWorld β) = liftM (liftM v : OracleComp HashesSpec β) := rfl

/-! ### Values at the fixed functions -/

/-- Evaluating the two hash oracles at fixed functions. -/
noncomputable def fixedHom (f : HashInput → HashOutput) (g : HashInput → ShakeOutput) :
    @SchemeHom _ (OracleComp HashesSpec) Id _ _ _ _ (idHash f) (idShake g) :=
  letI := idHash f
  letI := idShake g
  { map := fun x ↦ simulateQ (fixedImpl f g) x
    map_pure := fun a ↦ simulateQ_pure _ a
    map_bind := fun x k ↦ simulateQ_bind _ x k
    map_hash := fun input ↦ simulateQ_spec_query (fixedImpl f g) (.inl input)
    map_shake := fun call ↦ by
      show simulateQ (fixedImpl f g) (shakePrefix call.2 <$>
        (liftM (HashesSpec.query (.inr call.1)) : OracleComp HashesSpec ShakeOutput)) =
          shakePrefix call.2 (g call.1)
      rw [simulateQ_map, simulateQ_spec_query]
      rfl }

theorem keygen_value (f : HashInput → HashOutput) (g : HashInput → ShakeOutput) (seed : MasterSeed) :
    simulateQ (fixedImpl f g)
        (leanSphincs.Seeded.keygenFromSeed seed : OracleComp HashesSpec (PublicKey × leanSphincs.Seeded.SecretKey)) =
      @leanSphincs.Seeded.keygenFromSeed _ Id _ (idHash f) (idShake g) seed := by
  let := idHash f
  let := idShake g
  exact (fixedHom f g).map_keygenFromSeed seed

theorem sign_value (f : HashInput → HashOutput) (g : HashInput → ShakeOutput)
    (sk : leanSphincs.Seeded.SecretKey) (m : Message) :
    simulateQ (fixedImpl f g) (leanSphincs.Seeded.sign sk m : OracleComp HashesSpec (Option Signature)) =
      @leanSphincs.Seeded.sign _ Id _ (idHash f) (idShake g) sk m := by
  let := idHash f
  let := idShake g
  exact (fixedHom f g).map_sign sk m

theorem simulateQ_tableImpl_liftM (g : HashInput → ShakeOutput) {β : Type}
    (v : OracleComp HashSpec β) :
    simulateQ (@tableImpl _ ⟨g⟩) (liftM v : OracleComp HashesSpec β) = v := by
  rw [← OracleComp.liftComp_eq_liftM,
    QueryImpl.simulateQ_liftComp_left_eq_of_apply _ (QueryImpl.ofLift HashSpec (OracleComp HashSpec))
      (fun _ => rfl), simulateQ_ofLift_eq_self]

theorem verify_value (f : HashInput → HashOutput) (g : HashInput → ShakeOutput) (pk : PublicKey)
    (m : Message) (sig : Signature) :
    simulateQ (fixedImpl f g) (liftM (Concrete.verify pk m sig : OracleComp HashSpec Bool) :
        OracleComp HashesSpec Bool) =
      @Concrete.verify _ Id _ (idHash f) pk m sig := by
  rw [fixedImpl, QueryImpl.simulateQ_add_liftM_left]
  let : ShakeTable := ⟨g⟩
  let := idHash f
  let := idShake g
  exact (tableEvalHom f g).map_verify pk m sig

/-! ### Only short inputs -/

theorem only_keygen (g : HashInput → ShakeOutput) (seed : MasterSeed) :
    Security.Short.Only (simulateQ (@tableImpl _ ⟨g⟩)
      (leanSphincs.Seeded.keygenFromSeed seed : OracleComp HashesSpec (PublicKey × leanSphincs.Seeded.SecretKey))) := by
  rw [@simulateQ_tableImpl_keygenFromSeed _ ⟨g⟩]
  exact @Security.Short.Seeded.Only.keygenFromSeed _ ⟨g⟩ seed

theorem only_verify (g : HashInput → ShakeOutput) (pk : PublicKey) (m : Message) (sig : Signature) :
    Security.Short.Only (simulateQ (@tableImpl _ ⟨g⟩)
      (liftM (Concrete.verify pk m sig : OracleComp HashSpec Bool) : OracleComp HashesSpec Bool)) := by
  rw [simulateQ_tableImpl_liftM]
  exact Security.Short.Only.verify pk m sig

section Sign

variable [ShakeTable]

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit leanSphincs.Seeded.finishSign
  leanSphincs.Seeded.signAttempt

theorem only_randomizer (prf : HashOutput) (parameter : PublicParameter) (message : Message) :
    Security.Short.Only (deriveRandomizer prf parameter message : OracleComp HashSpec Randomness) := by
  have hs : IsShort (randomizerHashInput prf parameter message) := by
    have := bound_ge; have := hashBytes_eq
    simp only [IsShort, Security.randomizerHashInput_length]
    omega
  unfold deriveRandomizer
  exact Security.Short.Only.bind (Security.Short.Only.query hs) (fun _ => Security.Short.Only.pure' _)

theorem only_signLoop (sk : leanSphincs.Seeded.SecretKey) (message : Message) :
    ∀ attempts randomness, Security.Short.Only (leanSphincs.Seeded.signDigestLoop sk message attempts randomness :
      OracleComp HashSpec (Option (Randomness × Index)))
  | 0, _ => Security.Short.Only.pure' _
  | attempts + 1, randomness => by
      rw [leanSphincs.Seeded.signDigestLoop]
      refine Security.Short.Only.bind (Security.Short.Seeded.Only.signAttempt _ _ _) (fun result => ?_)
      cases result with
      | none => exact only_signLoop sk message attempts (randomness + 1)
      | some _ => exact Security.Short.Only.pure' _

theorem only_seededSign (sk : leanSphincs.Seeded.SecretKey) (message : Message) :
    Security.Short.Only (leanSphincs.Seeded.sign sk message : OracleComp HashSpec (Option Signature)) := by
  have heq : (leanSphincs.Seeded.sign sk message : OracleComp HashSpec (Option Signature)) = (do
      let base ← deriveRandomizer sk.prf sk.parameter message
      let some (randomness, _) ← leanSphincs.Seeded.signDigestLoop sk message digestAttemptLimit base
        | return none
      leanSphincs.Seeded.finishSign sk message randomness) := by
    unfold leanSphincs.Seeded.sign leanSphincs.Seeded.finishSign
    rfl
  rw [heq]
  refine Security.Short.Only.bind (only_randomizer _ _ _) (fun base => ?_)
  refine Security.Short.Only.bind (only_signLoop sk message _ _) (fun result => ?_)
  rcases result with _ | ⟨randomness, _⟩
  · exact Security.Short.Only.pure' _
  · exact Security.Short.Only.finishSign _ _ _

end Sign

theorem only_sign (g : HashInput → ShakeOutput) (sk : leanSphincs.Seeded.SecretKey) (m : Message) :
    Security.Short.Only (simulateQ (@tableImpl _ ⟨g⟩)
      (leanSphincs.Seeded.sign sk m : OracleComp HashesSpec (Option Signature))) := by
  rw [@simulateQ_tableImpl_sign _ ⟨g⟩]
  exact @only_seededSign _ ⟨g⟩ sk m

/-! ### The honest runs -/

theorem keygen_split (f : HashInput → HashOutput) (g : HashInput → ShakeOutput) (seed : MasterSeed)
    (s : Cache) :
    (simulateQ (splitImpl f g) (liftM (leanSphincs.Seeded.keygenFromSeed seed :
        OracleComp HashesSpec (PublicKey × leanSphincs.Seeded.SecretKey)) :
        OracleComp HashWorld (PublicKey × leanSphincs.Seeded.SecretKey))).run s =
      pure (@leanSphincs.Seeded.keygenFromSeed _ Id _ (idHash f) (idShake g) seed, s) := by
  rw [splitImpl_run_liftM_of_only f g _ (only_keygen g seed), keygen_value]

theorem sign_split (f : HashInput → HashOutput) (g : HashInput → ShakeOutput)
    (sk : leanSphincs.Seeded.SecretKey) (m : Message) (s : Cache) :
    (simulateQ (splitImpl f g) (liftM (leanSphincs.Seeded.sign sk m : OracleComp HashesSpec (Option Signature)) :
        OracleComp HashWorld (Option Signature))).run s =
      pure (@leanSphincs.Seeded.sign _ Id _ (idHash f) (idShake g) sk m, s) := by
  rw [splitImpl_run_liftM_of_only f g _ (only_sign g sk m), sign_value]

theorem verify_split (f : HashInput → HashOutput) (g : HashInput → ShakeOutput) (pk : PublicKey)
    (m : Message) (sig : Signature) (s : Cache) :
    (simulateQ (splitImpl f g) (liftM (Concrete.verify pk m sig : OracleComp HashSpec Bool) :
        OracleComp HashWorld Bool)).run s =
      pure (@Concrete.verify _ Id _ (idHash f) pk m sig, s) := by
  rw [liftM_hash_eq, splitImpl_run_liftM_of_only f g _ (only_verify g pk m sig), verify_value]

end leanSphincs.Quantum.RomAverage
