module

public import Model.Quantum.Permutation
public import Proof.Generic.Definitions
public import Proof.Quantum.Sponge.KeccakBytes

@[expose] public section

/-! Concrete game instances. `Spec.Gen` and the Keccak register equivalence live in the proof
tree; the public model itself depends on neither. `avg` is a uniform choice outside the entire
interaction, not a resampling at each call. -/

namespace leanSphincs.QuantumGame

open Spec Model QuantumBridge _root_.Quantum.Qrom OracleComp
open scoped ENNReal

/-- Byte-level SUF-CMA for fixed functions. No domain restriction on the returned signature. -/
def honest (p : Profile) (s : Seed) (H : Hashes Id) : Honest :=
  let k := (Gen.keygen H s.toList p.b).run
  ⟨k.1, fun m ↦ (Gen.sign H k.2 m.toList).run,
    fun f ↦ (Gen.verify H k.1 f.1.toList f.2).run⟩

/-- The SHAKE length is a prefix selector, not part of the address. -/
def romHashes {D : Type} (enc : Bytes → D) (H : D → DigestResponse)
    (X : D → ExpansionResponse) : Hashes Id where
  keccak256 m := bytesLE 32 ((bitsEquiv 256).symm (H (enc m)))
  shake256 m l := (bytesLE 18432 ((bitsEquiv (8 * 18432)).symm (X (enc m)))).take l

noncomputable def romAt {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
    (p : Profile) (a : Adversary (romReg D)) : ℝ≥0∞ :=
  avg fun H ↦ avg fun X ↦ avg fun s ↦ win (romAct H X) (honest p s (romHashes enc H X)) a

noncomputable def romWin (p : Profile) (a : Adversary (romReg Address)) : ℝ≥0∞ :=
  romAt address p a

def rpmHonest (p : Profile) (s : Seed) (σ : Equiv.Perm KeccakState) : Honest :=
  honest p s (hashesOf σ)

def rpmAction (σ : Equiv.Perm KeccakState) : Action (rpmReg (X × Z)) :=
  rpmAct (keccakStateEquiv.symm.trans (σ.trans keccakStateEquiv))

noncomputable def rpmWin (p : Profile) (a : Adversary (rpmReg (X × Z))) : ℝ≥0∞ :=
  avg fun σ ↦ avg fun s ↦ win (rpmAction σ) (rpmHonest p s σ) a

theorem schemeAt_eq (p : Profile) (s : Seed) (σ : Equiv.Perm KeccakState) :
    schemeAt p s σ = rpmHonest p s σ := by
  simp only [schemeAt, scheme, deterministic, simulateQ_keygen, simulateQ_sign,
    simulateQ_verify, evalWithAnswerFn_pure]
  rfl

theorem permutationWin_eq (p : Profile) (a : Adversary (rpmReg (X × Z))) :
    permutationWin keccakStateEquiv p a = rpmWin p a := by
  simp only [permutationWin, schemeAt_eq, rpmWin, rpmAction]

end leanSphincs.QuantumGame
