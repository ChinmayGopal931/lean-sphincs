module

public import Proof.Quantum.Compile.Basic
public import Proof.Quantum.Games.Instances

@[expose] public section

/-! The measured-input oracle is one public local operation followed by one coherent
query. Keeping the response register outside the measurement is essential. -/

namespace leanSphincs.QuantumGame

open _root_.Quantum QuantumRuntime

variable {I : Type} {R : I → QReg}

abbrev Preprocessor (R : I → QReg) := ∀ i, SubInstrument (R i) (R i) Unit

noncomputable def onInput (D Y : Type) [Fintype D] [DecidableEq D] [Fintype Y] :
    SubInstrument (D × Y) (D × Y) Unit :=
  (DSubInstrument.classical (B := fun _ ↦ D) (fun _ : D ↦ ()) id).frame Y

noncomputable def preBlock (P : Preprocessor R) (i : I) : Block R (R i) :=
  (QComp.act (B := R i) (P i)).bind fun _ ↦ callBlock (R := R) i

theorem preBlock_cost (P : Preprocessor R) (i : I) :
    QuantumComp.IsTotalQueryBound (preBlock P i) 1 :=
  ⟨Nat.zero_le _, fun _ ↦ ⟨le_rfl, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ trivial⟩⟩⟩

theorem preBlock_step (P : Preprocessor R) (act : Action R) (i : I) :
    (unitaryOracle act).run₂ .instruments (preBlock P i) =
      ((P i).bind fun _ ↦ SubInstrument.relabel (act i)).frame Unit := by
  rw [preBlock, run₂_act_bind, SubInstrument.frame_bind]
  simp only [run₂_callBlock]
  rfl

noncomputable def rpmMeasure (S : Type) [Fintype S] [DecidableEq S] : Preprocessor (rpmReg S)
  | false => onInput S S
  | true => onInput S S

noncomputable def romMeasure (D : Type) [Fintype D] [DecidableEq D] : Preprocessor (romReg D)
  | false => onInput D Qrom.DigestResponse
  | true => onInput D Qrom.ExpansionResponse

theorem measured_rpm_step {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (π : Equiv.Perm S) (i : Bool) :
    (unitaryOracle (rpmAct π)).run₂ .instruments (preBlock (rpmMeasure S) i) =
      (classicalRpmOracle π).step i := by
  rw [preBlock_step]
  cases i <;> rfl

theorem measured_rom_step {D : Type} [Fintype D] [DecidableEq D]
    (H : D → Qrom.DigestResponse) (X : D → Qrom.ExpansionResponse) (i : Bool) :
    (unitaryOracle (romAct H X)).run₂ .instruments (preBlock (romMeasure D) i) =
      (classicalRomOracle H X).step i := by
  rw [preBlock_step]
  cases i <;> rfl

noncomputable def preprocess (P : Preprocessor R) : Compiler R R 1 :=
  ⟨preBlock P, preBlock_cost P⟩

open scoped ENNReal

variable {limit : ℕ} {bound : ℕ → ℝ≥0∞}

theorem Secure.rpm_of_qrpm {μ : Distribution PermWorld} {h : PermWorld → Honest}
    (H : Secure μ quantumPermutation h limit bound) :
    Secure μ classicalPermutation h limit bound := by
  have e : ∀ w, (preprocess (rpmMeasure _)).oracle (quantumPermutation w) =
      classicalPermutation w := by
    intro w
    change QuantumRuntime.mk U (SubState.basis ()) _ = QuantumRuntime.mk U (SubState.basis ()) _
    exact congrArg _ (funext (measured_rpm_step _))
  simpa only [one_mul] using Compiler.secure_of_compile _ H e

theorem Secure.rom_of_qrom {D : Type} [Fintype D] [DecidableEq D]
    {μ : Distribution (HashWorld D)} {h : HashWorld D → Honest}
    (H : Secure μ quantumHashes h limit bound) :
    Secure μ classicalHashes h limit bound := by
  have e : ∀ w : HashWorld D, (preprocess (romMeasure D)).oracle (quantumHashes w) =
      classicalHashes w := by
    intro w
    change QuantumRuntime.mk U (SubState.basis ()) _ = QuantumRuntime.mk U (SubState.basis ()) _
    exact congrArg _ (funext (measured_rom_step w.1 w.2.1))
  simpa only [one_mul] using Compiler.secure_of_compile _ H e

end leanSphincs.QuantumGame
