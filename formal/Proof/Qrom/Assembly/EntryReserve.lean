module

public import Proof.Qrom.Assembly.ReserveBook
public import Proof.Quantum.StaticWave.Carrier
public import Proof.Quantum.StaticWave.TotalDB
public import Proof.Quantum.StaticWave.Interaction

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Matrix Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Graph TargetAssignment _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests)

noncomputable def startAt : SubState (U × @Store p.params) :=
  letI := p.params
  Sector.cut (trialSet p P w) H (entry p P w)

theorem initial_support : letI := p.params
    Trial.Supp {s | (∀ z ∉ trialSet p P w, s.1.1 z = none) ∧ s.2.1 = Deploy.initW p P w}
      (startAt p P w H).matrix := by
  let _ := p.params
  have hh := Cut.support_of_mass (entry p P w).posSemidef (Deploy.entry_supp p P w)
  refine Cut.support_conj (L := (1 : Matrix U U ℂ) ⊗ₖ Sector.secProj (Finset Coord × Selector.Memory)
    (trialSet p P w) H) hh ?_
  intro a b hab hb
  have ho := (Sector.keepsOff_secProj (trialSet p P w) H a b hab).2
  exact ⟨fun z hz ↦ (ho.1 z hz).trans (by rw [hb.1]; rfl), (congrArg Prod.fst ho.2.2).trans hb.2⟩

theorem initial_zero (s : ℕ) : letI := p.params
    (account p P w H).bank (A := U) Journal.start s (startAt p P w H) = 0 := by
  let _ := p.params
  refine Cut.predicted_zero (startAt p P w H) (event p P w H Journal.start) _ _ ?_
  rintro a ha v ⟨z,y,hz,hy⟩
  have hh := (initial_support p P w H a a ha).1
  have hp : installed p P w Journal.start z ∨ visited p P w Journal.start z ∨ staticAt p P w z := by
    by_contra! hn
    have hw := (hardware_start p P w).off z hn.1
    rw [unionH_apply, hh.2, hw, hh.1 z hn.2.2] at hz
    change none = some y at hz
    cases hz
  change y ∈ targets p P w H Journal.start v z at hy
  rw [targets_empty p P w H Journal.start v z hp] at hy
  exact hy

theorem initial_stable : letI := p.params
    Stable p P w H Journal.start (startAt p P w H) := by
  let _ := p.params
  constructor
  · refine (initial_support p P w H).mono ?_
    intro s hs
    change Hardware p P w Journal.start s.2.1
    rw [hs.2]
    exact hardware_start p P w
  · unfold Trial.DSupp Trial.Supp Trial.dec
    rw [MatrixMap.amplifyLeft_conj]
    exact TotalDB.decNoBot_ecut (Sector.secSet _ (trialSet p P w) H) (ρ := entry p P w)
      (TotalDB.runtimeR_run₂_post_decNoBot empty (setup p P w) ()
        (ρ := (SubState.basis () : SubState U).prod oracle.init)
        (TotalDB.decNoBot_init empty (SubState.basis () : SubState U).matrix))
  · let E := Sector.secSet (Finset Coord × Selector.Memory) (trialSet p P w) H
    let N := (1 : Matrix U U ℂ) ⊗ₖ diagonal (fun s : Store ↦ if s ∈ E then (1 : ℂ) else 0)
    let C := (1 : Matrix U U ℂ) ⊗ₖ compressReg DigestResponse Address (Finset Coord × Selector.Memory)
    have he : (1 : Matrix U U ℂ) ⊗ₖ hwDecProj E = C * N * C := by
      unfold C N
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      rfl
    have hc : C * C = 1 := one_kron_compressReg_mul_self
    unfold Trial.DSupp Trial.Supp Trial.dec startAt Sector.cut
    rw [MatrixMap.amplifyLeft_conj, Sector.ecut_matrix, he, TotalDB.conj_conj,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.one_mul, ← TotalDB.conj_conj]
    refine (querySupportedOn_univ Prod.snd (MatrixMap.conj C (entry p P w).matrix)).conj ?_
    intro a b h _
    by_contra hn
    unfold N at h
    rw [one_kron_diagonal_snd, diagonal_apply] at h
    simp [show a.2 ∉ E from hn] at h
  · simp [Journal.start]

noncomputable def openings := letI := p.params; clear (parameter p P w) (data p P w) (limit p)

def Ready : Prop :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  Cut.Rules hPort oracle w (issue p P w) (judge p P w) Won (openings p P w) (account p P w H)

theorem sector_play {b : Adversary OnlyH} {q : ℕ} (hb : Bounded b q p.limit)
    (hr : Ready p P w H) :
    played p P w b (startAt p P w H) ^ (2⁻¹ : ℝ) ≤ chargeH p q * Cut.wt (startAt p P w H) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let pk := publicBytes p P w ++ (Surrogates.nodes p (tab w)).flatten
  have h := Cut.backward hPort oracle w (issue p P w) (judge p P w) Won
    (openings p P w) (account p P w H) MeasurableSpace.measurableSet_top hr (b pk)
    (hb pk).1 (hb pk).2 Journal.start [] (fun _ ↦ none) (startAt p P w H)
    ⟨Journal.fits_start,initial_stable p P w H⟩
  unfold Cut.Account.bound at h
  rw [initial_zero] at h
  exact h.trans (initial_chargeH p q _)

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
