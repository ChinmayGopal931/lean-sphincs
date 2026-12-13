module

public import Proof.Qrom.Assembly.RequestStep
public import Proof.Qrom.Assembly.CommitReadPage
public import Proof.Qrom.Assembly.TrialKeep
public import Proof.Qrom.Assembly.TrialFinal

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Graph TargetAssignment Deploy CommitRead _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests) {A E : QReg}
  (e : A ≃ U × E) (ρ : SubState (A × (@Trial.Rt p.params).D))
  (j j' : @Journal p.params) (r : @Page p.params)

theorem Extension.batches (h : Extension p j j' r) : letI := p.params
    ∀ g, g ∈ j'.batches ↔ g = r.batch ∨ g ∈ j.batches := by
  let _ := p.params
  intro g
  have e : ∀ x, x ∈ j'.pages ↔ x ∈ r :: j.pages := fun x ↦ (h x).trans List.mem_cons.symm
  rw [show g = r.batch ∨ g ∈ j.batches ↔ g ∈ (j.push r).batches from List.mem_cons.symm]
  simp only [Journal.batches, Journal.push, List.mem_append, List.mem_map, e]

theorem hardware_no_trial {s : @Store p.params} (hs : Hardware p P w j s.2.1) :
    ∀ z ∈ trialSet p P w, s.2.1.1 z = none := by
  let _ := p.params
  intro z hz
  refine hs.off z fun hi ↦ ?_
  obtain ⟨u,rfl⟩ := installed_cell p P w j hi
  exact Option.some_ne_none u ((posOf_cellOf P w u).symm.trans
    (Commit.posOf_of_mem_trialAddrs (parameter p P w) (trialData p P w) hz))

theorem scanned_hardware (hi : Stable p P w H j ρ) : letI := p.params
    Trial.Supp {s | Hardware p P w j s.2.1} (scannedPage p P w ρ r).matrix := by
  let _ := p.params
  refine Trial.supp_scanned p P w r.msg r.word ρ r.scan (C := Set.univ) ?_ (fun _ _ ↦ trivial) hi.hw
  intro s s' hs he _ _
  change Hardware p P w j s'.2.1
  rw [he]; exact hs

theorem scanned_sector {j : @Journal p.params} (hi : Stable p P w H j ρ) : letI := p.params
    SecInv (trialSet p P w) H (scannedPage p P w ρ r).matrix := by
  let _ := p.params
  constructor
  · have hd := (Trial.dsupp_scanned p P w r.msg r.word ρ r.scan
      (G := Sector.secSet _ (trialSet p P w) H)
      (fun s s' hs he _ z hz ↦ by rw [he]; exact hs z hz) hi.fixed).mono Set.inter_subset_left
    exact congrArg SubState.matrix ((Trial.cut_eq_iff _ _ _).mpr hd)
  · exact (scanned_hardware p P w H ρ j r hi).mono fun s hs ↦ hardware_no_trial p P w j (s := s) hs

def Moved (s s' : @Store p.params) := letI := p.params
  eraseL (trialSet p P w) (dw s') = pageMove p P w r (eraseL (trialSet p P w) (dw s))

theorem moved_hardware (hx : Extension p j j' r) {s s' : @Store p.params}
    (hs : Hardware p P w j s.2.1) (hm : Moved p P w r s s') : Hardware p P w j' s'.2.1 := by
  let _ := p.params
  have hb := Extension.batches p j j' r hx
  unfold Moved pageMove at hm
  split at hm
  · let t : Store := ((eraseL (trialSet p P w) (dw s)).1,s.2)
    let t' : Store := ((eraseL (trialSet p P w) (dw s')).1,s'.2)
    exact hardware_stamp p P w j (s := t) (s' := t') r hs hb hm
  · rename_i hn
    have he : r.batch = none := Option.not_isSome_iff_eq_none.mp hn
    have hsub (g) (hg : g ∈ j'.batches) : g ∈ j.batches :=
      ((hb g).mp hg).elim (fun e ↦ (e.trans he).symm ▸ j.batch_root) id
    rw [show s'.2.1 = s.2.1 from congrArg Prod.snd hm]
    refine ⟨hs.fits, fun g hg ↦ hs.on _ (hsub _ hg),fun z hz ↦ hs.off z fun h ↦ hz ?_⟩
    obtain ⟨g,hg,hz⟩ := h
    exact ⟨g,(hb _).mpr (.inr hg),hz⟩

theorem moved_event (hx : Extension p j j' r) {s s' : @Store p.params}
    (hm : Moved p P w r s s') (d : Multiset (@ForsPrice.View p.params))
    (hy : s' ∈ event p P w H j' d) : s ∈ event p P w H j' d := by
  let _ := p.params
  refine event_change p P w H j' (fun _ ↦ id) (fun _ ↦ id) ?_ hy
  intro z hi _ ht
  have hn : z ∉ Deploy.cells p P w r.batch := by
    intro h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact hi ⟨r.batch,(Extension.batches p j j' r hx _).mpr (.inl rfl),u,mem_batchRows.mp hu,rfl⟩
  have hz : z ∉ trialSet p P w := ht
  let val := fun t : DbReg DigestResponse Address × Hw DigestResponse Address ↦ (t.2.1 z).or (t.1.1 z)
  have he (x : Store) : val (eraseL (trialSet p P w) (dw x)) = unionH x z := by
    simp only [val, eraseL, ite_eq_right hz, unionH_apply]; rfl
  rw [← he, ← he, show eraseL _ (dw s') = _ from hm]
  unfold pageMove
  split
  · unfold val
    rw [stamp_db_of_notMem _ _ _ hn, stamp_hw_of_notMem _ _ _ hn]
  · rfl

theorem last_hardware {j j' : @Journal p.params} (hi : Stable p P w H j ρ)
    (hx : Extension p j j' r) (hv : pageValid p P w H r) (a : Resp) : letI := p.params
    Trial.Supp {s | Hardware p P w j' s.2.1} (lastState p P w e ρ r a).matrix := by
  let _ := p.params
  refine Cut.support_of_mass (N := (U × E) × Trial.Rt.D) (q := Prod.snd)
    (F := {s : Store | Hardware p P w j' s.2.1}) (lastState p P w e ρ r a).posSemidef
    (nonpos_iff_eq_zero.mp ?_)
  refine (tailRun_post_mass_le p P w e H r hv _ (scanned_sector p P w H ρ r hi) a
    {s | Hardware p P w j s.2.1} ∅ {s | Hardware p P w j' s.2.1}ᶜ
    (Cut.mass_of_support (scanned_hardware p P w H ρ j r hi))
    (fun s hs s' he hy ↦ (hy (moved_hardware p P w j j' r hx (s := s) (s' := s') hs he)).elim)).trans ?_
  rw [Set.preimage_empty]
  exact (diagMass_empty' (scannedPage p P w ρ r).matrix).le

theorem last_mass {j j' : @Journal p.params} (hi : Stable p P w H j ρ)
    (hx : Extension p j j' r) (hv : pageValid p P w H r) (a : Resp)
    (d : Multiset (@ForsPrice.View p.params)) : letI := p.params
    Cut.mass (event p P w H j' d) (lastState p P w e ρ r a) ≤
      Cut.mass (event p P w H j' d) (scannedPage p P w ρ r) := by
  let _ := p.params
  refine (Cut.mass_diag (A := QReg.of (U × E)) (event p P w H j' d)
    (lastState p P w e ρ r a)).le.trans (le_trans ?_
      (Cut.mass_diag (A := A) (event p P w H j' d) (scannedPage p P w ρ r)).ge)
  exact tailRun_post_mass_le p P w e H r hv _ (scanned_sector p P w H ρ r hi) a
    {s | Hardware p P w j s.2.1} (event p P w H j' d) (event p P w H j' d)
    (Cut.mass_of_support (scanned_hardware p P w H ρ j r hi))
    (fun s _ s' he ↦ moved_event p P w H j j' r hx (s := s) (s' := s') he d)

theorem page_complete {j j' : @Journal p.params} (hi : Stable p P w H j ρ)
    (hx : Extension p j j' r) (hv : pageValid p P w H r) :
    FinalState p P w H e ρ j' r := by
  let _ := p.params
  exact ⟨fun _ ha ↦ tailRun_post_eq_zero p P w e H r hv _ (scanned_sector p P w H ρ r hi) ha,
    stable_tail p P w H e r ρ _ hi hx (last_hardware p P w H e ρ r hi hx hv _),
    last_mass p P w H e ρ r hi hx hv _⟩

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
