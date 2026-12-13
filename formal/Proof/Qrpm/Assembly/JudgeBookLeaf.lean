module

public import Proof.Qrpm.Assembly.JudgePaidBook
public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.RoomGrade

@[expose] public section

/-!
# The terminal leaf of the book account

`leaf_of_held`: the `leaf` field of `AwardRules` for the book account with terminal effect
`paid … (fun _ ↦ keepMark) m₀`, from held leaves at `j.seen` and the support of the invariants,
by `paid_le` at every forecast extension `j.seen + t` and `reserve_avg`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial Judge Qrom.Assembly.JudgeLeaf
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical ENNReal Kronecker

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (m₀ : M)

omit [Fintype M] [DecidableEq M] in
theorem leafGoodD_mono {N : Type} {B B' : Set (HwReg X Z N)} (h : B ⊆ B')
    {Inv : Hw X Z × N → Prop} {I : HwReg X Z N → Prop} {α : Type} {W : Set α} {lh lk lk' : ℕ}
    {L : _root_.OracleSpec.QueryLog (spongeOSpec X Z)} {a : α}
    (hg : LeafGoodD B Inv I W lh lk lk' L a) : LeafGoodD B' Inv I W lh lk lk' L a := fun hw ↦
  let ⟨h1, h2, h3, h4⟩ := hg hw
  ⟨h1, h2, h3, fun he s hs hag ↦ h (h4 he s hs hag)⟩

theorem avg_mul_right' {E : Type} [Fintype E] (g : E → ℝ≥0∞) (w : ℝ≥0∞) :
    avg (fun e ↦ g e * w) = avg g * w := by
  simp only [mul_comm _ w]
  exact avg_mul w g

/-- **The terminal leaf of the book account.** -/
theorem leaf_of_held (hπ : PermGood π 18)
    (Inv : @Journal p.params → Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
    (I : @Journal p.params → List Trial.Call → Store p M → Prop)
    (hSur : letI := p.params; ¬GraphSurrogate.SurrogateHit (material p P T)
      (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y)
    (hheld : (letI := p.params; ¬GraphSurrogate.SurrogateHit (material p P T)
      (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y) →
      letI := p.params; ∀ (o : Output) (j : @Journal p.params) mo q s (L : List Trial.Call)
      (ρ : SubState (U × Store p M)),
      Valid π p P T y f t j o.2 mo q s ρ → Saved π p P T y f j L →
      RoomFor π p P T y f q s L ρ → State π p P T y f t j.batches L ρ →
      Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (bad (M := M) π p P T y f t j j.seen ∪ contactJ (M := M) π p P T y f)
          (Inv j) (I j L) Won 829 829 829)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [])
    (hsupp : ∀ (o : Output) (j : @Journal p.params) mo q s (L : List Trial.Call)
      (ρ : SubState (U × Store p M)),
      (letI := p.params; Valid π p P T y f t j o.2 mo q s ρ ∧ Saved π p P T y f j L ∧
        RoomFor π p P T y f q s L ρ ∧ State π p P T y f t j.batches L ρ) →
      QuerySupportedOn (fun m : U × Store p M ↦ m.2)
        {s : Store p M | NoBotDb s.1 ∧ (Inv j s.2 ∧ I j L s)}
        (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
          compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix)) :
    ∀ (o : Output) (j : @Journal p.params) mo q s (ρ : SubState (U × Store p M)),
      (account (M := M) π p P T y f t).valid j o.2 mo q s ρ →
      paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
        (account (M := M) π p P T y f t).bound j q s ρ := by
  have : Nonempty (@Security.ForsPrice.View p.params) :=
    letI := p.params; ⟨leanSphincs.Quantum.Fibers.outputKept default⟩
  intro o j mo q s ρ hv
  obtain ⟨L, hsaved, hroom, hstate⟩ := Valid.live hv
  obtain ⟨n, hn, hgr⟩ := hroom.space
  have hg : QuerySupportedOn (fun m : U × Store p M ↦ dbGrade m.2.1) (Set.Iic (2 ^ 72))
      ρ.matrix :=
    (Room.supported_live_grade p (material p P T) π y f hgr).imp fun a ha ↦
      le_trans (Set.mem_Iic.1 ha) (by omega)
  have hs := hsupp o j mo q s L ρ ⟨hv, hsaved, hroom, hstate⟩
  have hH := hheld hSur o j mo q s L ρ hv hsaved hroom hstate
  have hpaid : ∀ e : Fin s → @Security.ForsPrice.View p.params, letI := p.params;
      paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
        Cut.reserve (Cut.mass (bad (M := M) π p P T y f t j (j.seen + (List.ofFn e : Multiset _)))
          ρ) (6 * Event.qrpmRate (2 ^ 79 + (2 ^ 79 - 1)) (j.seen + (List.ofFn e : Multiset _)) *
            Cut.wt ρ) (Cut.wt ρ) (2 ^ 12) ((2 ^ 42)⁻¹) := by
    intro e
    have hH' : letI := p.params; Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (bad (M := M) π p P T y f t j (j.seen + (List.ofFn e : Multiset _)) ∪
          contactJ (M := M) π p P T y f) (Inv j) (I j L) Won 829 829 829)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [] :=
      Held.mono (fun _ _ ↦ leafGoodD_mono (Set.union_subset_union_left _
        (bad_mono (Multiset.le_add_right _ _)))) hH
    exact paid_le π p P T y f m₀ hπ t j _ (Inv j) (I j L) o hH' ρ hs hg
  have havg := Cut.reserve_avg hpaid
  rw [avg_const, avg_const] at havg
  refine havg.trans (Cut.reserve_mono le_rfl ?_ le_rfl ?_ ?_)
  · exact (avg_mul_right' _ _).le
  · exact le_self_add
  · exact le_self_add

end leanSphincs.QuantumGame.Qrpm.Book
