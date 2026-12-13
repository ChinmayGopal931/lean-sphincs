module

public import Proof.Qrpm.Assembly.Book
public import Proof.Qrpm.Assembly.RepeatPage
public import Proof.Qrpm.Assembly.TrialPublish
public import Proof.Qrpm.Assembly.TrialCross
public import Proof.Qrpm.Assembly.DeployTrialStart
public import Proof.Qrpm.Assembly.RoomGrade

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core GraphLabels Load Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
  (y : @Round p.params → X) (f : JointKey)

/-- A witness for a transcript need only specify the three physical reads along
its stopped prefix. Different branches need not share the same transcript witness. -/
structure Saved (j : @Journal p.params) (L : List Trial.Call) : Prop where
  off : OffW (Trial.pageReg π L) (Deploy.full π p P T y f)
  record : letI := p.params; ∀ r ∈ j.pages, ∃ a : Base → Trial.Ans,
    r.scan = grindR digestLands (Trial.yq π (Trial.dinp p P T y f r.msg) a)
      (window id (base r.word) (limit p)) ∧
    Trial.scanCalls π (Trial.dinp p P T y f r.msg) digestLands a
      (window id (base r.word) (limit p)) ⊆ L

/-- Room for the remaining fully exposed signing paths, including all rejected candidates. -/
def calls (s : ℕ) : ℕ :=
  letI := p.params
  3 * (limit p + numLayers * 2^18) * s

structure RoomFor {M : Type} [Fintype M] [DecidableEq M] {A : QReg}
    (q s : ℕ) (L : List Trial.Call) (ρ : SubState (A × Store p M)) : Prop where
  pages : L.length + s * limit p ≤ 2^36
  space : ∃ n : ℕ, n + q + calls p s ≤ 2^72 ∧
    Trial.Graded π p (material p P T) y f n ρ

end leanSphincs.QuantumGame.Qrpm.Book
