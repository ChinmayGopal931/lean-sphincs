module

public import Proof.Qrpm.Assembly.BookState
public import Proof.Qrpm.Assembly.ShadowLedger
public import Proof.Qrpm.Assembly.DeploySafe
public import Proof.Quantum.StaticWave.AwardInteraction

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  {A : QReg}

/-- The classical evidence `L` is private to a branch: it is not an additional
oracle. No absence of live contacts with the hidden part of the graph is assumed. -/
structure State (bs : List (@Batch p.params)) (L : List Trial.Call)
    (ρ : SubState (A × Store p M)) : Prop where
  safe : Supp {s | Deploy.Safe π p P T y f bs s} ρ.matrix
  total : DSupp {s | NoBotDb s.1} ρ.matrix
  fixed : Inv3 (reg π p P T y t) t ρ.matrix
  reads : DSupp (Trial.PageD π L) ρ.matrix

structure Valid (j : @Journal p.params) (l : Log) (mo : Cut.Memo) (q s : ℕ)
    (ρ : SubState (A × Store p M)) : Prop where
  fits : letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j l mo
  live : letI := p.params; ∃ L : List Trial.Call, Saved π p P T y f j L ∧
    RoomFor π p P T y f q s L ρ ∧ State π p P T y f t j.batches L ρ

noncomputable def account : Cut.Account (QReg.of (Store p M)) (@Journal p.params) :=
  letI := p.params
  { valid := fun j l mo q s ρ ↦ Valid π p P T y f t j l mo q s ρ
    bank := fun j s ρ ↦ Cut.predicted (bad π p P T y f t j) j.seen s ρ
    rate := fun j s ↦ Cut.forecast (fun d ↦ 6 * Event.qrpmRate (2^79 + (2^79 - 1)) d) j.seen s
    verify := 2^12
    fixed := (2^42)⁻¹
    step := (2^60)⁻¹ }

end leanSphincs.QuantumGame.Qrpm.Book
