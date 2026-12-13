module

public import Proof.Qrom.Assembly.JudgeLeaf
public import Proof.Qrpm.Assembly.JudgeTag

@[expose] public section

/-!
# Held paths of a compiled classical program of reads of `h`

Along every path of the compiled program `compile (rcall B adr) x`, with log `L'` extending the
starting log `L`, every database view holding `L'` answers the classical program, through
`viewAns adr`, with the value of the path; the path reads `h` at most `n` times and never `k`,
`k'`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.JudgeRead

open Matrix IPFunctor OracleSpec _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Stopped Qrpm.Judge
open Qrpm.Core (Prog compile Within)
open scoped Kronecker

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {M : Type}
  [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {good : LazyProg X Z S D → Prop}

/-- The answers of a database view to classical calls: the `h` cell at the call's address. -/
def viewAns {Q : Type} (adr : Q → Z) (V : DbReg X Z) : Q → X := fun q ↦ (V.1 (adr q)).getD 0

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
theorem readCount_snoc (port : SpongePort) (L : QueryLog (spongeOSpec X Z))
    (e : (q : SpongeQuery X Z) × spongeOSpec X Z q) :
    readCount port (L ++ [e]) = readCount port L + if e.1.port = port then 1 else 0 := by
  simp [readCount, List.countP_append]

/-- The leaf property of a compiled program started from log `L`. -/
def HeldLeaf {Q α : Type} (adr : Q → Z) (x : Prog Q X α) (n : ℕ) (L : QueryLog (spongeOSpec X Z))
    (L' : QueryLog (spongeOSpec X Z)) (a : α) : Prop :=
  L <+: L' ∧ readCount .h L' ≤ readCount .h L + n ∧ readCount .k L' = readCount .k L ∧
    readCount .k' L' = readCount .k' L ∧ ∀ V : DbReg X Z, DbReg.Agrees L' V → x.eval (viewAns adr V) = a

theorem held_compile (v : (s : S) → D s) {Q α : Type} (adr : Q → Z) (B : QReg) (x : Prog Q X α) :
    ∀ (n : ℕ), Within x n → ∀ L : QueryLog (spongeOSpec X Z),
      Held (T := recSpec S M) (HeldLeaf adr x n L)
        (realizeT (good := good) v (readLiftQ good (compile (rcall (M := M) B adr) x))) L := by
  induction x with
  | pure a =>
    intro n _ L
    exact held_realize_pure v a ⟨List.prefix_refl L, Nat.le_add_right _ _, rfl, rfl, fun _ _ ↦ rfl⟩
  | call q k ih =>
    intro n hn L
    cases n with
    | zero => exact hn.elim
    | succ n =>
    rw [show compile (rcall (M := M) B adr) (.call q k) =
      (rcall (M := M) B adr q).bind fun r ↦ compile (rcall B adr) (k r) from rfl,
      readLift_bind₂, realizeT_bind₂]
    refine Held.bind ?_
    rw [rcall, QuantumComp₂.map_eq_bind_pure, readLift_bind₂, realizeT_bind₂]
    refine Held.bind (held_readCall v _ B (fun _ _ ↦ rfl) fun r w hw ↦ held_realize_pure v _ ?_)
    refine (ih _ n (hn _) _).mono fun L' a h ↦ ?_
    obtain ⟨hp, hh, hk, hk', hV⟩ := h
    have hr : r.1 = some w := hw
    have hL : L <+: L' := (List.prefix_append L _).trans hp
    have hcnt := fun port ↦ readCount_snoc port L
      (⟨query (HwRead.readH (adr q) (keepUpd (adr q))), w⟩ :
        (q : SpongeQuery X Z) × spongeOSpec X Z q)
    have h1 := hcnt .h
    have h2 := hcnt .k
    have h3 := hcnt .k'
    simp only [Qrpm.Judge.query, SpongeQuery.port, ite_true, reduceCtorEq, ite_false, add_zero] at h1 h2 h3
    simp only [Qrpm.Judge.query] at hh hk hk'
    refine ⟨hL, by omega, by omega, by omega, fun V hag ↦ ?_⟩
    · have he : dbAns V (SpongeQuery.h (adr q)) = some w :=
        hag ⟨SpongeQuery.h (adr q), w⟩ (hp.subset (List.mem_append_right _ (List.mem_singleton_self _)))
      have hq : viewAns adr V q = (r.1).getD 0 := by
        rw [hr]
        exact congrArg (fun o ↦ Option.getD o 0) he
      change Prog.eval (viewAns adr V) (k (viewAns adr V q)) = a
      rw [hq]
      exact hV V hag

end leanSphincs.QuantumGame.Qrom.Assembly.JudgeRead
