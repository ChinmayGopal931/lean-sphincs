module

public import Proof.Quantum.Reverse.Strategy
public import Proof.Quantum.RomClassical.Game

@[expose] public section

/-!
# A deterministic signing-only tree as an adversary of the classical game

A deterministic classical strategy `Reverse.Tree` at a byte public key is compiled into a computation
of the game of `Proof/Rom/Game.lean` (`compile`): a forgery `(m, σ)` becomes the typed forgery
`decForgery`, a signing request `m` the typed request `decMessage m`, whose typed answer is read back
in bytes through `encSignature`. A direct call is never compiled into a query: it stops with the
decoded cutoff forgery. The adversary `adv p t` runs the tree at the encoded public key.

The adversary makes no queries of the coins or of the hash oracles (`compile_world`, `adv_own`), and
a tree that asks at most `s` signing requests on every path compiles to at most `s` signing requests
on every path (`compile_sign`, `adv_sign`).
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.NoDirect

open Spec Model Transfer QuantumBridge Quantum.Codec RomClassical

variable (p : Profile)

/-- The oracles of the classical game at a profile: coins, the two hashes and signing. -/
abbrev GameSpec := @_root_.leanSphincs.HashWorld p.params + @SigningSpec p.params

/-- A byte forgery as a typed forgery. -/
def decForgery (f : F) : @SignedMessage p.params :=
  @SignedMessage.mk p.params (decMessage f.1) (decSignature p f.2)

/-- The typed signing query of a byte request. -/
def signQuery (m : Req) : OracleComp (GameSpec p) (Option (@Signature p.params)) :=
  liftM ((GameSpec p).query (.inr (decMessage m)))

/-- **A tree as a computation of the classical game**: signing requests only; a direct call stops
with the decoded cutoff forgery. -/
def compile : Reverse.Tree → OracleComp (GameSpec p) (@SignedMessage p.params)
  | .done f => pure (decForgery p f)
  | .direct _ _ _ => pure (decForgery p dummy)
  | .sign m k => signQuery p m >>= fun r ↦ compile (k (r.map (@encSignature p.params)))

/-- **The classical adversary of a strategy**: the tree at the encoded public key. -/
def adv (t : PK → Reverse.Tree) : @Game.Adversary p.params :=
  @Game.Adversary.mk p.params fun pk ↦ compile p (t (@encPublicKey p.params pk))

/-- One per signing request, none for coins or hash calls. -/
def signW : (GameSpec p).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- One per coin or hash call, none for signing requests. -/
def worldW : (GameSpec p).Domain → ℕ
  | .inl _ => 1
  | .inr _ => 0

variable {p}

theorem compile_done (f : F) : compile p (.done f) = pure (decForgery p f) := rfl

theorem compile_direct (i : Bool) (x : X × Z) (k : X × Z → Reverse.Tree) :
    compile p (.direct i x k) = pure (decForgery p dummy) := rfl

theorem compile_sign (m : Req) (k : Resp → Reverse.Tree) :
    compile p (.sign m k) =
      signQuery p m >>= fun r ↦ compile p (k (r.map (@encSignature p.params))) := rfl

theorem adv_main (t : PK → Reverse.Tree) (pk : @PublicKey p.params) :
    @Game.Adversary.main p.params (adv p t) pk = compile p (t (@encPublicKey p.params pk)) := rfl

/-- A compiled tree makes no query weighted only off the signing port. -/
theorem compile_world (t : Reverse.Tree) (w : (GameSpec p).Domain → ℕ) (hw : ∀ m, w (.inr m) = 0) :
    QueryCostAtMost (compile p t) w 0 := by
  induction t with
  | done f => trivial
  | direct i x k _ => trivial
  | sign m k ih =>
    rw [compile_sign, signQuery]
    refine (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨(hw _).le, fun r ↦ ?_⟩
    rw [hw]
    exact ih _

/-- A tree with at most `s` signing requests on every path compiles to at most `s` signing
requests on every path, under any weight charging at most one per signing request. -/
theorem compile_signs {t : Reverse.Tree} {q s : ℕ} (h : t.Fits q s)
    (w : (GameSpec p).Domain → ℕ) (hw : ∀ m, w (.inr m) ≤ 1) :
    QueryCostAtMost (compile p t) w s := by
  induction t generalizing q s with
  | done f => trivial
  | direct i x k _ => trivial
  | sign m k ih =>
    rw [compile_sign, signQuery]
    exact (isWeightBound_query_bind_iff _ _ _ _).mpr
      ⟨(hw _).trans h.1, fun r ↦ (ih _ (h.2 _)).mono (by have := hw (decMessage m); omega)⟩

variable (p)

/-- **The adversary makes no hash calls.** -/
theorem adv_own (t : PK → Reverse.Tree) : @Game.HasOwnQueryBound p.params (adv p t) 0 :=
  fun _ ↦ compile_world _ (@Game.ownHashCost p.params) fun _ ↦ rfl

/-- The adversary makes no queries of the coins or the hash oracles. -/
theorem adv_world (t : PK → Reverse.Tree) (pk : @PublicKey p.params) :
    QueryCostAtMost (@Game.Adversary.main p.params (adv p t) pk) (worldW p) 0 :=
  compile_world _ (worldW p) fun _ ↦ rfl

/-- **The signing budget of the adversary**: at most `p.limit` signing requests on every path. -/
theorem adv_sign (t : PK → Reverse.Tree) (hf : ∀ pk, (t pk).Fits 0 p.limit)
    (pk : @PublicKey p.params) :
    QueryCostAtMost (@Game.Adversary.main p.params (adv p t) pk) (signW p) p.limit :=
  compile_signs (hf _) (signW p) fun _ ↦ le_rfl

/-- The signing budget at the game's `signatureLimit`. -/
theorem adv_signatureLimit (t : PK → Reverse.Tree) (hf : ∀ pk, (t pk).Fits 0 p.limit)
    (pk : @PublicKey p.params) :
    QueryCostAtMost (@Game.Adversary.main p.params (adv p t) pk) (signW p)
      (@signatureLimit p.params) := by
  rw [signatureLimit_eq]
  exact adv_sign p t hf pk

end leanSphincs.QuantumGame.Qrom.NoDirect
