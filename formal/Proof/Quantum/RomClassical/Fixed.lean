module

public import Proof.Quantum.RomClassical.Lift
public import Proof.Quantum.Embedding.Adversary
public import Proof.Quantum.Codec.Honest

@[expose] public section

/-!
# A typed classical adversary in the byte-level quantum game, at fixed functions

A typed classical adversary `A` sees the typed public key, asks coins, the queries of a
specification `Q`, and typed signing requests, and outputs a `SignedMessage`. Its byte-level form
`byteAdversary p A` decodes the public key, encodes each request by `reqOf`, decodes each answer by
`decSignature`, and encodes its forgery; it stops before the request after the first
`signatureLimit` with a forgery without signature bytes (`lift`). Every path asks at most
`signatureLimit` requests and no more queries of `Q` than `A`.

At fixed hash functions `f`, `T` that the byte hashes `H` agree with (`HashesAgree`), embedded by
classical calls `C` answered by `ans`, it wins the byte game with the probability that `A` wins the
typed game: verification by the typed verifier, at most `signatureLimit` requests, and no answer
equal to the forgery (`win_embed_byteAdversary`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.RomClassical

open Spec Model Transfer Quantum.Codec _root_.leanSphincs.QuantumGame.Embedding

variable (p : Profile) {ι : Type} {Q : OracleSpec.{0, 0} ι}

/-- The losing forgery at the signing cutoff: no signature bytes. -/
def dummy : F := (Vector.replicate MSG_LEN 0, [])

/-- A typed forgery in bytes. -/
def encForgery (g : @SignedMessage p.params) : F := (reqOf (@SignedMessage.message p.params g),
  @encSignature p.params (@SignedMessage.signature p.params g))

/-- The typed algorithm of an adversary: coins, the queries of `Q`, typed signing requests. -/
abbrev TypedAdversary (Q : OracleSpec.{0, 0} ι) :=
  @PublicKey p.params → OracleComp ((unifSpec + Q) + @SigningSpec p.params) (@SignedMessage p.params)

/-- **The byte-level adversary of a typed one**, stopped at the signing limit. -/
def byteAdversary (A : TypedAdversary p Q) : ClassicalAdversary Q := fun pk ↦
  lift reqOf (Option.map (decSignature p)) (encForgery p) dummy (@signatureLimit p.params)
    (A (@decPublicKey p.params pk))

/-- The typed winning condition of the game of `Proof/Rom/Game.lean`, at a fixed verifier. -/
def typedWin (verify : @PublicKey p.params → Message → @Signature p.params → Bool)
    (pk : @PublicKey p.params) (z : @SignedMessage p.params × QueryLog (@SigningSpec p.params)) : Bool :=
  decide (@SigningTranscript.Valid p.params z.2 ∧ ¬@SigningTranscript.Contains p.params z.2 z.1) &&
    verify pk (@SignedMessage.message p.params z.1) (@SignedMessage.signature p.params z.1)

variable {p}

theorem byteAdversary_signing (A : TypedAdversary p Q) (pk : PK) :
    QueryCostAtMost (byteAdversary p A pk) signCost (@signatureLimit p.params) := by
  have h : (signCost : (ClassicalSpec Q).Domain → ℕ) = requestCost (W := unifSpec + Q) := by
    funext t
    rcases t with _ | _ <;> rfl
  rw [h]
  exact lift_signing _ _

theorem byteAdversary_cost (A : TypedAdversary p Q)
    (cost : ((unifSpec + Q) + @SigningSpec p.params).Domain → ℕ)
    (costB : (ClassicalSpec Q).Domain → ℕ) (hW : ∀ t, costB (.inl t) ≤ cost (.inl t))
    (hS : ∀ r, costB (.inr r) = 0) {q : ℕ} (h : ∀ pk, QueryCostAtMost (A pk) cost q) (pk : PK) :
    QueryCostAtMost (byteAdversary p A pk) costB q :=
  lift_cost cost costB hW hS _ (h _)

/-- A typed forgery and signing transcript in bytes. -/
def encOutput (z : @SignedMessage p.params × QueryLog (@SigningSpec p.params)) : Output :=
  (encForgery p z.1, logOf p z.2)

theorem encOutput_injective : Function.Injective (encOutput (p := p)) := by
  rintro ⟨⟨m, σ⟩, L⟩ ⟨⟨m', σ'⟩, L'⟩ h
  obtain ⟨hf, hl⟩ := Prod.mk.inj h
  obtain ⟨hm, hσ⟩ := Prod.mk.inj hf
  have hL : L = L' := by
    refine List.map_injective_iff.mpr (fun e e' he ↦ ?_) hl
    obtain ⟨x, r⟩ := e
    obtain ⟨x', r'⟩ := e'
    obtain ⟨hx, hr⟩ := Prod.mk.inj he
    obtain rfl := reqOf_injective hx
    obtain rfl := Option.map_injective (encSignature_injective p) hr
    rfl
  obtain rfl := reqOf_injective hm
  obtain rfl := encSignature_injective p hσ
  rw [hL]

/-- No encoded output has the cutoff's forgery. -/
theorem encOutput_ne_dummy (z : @SignedMessage p.params × QueryLog (@SigningSpec p.params))
    (log : Log) : encOutput z ≠ (dummy, log) := fun h ↦ by
  have h' := congrArg (fun o : Output ↦ o.1.2.length) h
  simp only [encOutput, encForgery, encSignature_length, dummy, List.length_nil] at h'
  exact SIG_pos.ne' h'

variable {H : Hashes Id} {f : QueryImpl HashSpec Id} {T : HashInput → @ShakeOutput p.params}

/-- **The byte law is the encoded typed law on valid transcripts.** Any event of the byte phase
that fails at the cutoff's forgery has the probability that the typed phase has at most
`signatureLimit` requests and meets the event in bytes. -/
theorem prEvent_byteAdversary_law (hH : @HashesAgree p.params H f T) (s : Seed)
    (ans : (t : ι) → Q.Range t) (A : TypedAdversary p Q) (E : Output → Prop)
    (hE : ∀ log, ¬E (dummy, log)) :
    Pr{let o ← simulateQ (answerImpl ans)
        (classicalRun (honest p s H).sign (byteAdversary p A (honest p s H).pk))}[E o] =
      Pr{let z ← simulateQ (answerImpl ans)
          (phase (signOf p f T (keysOf p f T s).2) (A (keysOf p f T s).1))}[
        @SigningTranscript.Valid p.params z.2 ∧ E (encOutput z)] := by
  rw [byteAdversary, decPublicKey_honest_pk hH]
  refine (prEvent_lift (answerImpl ans) (signOf p f T (keysOf p f T s).2) (honest p s H).sign
    (Option.map (@encSignature p.params)) (fun m ↦ by rw [honest_sign hH, decMessage_reqOf])
    (fun m ↦ decode_honest_sign hH s m)
    (fun log ↦ classicalRunFrom (W := unifSpec + Q) (honest p s H).sign log)
    (fun log a ↦ classicalRunFrom_pure _ log a)
    (fun log t k ↦ classicalRunFrom_query_bind_inl _ log t k)
    (fun log r k ↦ classicalRunFrom_query_bind_inr _ log r k)
    E hE (A (keysOf p f T s).1) (@signatureLimit p.params) []
    (fun g L ↦ @SigningTranscript.Valid p.params L ∧ E (encOutput (g, L)))
    (fun g L hL h ↦ absurd h.1 (show ¬L.length ≤ @signatureLimit p.params by omega))
    fun g L hL ↦ ?_).symm
  rw [List.nil_append]
  exact and_iff_right (show @SigningTranscript.Valid p.params L from hL)

/-- The typed law on valid transcripts, read from the byte law: a typed event on valid transcripts
has the probability of its encoded image. -/
theorem prEvent_byteAdversary_typed (hH : @HashesAgree p.params H f T) (s : Seed)
    (ans : (t : ι) → Q.Range t) (A : TypedAdversary p Q)
    (E : @SignedMessage p.params × QueryLog (@SigningSpec p.params) → Prop) :
    Pr{let o ← simulateQ (answerImpl ans)
        (classicalRun (honest p s H).sign (byteAdversary p A (honest p s H).pk))}[
        ∃ z, @SigningTranscript.Valid p.params z.2 ∧ E z ∧ encOutput z = o] =
      Pr{let z ← simulateQ (answerImpl ans)
          (phase (signOf p f T (keysOf p f T s).2) (A (keysOf p f T s).1))}[
        @SigningTranscript.Valid p.params z.2 ∧ E z] := by
  rw [prEvent_byteAdversary_law hH s ans A _ fun log ⟨z, _, _, h⟩ ↦ encOutput_ne_dummy z log h]
  refine prEvent_congr_of_support _ _ _ fun z _ ↦ ⟨fun ⟨hv, z', hv', hE, h⟩ ↦ ?_, fun h ↦
    ⟨h.1, z, h.1, h.2, rfl⟩⟩
  obtain rfl := encOutput_injective h
  exact ⟨hv, hE⟩

/-- **The typed and the byte-level signing phases at fixed functions.** The byte phase of the
byte-level adversary, with `C`'s queries answered by `ans`, wins with the probability that the
typed phase meets the typed winning condition. -/
theorem prEvent_byteAdversary (hH : @HashesAgree p.params H f T) (s : Seed) (ans : (t : ι) → Q.Range t)
    (A : TypedAdversary p Q) :
    Pr{let o ← simulateQ (answerImpl ans)
        (classicalRun (honest p s H).sign (byteAdversary p A (honest p s H).pk))}[wins (honest p s H) o] =
      Pr{let z ← simulateQ (answerImpl ans)
          (phase (signOf p f T (keysOf p f T s).2) (A (keysOf p f T s).1))}[
        typedWin p (verifyOf p f) (keysOf p f T s).1 z = true] := by
  rw [byteAdversary, decPublicKey_honest_pk hH]
  refine (prEvent_lift (answerImpl ans) (signOf p f T (keysOf p f T s).2) (honest p s H).sign
    (Option.map (@encSignature p.params)) (fun m ↦ by rw [honest_sign hH, decMessage_reqOf])
    (fun m ↦ decode_honest_sign hH s m)
    (fun log ↦ classicalRunFrom (W := unifSpec + Q) (honest p s H).sign log)
    (fun log a ↦ classicalRunFrom_pure _ log a)
    (fun log t k ↦ classicalRunFrom_query_bind_inl _ log t k)
    (fun log r k ↦ classicalRunFrom_query_bind_inr _ log r k)
    (wins (honest p s H))
    (fun log ↦ not_wins_of_length hH s (dummy, log) (show ([] : Bytes).length ≠ SIG from SIG_pos.ne))
    (A (keysOf p f T s).1) (@signatureLimit p.params) []
    (fun g L ↦ typedWin p (verifyOf p f) (keysOf p f T s).1 (g, L) = true)
    (fun g L hL h ↦ by
      simp only [typedWin, Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd h.1.1 (show ¬L.length ≤ @signatureLimit p.params by omega))
    fun g L hL ↦ ?_).symm
  have hv : @SigningTranscript.Valid p.params L := hL
  rw [List.nil_append]
  change _ ↔ wins (honest p s H) ((reqOf (@SignedMessage.message p.params g),
    @encSignature p.params (@SignedMessage.signature p.params g)), logOf p L)
  rw [wins_enc_iff hH]
  simp only [typedWin, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hv, h.2⟩, h.1⟩⟩

/-- **The embedded typed adversary at fixed functions**: in the quantum game against an action
whose direct ports answer `C`'s queries by `ans`, the embedded byte-level adversary wins with the
probability that the typed adversary wins the typed game at `f`, `T`. -/
theorem win_embed_byteAdversary {I : Type} {R : I → _root_.Quantum.QReg} (act : Action R) (C : Calls R Q)
    (ans : (t : ι) → Q.Range t) (hans : ∀ t, C.dec t (act (C.port t) (C.enc t)) = ans t)
    (hH : @HashesAgree p.params H f T) (s : Seed) (A : TypedAdversary p Q) :
    win act (honest p s H) (C.embed (byteAdversary p A)) =
      Pr{let z ← simulateQ (answerImpl ans)
          (phase (signOf p f T (keysOf p f T s).2) (A (keysOf p f T s).1))}[
        typedWin p (verifyOf p f) (keysOf p f T s).1 z = true] := by
  rw [win_embed act C hans, prEvent_byteAdversary hH]

/-- **The law of the embedded typed adversary at fixed functions**: on any set of outputs without
the cutoff's forgery, the encoded typed law on transcripts of at most `signatureLimit` requests. -/
theorem law_embed_byteAdversary {I : Type} {R : I → _root_.Quantum.QReg} (act : Action R)
    (C : Calls R Q) (ans : (t : ι) → Q.Range t)
    (hans : ∀ t, C.dec t (act (C.port t) (C.enc t)) = ans t) (hH : @HashesAgree p.params H f T)
    (s : Seed) (A : TypedAdversary p Q) (S : Set Output) (hS : ∀ log, (dummy, log) ∉ S) :
    law act (honest p s H) (C.embed (byteAdversary p A)) S =
      Pr{let z ← simulateQ (answerImpl ans)
          (phase (signOf p f T (keysOf p f T s).2) (A (keysOf p f T s).1))}[
        @SigningTranscript.Valid p.params z.2 ∧ encOutput z ∈ S] := by
  rw [law_embed_apply act C hans, prEvent_byteAdversary_law hH s ans A (· ∈ S) hS]

/-- **The typed law on valid transcripts in the quantum game**: a typed event on transcripts of
at most `signatureLimit` requests has the mass of its encoded image. -/
theorem law_embed_byteAdversary_image {I : Type} {R : I → _root_.Quantum.QReg} (act : Action R)
    (C : Calls R Q) (ans : (t : ι) → Q.Range t)
    (hans : ∀ t, C.dec t (act (C.port t) (C.enc t)) = ans t) (hH : @HashesAgree p.params H f T)
    (s : Seed) (A : TypedAdversary p Q)
    (E : @SignedMessage p.params × QueryLog (@SigningSpec p.params) → Prop) :
    law act (honest p s H) (C.embed (byteAdversary p A))
        {o | ∃ z, @SigningTranscript.Valid p.params z.2 ∧ E z ∧ encOutput z = o} =
      Pr{let z ← simulateQ (answerImpl ans)
          (phase (signOf p f T (keysOf p f T s).2) (A (keysOf p f T s).1))}[
        @SigningTranscript.Valid p.params z.2 ∧ E z] := by
  rw [law_embed_apply act C hans]
  exact prEvent_byteAdversary_typed hH s ans A E

/-! ## Without a cutoff -/

variable (p) in
/-- **The byte-level adversary of a typed one, without a signing cutoff.** -/
def byteAdversaryAll (A : TypedAdversary p Q) : ClassicalAdversary Q := fun pk ↦
  liftAll reqOf (Option.map (decSignature p)) (encForgery p) (A (@decPublicKey p.params pk))

/-- **The uncapped byte law is the encoded typed law**, for every event and every transcript. -/
theorem prEvent_byteAdversaryAll_law (hH : @HashesAgree p.params H f T) (s : Seed)
    (ans : (t : ι) → Q.Range t) (A : TypedAdversary p Q) (E : Output → Prop) :
    Pr{let o ← simulateQ (answerImpl ans)
        (classicalRun (honest p s H).sign (byteAdversaryAll p A (honest p s H).pk))}[E o] =
      Pr{let z ← simulateQ (answerImpl ans)
          (phase (signOf p f T (keysOf p f T s).2) (A (keysOf p f T s).1))}[E (encOutput z)] := by
  rw [byteAdversaryAll, decPublicKey_honest_pk hH]
  refine (prEvent_liftAll (answerImpl ans) (signOf p f T (keysOf p f T s).2) (honest p s H).sign
    (Option.map (@encSignature p.params)) (fun m ↦ by rw [honest_sign hH, decMessage_reqOf])
    (fun m ↦ decode_honest_sign hH s m)
    (fun log ↦ classicalRunFrom (W := unifSpec + Q) (honest p s H).sign log)
    (fun log a ↦ classicalRunFrom_pure _ log a)
    (fun log t k ↦ classicalRunFrom_query_bind_inl _ log t k)
    (fun log r k ↦ classicalRunFrom_query_bind_inr _ log r k)
    E (A (keysOf p f T s).1) [] (fun g L ↦ E (encOutput (g, L))) fun g L ↦ ?_).symm
  rw [List.nil_append]
  rfl

/-- The uncapped typed law, for every event, read from the byte law of its encoded image. -/
theorem prEvent_byteAdversaryAll_typed (hH : @HashesAgree p.params H f T) (s : Seed)
    (ans : (t : ι) → Q.Range t) (A : TypedAdversary p Q)
    (E : @SignedMessage p.params × QueryLog (@SigningSpec p.params) → Prop) :
    Pr{let o ← simulateQ (answerImpl ans)
        (classicalRun (honest p s H).sign (byteAdversaryAll p A (honest p s H).pk))}[
        ∃ z, E z ∧ encOutput z = o] =
      Pr{let z ← simulateQ (answerImpl ans)
          (phase (signOf p f T (keysOf p f T s).2) (A (keysOf p f T s).1))}[E z] := by
  rw [prEvent_byteAdversaryAll_law hH s ans A]
  refine prEvent_congr_of_support _ _ _ fun z _ ↦ ⟨fun ⟨z', hE, h⟩ ↦ ?_, fun h ↦ ⟨z, h, rfl⟩⟩
  obtain rfl := encOutput_injective h
  exact hE

/-- **The law of the uncapped embedded typed adversary at fixed functions**, on every set of
outputs: the encoded typed law. -/
theorem law_embed_byteAdversaryAll {I : Type} {R : I → _root_.Quantum.QReg} (act : Action R)
    (C : Calls R Q) (ans : (t : ι) → Q.Range t)
    (hans : ∀ t, C.dec t (act (C.port t) (C.enc t)) = ans t) (hH : @HashesAgree p.params H f T)
    (s : Seed) (A : TypedAdversary p Q) (S : Set Output) :
    law act (honest p s H) (C.embed (byteAdversaryAll p A)) S =
      Pr{let z ← simulateQ (answerImpl ans)
          (phase (signOf p f T (keysOf p f T s).2) (A (keysOf p f T s).1))}[encOutput z ∈ S] := by
  rw [law_embed_apply act C hans, prEvent_byteAdversaryAll_law hH s ans A (· ∈ S)]

/-- The law of the uncapped embedded typed adversary at fixed functions: every typed event has the
mass of its encoded image. -/
theorem law_embed_byteAdversaryAll_image {I : Type} {R : I → _root_.Quantum.QReg} (act : Action R)
    (C : Calls R Q) (ans : (t : ι) → Q.Range t)
    (hans : ∀ t, C.dec t (act (C.port t) (C.enc t)) = ans t) (hH : @HashesAgree p.params H f T)
    (s : Seed) (A : TypedAdversary p Q)
    (E : @SignedMessage p.params × QueryLog (@SigningSpec p.params) → Prop) :
    law act (honest p s H) (C.embed (byteAdversaryAll p A)) {o | ∃ z, E z ∧ encOutput z = o} =
      Pr{let z ← simulateQ (answerImpl ans)
          (phase (signOf p f T (keysOf p f T s).2) (A (keysOf p f T s).1))}[E z] := by
  rw [law_embed_apply act C hans]
  exact prEvent_byteAdversaryAll_typed hH s ans A E

/-- The budgets of the uncapped embedded typed adversary: those of the typed adversary, its
queries of `Q` as direct calls and its signing requests as requests. -/
theorem bounded_embed_byteAdversaryAll {I : Type} {R : I → _root_.Quantum.QReg} (C : Calls R Q)
    (A : TypedAdversary p Q) (cost scost : ((unifSpec + Q) + @SigningSpec p.params).Domain → ℕ)
    (hc : ∀ t, directCost (Sum.inl t : (ClassicalSpec Q).Domain) ≤ cost (.inl t))
    (hsc : ∀ m, 1 ≤ scost (.inr m)) {q n : ℕ} (h : ∀ pk, QueryCostAtMost (A pk) cost q)
    (hn : ∀ pk, QueryCostAtMost (A pk) scost n) :
    Bounded (C.embed (byteAdversaryAll p A)) q n :=
  bounded_embed C (fun _ ↦ liftAll_cost cost directCost hc (fun _ ↦ Nat.zero_le _) (h _))
    (fun _ ↦ liftAll_cost scost signCost (fun _ ↦ Nat.zero_le _) hsc (hn _))

/-- **The budgets of the embedded typed adversary**: a typed adversary that asks at most `q`
queries of `Q` on every path gives an embedded adversary with at most `q` direct calls and at most
`signatureLimit` signing requests. -/
theorem bounded_embed_byteAdversary {I : Type} {R : I → _root_.Quantum.QReg} (C : Calls R Q) (A : TypedAdversary p Q)
    (cost : ((unifSpec + Q) + @SigningSpec p.params).Domain → ℕ)
    (hc : ∀ t, directCost (Sum.inl t : (ClassicalSpec Q).Domain) ≤ cost (.inl t))
    {q : ℕ} (h : ∀ pk, QueryCostAtMost (A pk) cost q) :
    Bounded (C.embed (byteAdversary p A)) q (@signatureLimit p.params) :=
  bounded_embed C (byteAdversary_cost A cost directCost hc (fun _ ↦ rfl) h)
    (byteAdversary_signing A)

end leanSphincs.QuantumGame.RomClassical
