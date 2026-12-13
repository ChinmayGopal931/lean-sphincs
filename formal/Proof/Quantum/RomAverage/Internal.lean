module

public import Proof.Quantum.RomAverage.Honest

@[expose] public section

/-!
# Internalizing the long hash inputs

`internalize eH eX adv pk` runs the adversary with its own lazy table for long Keccak-256 and SHAKE256
inputs, sampled from its coins, and asks every short input `x` at `address x` of the two short ports
(`ShortSpec`), decoding the answer with `eH`, resp. `eX`; private draws and signing requests are passed
through in order. Against the split oracles (short answers `keccakAt eH H`, `shakeAt eX X`) the original
adversary with its signing oracle runs as the internalized adversary whose short ports are answered by
the tables (`answerImpl`), with the same output, signing log and long-input table (`swap_run`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum.RomAverage

open QuantumBridge Rpm
open Security.Short (IsShort)

variable [Params]

/-- The two short ports: Keccak-256 and SHAKE256 at an address. -/
abbrev ShortSpec :=
  (Address →ₒ _root_.Quantum.Qrom.DigestResponse) + (Address →ₒ _root_.Quantum.Qrom.ExpansionResponse)

/-- Coins and the two short ports. -/
abbrev W := unifSpec + ShortSpec

/-- The signing log. -/
abbrev Log := QueryLog SigningSpec

/-- A private draw of the internalized adversary. -/
noncomputable def coins : QueryImpl unifSpec (OracleComp (W + SigningSpec)) :=
  fun n => liftM ((W + SigningSpec).query (.inl (.inl n)))

/-- A private computation of the internalized adversary, from its coins. -/
noncomputable def priv {γ : Type} (p : ProbComp γ) : OracleComp (W + SigningSpec) γ :=
  simulateQ coins p

variable (eH : _root_.Quantum.Qrom.DigestResponse ≃ HashOutput)
  (eX : _root_.Quantum.Qrom.ExpansionResponse ≃ ShakeOutput)

/-- The internalized queries: coins and signing passed through, short hash inputs to the short
ports, long hash inputs to the adversary's own lazy table. -/
noncomputable def internalImpl :
    QueryImpl (HashWorld + SigningSpec) (StateT Cache (OracleComp (W + SigningSpec)))
  | .inl (.inl n) => liftM ((W + SigningSpec).query (.inl (.inl n)))
  | .inl (.inr (.inl x)) =>
      if IsShort x then
        (eH ·) <$> (liftM ((W + SigningSpec).query (.inl (.inr (.inl (address x))))) :
          StateT Cache (OracleComp (W + SigningSpec)) _root_.Quantum.Qrom.DigestResponse)
      else StateT.mk fun c => priv ((randomOracle (spec := HashesSpec) (.inl x)).run c)
  | .inl (.inr (.inr x)) =>
      if IsShort x then
        (eX ·) <$> (liftM ((W + SigningSpec).query (.inl (.inr (.inr (address x))))) :
          StateT Cache (OracleComp (W + SigningSpec)) _root_.Quantum.Qrom.ExpansionResponse)
      else StateT.mk fun c => priv ((randomOracle (spec := HashesSpec) (.inr x)).run c)
  | .inr m => liftM ((W + SigningSpec).query (.inr m))

/-- The internalized adversary: every hash query it asks is short, at an address. -/
noncomputable def internalize (adv : Game.Adversary) (pk : PublicKey) :
    OracleComp (W + SigningSpec) SignedMessage :=
  (simulateQ (internalImpl eH eX) (adv.main pk)).run' ∅

/-- Coins forwarded, the short ports answered by the tables. -/
noncomputable def answerImpl (H : Address → _root_.Quantum.Qrom.DigestResponse)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) : QueryImpl W ProbComp
  | .inl n => liftM (unifSpec.query n)
  | .inr (.inl a) => pure (H a)
  | .inr (.inr a) => pure (X a)

/-- Signing requests answered by a fixed function. -/
def signAnswer (sgn : Message → Option Signature) : QueryImpl SigningSpec (OracleComp W) :=
  fun m => pure (sgn m)

/-- Signing requests answered by a fixed function and logged; coins and short ports passed on. -/
noncomputable def signImpl (sgn : Message → Option Signature) :
    QueryImpl (W + SigningSpec) (WriterT Log (OracleComp W)) :=
  QueryImpl.ofLift W (WriterT Log (OracleComp W)) + (signAnswer sgn).withLogging

/-- The original adversary's queries in the game: hash and coin queries passed on, signing by the
signer, logged. -/
noncomputable def gameImpl (sk : Seeded.SecretKey) :
    QueryImpl (HashWorld + SigningSpec) (WriterT Log (OracleComp HashWorld)) :=
  QueryImpl.ofLift HashWorld (WriterT Log (OracleComp HashWorld)) + Game.signingOracle sk

section Runs

variable (H : Address → _root_.Quantum.Qrom.DigestResponse)
  (X : Address → _root_.Quantum.Qrom.ExpansionResponse) (sk : Seeded.SecretKey)

/-- The original run against the split oracles. -/
noncomputable def leftRun {β : Type} (A : OracleComp (HashWorld + SigningSpec) β) (c : Cache) :
    ProbComp ((β × Log) × Cache) :=
  (simulateQ (splitImpl (keccakAt eH H) (shakeAt eX X)) ((simulateQ (gameImpl sk) A).run)).run c

/-- The signer at the fixed functions. -/
noncomputable def signAt (m : Message) : Option Signature :=
  @Seeded.sign _ Id _ (idHash (keccakAt eH H)) (idShake (shakeAt eX X)) sk m

/-- The internalized run with the short ports answered by the tables. -/
noncomputable def rightRun {β : Type} (A : OracleComp (HashWorld + SigningSpec) β) (c : Cache) :
    ProbComp ((β × Cache) × Log) :=
  simulateQ (answerImpl H X)
    ((simulateQ (signImpl (signAt eH eX H X sk)) ((simulateQ (internalImpl eH eX) A).run c)).run)

theorem signImpl_coins_run (sgn : Message → Option Signature) (n : ℕ) :
    (simulateQ (signImpl sgn) (coins n)).run =
      (fun u => (u, ∅)) <$> (liftM (W.query (.inl n)) : OracleComp W (Fin (n + 1))) := by
  simp only [coins, simulateQ_spec_query]
  rfl

theorem priv_run {γ : Type} (p : ProbComp γ) (sgn : Message → Option Signature) :
    simulateQ (answerImpl H X) ((simulateQ (signImpl sgn) (priv p)).run) =
      (fun a => (a, ∅)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [priv]
  | query_bind n k ih =>
      simp only [priv, simulateQ_bind, simulateQ_spec_query] at ih ⊢
      rw [WriterT.run_bind', signImpl_coins_run, simulateQ_bind, simulateQ_map, simulateQ_spec_query]
      simp only [bind_map_left, simulateQ_map, ih, map_bind, Functor.map_map]
      rfl

theorem leftRun_bind {β : Type} (t : (HashWorld + SigningSpec).Domain)
    (k : (HashWorld + SigningSpec).Range t → OracleComp (HashWorld + SigningSpec) β) (c : Cache) :
    leftRun eH eX H X sk (liftM ((HashWorld + SigningSpec).query t) >>= k) c =
      (simulateQ (splitImpl (keccakAt eH H) (shakeAt eX X)) ((gameImpl sk t).run)).run c >>= fun r =>
        (fun s => ((s.1.1, r.1.2 ++ s.1.2), s.2)) <$> leftRun eH eX H X sk (k r.1.1) r.2 := by
  simp only [leftRun, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', simulateQ_map,
    StateT.run_bind, StateT.run_map]
  rfl

theorem rightRun_bind {β : Type} (t : (HashWorld + SigningSpec).Domain)
    (k : (HashWorld + SigningSpec).Range t → OracleComp (HashWorld + SigningSpec) β) (c : Cache) :
    rightRun eH eX H X sk (liftM ((HashWorld + SigningSpec).query t) >>= k) c =
      simulateQ (answerImpl H X) ((simulateQ (signImpl (signAt eH eX H X sk))
          ((internalImpl eH eX t).run c)).run) >>= fun r =>
        (fun s => (s.1, r.2 ++ s.2)) <$> rightRun eH eX H X sk (k r.1.1) r.1.2 := by
  simp only [rightRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
    simulateQ_map]
  rfl

theorem gameImpl_draw_run (n : ℕ) :
    (gameImpl sk (.inl (.inl n))).run =
      (fun u => (u, ∅)) <$> (liftM (HashWorld.query (.inl n)) : OracleComp HashWorld (Fin (n + 1))) :=
  rfl

theorem gameImpl_hash_run (t : HashesSpec.Domain) :
    (gameImpl sk (.inl (.inr t))).run =
      (fun u => (u, ∅)) <$> (liftM (HashWorld.query (.inr t)) :
        OracleComp HashWorld (HashesSpec.Range t)) :=
  rfl

theorem internalImpl_draw_run (n : ℕ) (c : Cache) :
    (internalImpl eH eX (.inl (.inl n))).run c =
      ((liftM ((W + SigningSpec).query (.inl (.inl n))) :
        OracleComp (W + SigningSpec) (Fin (n + 1))) >>= fun u => pure (u, c)) :=
  rfl

theorem internalImpl_sign_run (m : Message) (c : Cache) :
    (internalImpl eH eX (.inr m)).run c =
      ((liftM ((W + SigningSpec).query (.inr m)) :
        OracleComp (W + SigningSpec) (Option Signature)) >>= fun u => pure (u, c)) :=
  rfl

theorem signImpl_query_run (sgn : Message → Option Signature) (t : W.Domain) :
    (simulateQ (signImpl sgn) (liftM ((W + SigningSpec).query (.inl t)) :
        OracleComp (W + SigningSpec) (W.Range t))).run =
      (fun u => (u, ∅)) <$> (liftM (W.query t) : OracleComp W (W.Range t)) := by
  rw [simulateQ_spec_query]
  rfl

theorem internalImpl_keccak_short_run {x : HashInput} (hx : IsShort x) (c : Cache) :
    (internalImpl eH eX (.inl (.inr (.inl x)))).run c =
      ((liftM ((W + SigningSpec).query (.inl (.inr (.inl (address x))))) :
        OracleComp (W + SigningSpec) _root_.Quantum.Qrom.DigestResponse) >>= fun u => pure (eH u, c)) := by
  simp only [internalImpl, hx, ↓reduceIte]
  rfl

theorem internalImpl_shake_short_run {x : HashInput} (hx : IsShort x) (c : Cache) :
    (internalImpl eH eX (.inl (.inr (.inr x)))).run c =
      ((liftM ((W + SigningSpec).query (.inl (.inr (.inr (address x))))) :
        OracleComp (W + SigningSpec) _root_.Quantum.Qrom.ExpansionResponse) >>= fun u =>
          pure (eX u, c)) := by
  simp only [internalImpl, hx, ↓reduceIte]
  rfl

theorem internalImpl_keccak_long_run {x : HashInput} (hx : ¬IsShort x) (c : Cache) :
    (internalImpl eH eX (.inl (.inr (.inl x)))).run c =
      priv ((randomOracle (spec := HashesSpec) (.inl x)).run c) := by
  simp only [internalImpl, hx, ↓reduceIte]
  rfl

theorem internalImpl_shake_long_run {x : HashInput} (hx : ¬IsShort x) (c : Cache) :
    (internalImpl eH eX (.inl (.inr (.inr x)))).run c =
      priv ((randomOracle (spec := HashesSpec) (.inr x)).run c) := by
  simp only [internalImpl, hx, ↓reduceIte]
  rfl

theorem writer_liftM_run {M : Type → Type} [Monad M] {α : Type} (x : M α) :
    (liftM x : WriterT Log M α).run = (fun a => (a, ∅)) <$> x := rfl

theorem writer_tell_run {M : Type → Type} [Monad M] (w : Log) :
    (tell w : WriterT Log M Unit).run = pure ((), w) := rfl

/-- One query: the two runs take the same step. -/
theorem step (t : (HashWorld + SigningSpec).Domain) (c : Cache) :
    simulateQ (answerImpl H X) ((simulateQ (signImpl (signAt eH eX H X sk))
        ((internalImpl eH eX t).run c)).run) =
      (fun r => ((r.1.1, r.2), r.1.2)) <$>
        (simulateQ (splitImpl (keccakAt eH H) (shakeAt eX X)) ((gameImpl sk t).run)).run c := by
  rcases t with (n | (x | x)) | m
  · rw [internalImpl_draw_run, gameImpl_draw_run, simulateQ_bind, WriterT.run_bind',
      signImpl_query_run]
    simp only [simulateQ_map, simulateQ_spec_query, simulateQ_bind, simulateQ_pure, StateT.run_map,
      bind_map_left, Functor.map_map, WriterT.run_pure', map_pure]
    rfl
  · by_cases hx : IsShort x
    · rw [internalImpl_keccak_short_run eH eX hx, gameImpl_hash_run, simulateQ_bind,
        WriterT.run_bind', signImpl_query_run]
      simp only [simulateQ_map, simulateQ_spec_query, simulateQ_bind, simulateQ_pure, StateT.run_map,
        bind_map_left, Functor.map_map, WriterT.run_pure', map_pure]
      simp only [splitImpl, QueryImpl.add_apply_inr, hashSplit, hx, ↓reduceIte, StateT.run_pure,
        map_pure, answerImpl, pure_bind]
      rfl
    · rw [internalImpl_keccak_long_run eH eX hx, priv_run, gameImpl_hash_run]
      simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map]
      simp only [splitImpl, QueryImpl.add_apply_inr, hashSplit, hx, ↓reduceIte]
      rfl
  · by_cases hx : IsShort x
    · rw [internalImpl_shake_short_run eH eX hx, gameImpl_hash_run, simulateQ_bind,
        WriterT.run_bind', signImpl_query_run]
      simp only [simulateQ_map, simulateQ_spec_query, simulateQ_bind, simulateQ_pure, StateT.run_map,
        bind_map_left, Functor.map_map, WriterT.run_pure', map_pure]
      simp only [splitImpl, QueryImpl.add_apply_inr, hashSplit, hx, ↓reduceIte, StateT.run_pure,
        map_pure, answerImpl, pure_bind]
      rfl
    · rw [internalImpl_shake_long_run eH eX hx, priv_run, gameImpl_hash_run]
      simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map]
      simp only [splitImpl, QueryImpl.add_apply_inr, hashSplit, hx, ↓reduceIte]
      rfl
  · rw [internalImpl_sign_run, simulateQ_bind, WriterT.run_bind']
    simp only [simulateQ_spec_query, simulateQ_bind, simulateQ_pure, WriterT.run_pure', map_pure]
    simp only [signImpl, QueryImpl.add_apply_inr, QueryImpl.withLogging_apply, signAnswer,
      gameImpl, Game.signingOracle, WriterT.run_bind', WriterT.run_pure', writer_liftM_run,
      writer_tell_run, bind_map_left, map_pure, pure_bind, simulateQ_pure]
    rw [simulateQ_bind, StateT.run_bind, sign_split]
    simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
    rfl

/-- **The internalized run.** Against the split oracles, the adversary with the signer runs as the
internalized adversary with its short ports answered by the tables: same output, signing log and table of
long answers. -/
theorem swap_run {β : Type} (A : OracleComp (HashWorld + SigningSpec) β) (c : Cache) :
    (fun r => ((r.1.1, r.2), r.1.2)) <$> leftRun eH eX H X sk A c = rightRun eH eX H X sk A c := by
  induction A using OracleComp.inductionOn generalizing c with
  | pure b =>
      simp only [leftRun, rightRun, simulateQ_pure, WriterT.run_pure', StateT.run_pure, map_pure]
  | query_bind t k ih =>
      rw [leftRun_bind, rightRun_bind, step, map_bind, bind_map_left]
      refine bind_congr fun r => ?_
      rw [← ih r.1.1 r.2, Functor.map_map, Functor.map_map]

end Runs

end leanSphincs.Quantum.RomAverage
