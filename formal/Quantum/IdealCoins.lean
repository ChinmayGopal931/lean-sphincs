module

public import Quantum.CoinConsistency

@[expose] public section

/-!
# The ideal answers of the honest calls from the coins

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The lazy replay of the
honest calls (`Quantum/CoinReplay.lean`) reads a cell it meets again off its history, so the
value of an honest call is a function of the coins through the whole history. The **ideal
answers** read every call off the coins at its own indices and nothing else: the index of a
round of a query is the query's address fields, the round and the occurrence of the input
(`coinIndexOf`, with `occurrenceOf` the counter of an encoding input, `0` otherwise), the state
after a round is the rate coin and the capacity coin leaving it (`idealStateAfter`), and a query
is read off the states of its rounds (`coinHashes`). The **ideal history** records, for every
honest query under the ideal answers in order, the three cells of each of its rounds with the
encodings of the replay (`idealRound`, `idealAbsorb`, `idealRecords`, `idealHistory`); the
coins are **clean** when the path of the honest calls under them is the ideal history (`Clean`).

* **The replay at a history holding the ideal records** of a round, an absorption, a query, a
  computation returns the ideal answer when the history's cells are distinct
  (`roundReplay_of_idealRound`, `absorbReplay_of_idealAbsorb`, `queryReplay_of_idealRecords`,
  `compReplay_of_idealRecords`): every cell the replay looks up is a cell of an ideal record,
  whose value the history returns.
* **The replay at the ideal history** of the honest calls returns, and every honest query
  under the ideal answers replays to its ideal answer (`queryReplay_idealHistory`,
  `compReplay_idealHistory`), when the ideal history's cells are distinct and the rounds of the
  honest queries are within the bound.

**Status.** Definitions and the correspondence; no security theorem is proved here. That clean
coins make the hardwired data of the coins' table the ideal data comes next.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The ideal answers -/

/-- **The occurrence of an input's coins**: the counter of an encoding input (type `7`, the four
bytes after `P ‖ ADRS ‖ M`, `2 n + 22 = 58` bytes into the input), `0` for any other input. -/
def occurrenceOf (input : HashInput) : Fin maxVisits :=
  if (slotFields input).type = 7 then
    ⟨(ofBytesBE 4 ((input.drop (2 * hashBytes + 22)).take 4)).toNat % maxVisits,
      Nat.mod_lt _ (by unfold maxVisits; omega)⟩
  else ⟨0, by unfold maxVisits; omega⟩

/-- The index of the coins of a round of an input's query. -/
def coinIndexOf (input : HashInput) (round : ℕ) (hround : round < maxRounds) : CoinSlot :=
  (slotFields input, ⟨round, hround⟩, occurrenceOf input)

/-- **The ideal state after a round**: the rate coin and the capacity coin leaving it. -/
def idealStateAfter (coins : Coins) (index : CoinSlot) : SpongeState :=
  (coins ⟨.rateKey, index⟩, coins ⟨.capacityKeyOut, index⟩)

/-- The ideal state after the round `round` of an input's query, the zero state beyond the
bound on the rounds. -/
def idealState (coins : Coins) (input : HashInput) (round : ℕ) : SpongeState :=
  if h : round < maxRounds then idealStateAfter coins (coinIndexOf input round h) else 0

/-- The ideal states after each of `count` rounds from the round `round`. -/
def idealStatesFrom (coins : Coins) (input : HashInput) (round count : ℕ) : List SpongeState :=
  (List.range count).map fun i ↦ idealState coins input (round + i)

/-- The ideal states after each of the first `count` rounds of an input's query. -/
def idealStates (coins : Coins) (input : HashInput) (count : ℕ) : List SpongeState :=
  idealStatesFrom coins input 0 count

theorem idealStatesFrom_zero (coins : Coins) (input : HashInput) (round : ℕ) :
    idealStatesFrom coins input round 0 = [] :=
  rfl

theorem idealStatesFrom_succ (coins : Coins) (input : HashInput) (round count : ℕ) :
    idealStatesFrom coins input round (count + 1) =
      idealState coins input round :: idealStatesFrom coins input (round + 1) count := by
  unfold idealStatesFrom
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  refine congrArg _ (List.map_congr_left fun i _ ↦ ?_)
  show idealState coins input (round + (i + 1)) = idealState coins input (round + 1 + i)
  rw [Nat.add_right_comm, Nat.add_assoc]

/-- **The ideal answers**: Keccak-256 read off the ideal state after the last round of its
input, SHAKE256 squeezed from the ideal states of the rounds of its read, as the replay reads
them (`queryReplay`). -/
def coinHashes (coins : Coins) : QueryImpl SchemeHashSpec Id
  | .inl input =>
    pure (rateOutput hashOutputBits (by decide)
      ((idealStates coins input (blocks padFirst input).length).getLastD 0).1)
  | .inr (input, read) =>
    pure (squeezeStates
      (idealStates coins input ((blocks shakePadFirst input).length + (read.blocks - 1)))
      (blocks shakePadFirst input).length read.bytes)

/-- The rounds of a query: the blocks of its input, and of its read. -/
def idealRoundCount : SchemeHashSpec.Domain → ℕ
  | .inl input => (blocks padFirst input).length
  | .inr (input, read) => (blocks shakePadFirst input).length + (read.blocks - 1)

/-! ## The ideal records -/

/-- **The ideal records of a round** from a state and a block at an index: the three cells of
the round of the replay with the coins at the index, with the encodings of the replay
(`roundReplay`): the capacity key in at the rate entering, the capacity key out at the rate the
inner permutation leaves, the rate key at the capacity reached. -/
def idealRound (π : Equiv.Perm SpongeState) (coins : Coins) (index : CoinSlot)
    (state : SpongeState) (block : RateBits) :
    List (Record CoinIndex SpongeKind.Cell SpongeKind.Val) :=
  [⟨⟨.capacityKeyIn, (index, state.1 + block)⟩, Equiv.addRight (-state.2),
      coins ⟨.capacityKeyIn, index⟩ + -state.2⟩,
    ⟨⟨.capacityKeyOut, (index,
        (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1)⟩,
      Equiv.addRight
        (-(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2),
      coins ⟨.capacityKeyOut, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2⟩,
    ⟨⟨.rateKey, (index,
        (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2 +
          (coins ⟨.capacityKeyOut, index⟩ +
            -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2))⟩,
      Equiv.addRight
        (-(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1),
      coins ⟨.rateKey, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1⟩]

/-- The ideal records of an absorption from a state and a round number. -/
def idealAbsorb (π : Equiv.Perm SpongeState) (coins : Coins) (input : HashInput) :
    SpongeState → ℕ → List RateBits → List (Record CoinIndex SpongeKind.Cell SpongeKind.Val)
  | _, _, [] => []
  | state, round, block :: rest =>
    if h : round < maxRounds then
      idealRound π coins (coinIndexOf input round h) state block ++
        idealAbsorb π coins input (idealStateAfter coins (coinIndexOf input round h)) (round + 1)
          rest
    else []

/-- The ideal records of a query: the records of its rounds from the zero state. -/
def idealRecords (π : Equiv.Perm SpongeState) (coins : Coins) :
    SchemeHashSpec.Domain → List (Record CoinIndex SpongeKind.Cell SpongeKind.Val)
  | .inl input => idealAbsorb π coins input 0 0 (blocks padFirst input)
  | .inr (input, read) =>
    idealAbsorb π coins input 0 0 (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0)

/-! ## The distinct honest queries -/

/-- **The first occurrences** of the elements of a list, in the order first met: the list with
every repeat of an earlier element removed. -/
def firstOccurrences {α : Type} [DecidableEq α] (l : List α) : List α :=
  l.reverse.dedup.reverse

section firstOccurrences

variable {α : Type} [DecidableEq α]

@[simp]
theorem mem_firstOccurrences {l : List α} {a : α} : a ∈ firstOccurrences l ↔ a ∈ l := by
  simp [firstOccurrences]

theorem nodup_firstOccurrences (l : List α) : (firstOccurrences l).Nodup :=
  List.nodup_reverse.2 (List.nodup_dedup _)

theorem firstOccurrences_sublist (l : List α) : List.Sublist (firstOccurrences l) l := by
  simpa [firstOccurrences] using (List.dedup_sublist l.reverse).reverse

@[simp]
theorem firstOccurrences_nil : firstOccurrences ([] : List α) = [] :=
  rfl

/-- An element met again leaves the first occurrences as they are. -/
theorem firstOccurrences_append_singleton_of_mem {l : List α} {a : α} (h : a ∈ l) :
    firstOccurrences (l ++ [a]) = firstOccurrences l := by
  simp [firstOccurrences, List.dedup_cons_of_mem (List.mem_reverse.2 h)]

/-- A new element is appended to the first occurrences. -/
theorem firstOccurrences_append_singleton_of_not_mem {l : List α} {a : α} (h : a ∉ l) :
    firstOccurrences (l ++ [a]) = firstOccurrences l ++ [a] := by
  simp [firstOccurrences, List.dedup_cons_of_notMem (mt List.mem_reverse.1 h)]

theorem firstOccurrences_eq_self {l : List α} (h : l.Nodup) : firstOccurrences l = l := by
  simp [firstOccurrences, List.dedup_eq_self.2 (List.nodup_reverse.2 h)]

/-- **The first occurrences of a prefix are a prefix of the first occurrences.** -/
theorem firstOccurrences_take_prefix (l : List α) (i : ℕ) :
    List.IsPrefix (firstOccurrences (l.take i)) (firstOccurrences l) := by
  induction l using List.reverseRecOn generalizing i with
  | nil => simp
  | append_singleton l a ih =>
    by_cases hi : i ≤ l.length
    · rw [List.take_append_of_le_length hi]
      refine (ih i).trans ?_
      by_cases ha : a ∈ l
      · rw [firstOccurrences_append_singleton_of_mem ha]
      · rw [firstOccurrences_append_singleton_of_not_mem ha]
        exact List.prefix_append _ _
    · rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega)]

/-- **Every prefix of the first occurrences is the first occurrences of a prefix.** -/
theorem exists_take_firstOccurrences (l : List α) (i : ℕ) :
    ∃ j ≤ l.length, (firstOccurrences l).take i = firstOccurrences (l.take j) := by
  induction l using List.reverseRecOn generalizing i with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | append_singleton l a ih =>
    by_cases ha : a ∈ l
    · rw [firstOccurrences_append_singleton_of_mem ha]
      obtain ⟨j, hj, h⟩ := ih i
      refine ⟨j, by rw [List.length_append]; omega, ?_⟩
      rw [h, List.take_append_of_le_length hj]
    · rw [firstOccurrences_append_singleton_of_not_mem ha]
      by_cases hi : i ≤ (firstOccurrences l).length
      · obtain ⟨j, hj, h⟩ := ih i
        refine ⟨j, by rw [List.length_append]; omega, ?_⟩
        rw [List.take_append_of_le_length hi, h, List.take_append_of_le_length hj]
      · refine ⟨l.length + 1, by rw [List.length_append, List.length_singleton], ?_⟩
        rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega),
          List.take_of_length_le (by rw [List.length_append, List.length_singleton]),
          firstOccurrences_append_singleton_of_not_mem ha]

/-- **The first occurrences commute with a map injective on the list.** -/
theorem firstOccurrences_map_of_injOn {β : Type} [DecidableEq β] (f : α → β) {l : List α}
    (hf : Set.InjOn f {a | a ∈ l}) : firstOccurrences (l.map f) = (firstOccurrences l).map f := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have hf' : Set.InjOn f {a | a ∈ l} := fun x hx y hy ↦
      hf (List.mem_append_left _ hx) (List.mem_append_left _ hy)
    have hiff : f a ∈ l.map f ↔ a ∈ l := by
      refine ⟨fun h ↦ ?_, List.mem_map_of_mem⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_map.1 h
      rw [← hf (List.mem_append_left _ hb) (List.mem_append_right _ (List.mem_singleton_self a))
        hfb]
      exact hb
    rw [List.map_append, List.map_singleton]
    by_cases ha : a ∈ l
    · rw [firstOccurrences_append_singleton_of_mem (hiff.2 ha),
        firstOccurrences_append_singleton_of_mem ha, ih hf']
    · rw [firstOccurrences_append_singleton_of_not_mem (mt hiff.1 ha),
        firstOccurrences_append_singleton_of_not_mem ha, ih hf', List.map_append,
        List.map_singleton]

/-- **The first position of an element of a list**: a position holding it before which it does
not occur. -/
theorem exists_first_getElem {l : List α} {a : α} (h : a ∈ l) :
    ∃ j, ∃ hj : j < l.length, l[j] = a ∧ a ∉ l.take j := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : b = a
    · exact ⟨0, by simp, by simp [hb], by simp⟩
    · obtain ⟨j, hj, hget, hnot⟩ := ih ((List.mem_cons.1 h).resolve_left (Ne.symm hb))
      refine ⟨j + 1, by simp only [List.length_cons]; omega, by simpa using hget, ?_⟩
      rw [List.take_succ_cons, List.mem_cons]
      rintro (h' | h')
      · exact hb h'.symm
      · exact hnot h'

end firstOccurrences

/-- **The honest queries**: the distinct queries of the honest calls under the ideal answers,
in the order first made. The honest calls repeat queries (the signer recomputes a lower tree's
nodes and chains at every landed index of the tree, and the layer messages above them), and the
replay reads a repeated query off its history without visiting a cell, so the path of the
honest calls visits the cells of each query once (design note §7, item 8). Irreducible: it is
used through its lemmas, and unfolding it while deciding a property of the list would evaluate
the honest calls. -/
@[irreducible] noncomputable def honestQueries (seed : MasterSeed) (coins : Coins) :
    List SchemeHashSpec.Domain :=
  firstOccurrences (queries (coinHashes coins) (honestCallsOf seed))

@[simp]
theorem mem_honestQueries {seed : MasterSeed} {coins : Coins} {t : SchemeHashSpec.Domain} :
    t ∈ honestQueries seed coins ↔ t ∈ queries (coinHashes coins) (honestCallsOf seed) := by
  rw [honestQueries]
  exact mem_firstOccurrences

theorem nodup_honestQueries (seed : MasterSeed) (coins : Coins) :
    (honestQueries seed coins).Nodup := by
  rw [honestQueries]
  exact nodup_firstOccurrences _

theorem honestQueries_sublist (seed : MasterSeed) (coins : Coins) :
    List.Sublist (honestQueries seed coins) (queries (coinHashes coins) (honestCallsOf seed)) := by
  rw [honestQueries]
  exact firstOccurrences_sublist _

/-- **The ideal history**: the records of every honest query under the ideal answers, each
distinct query once, in the order first made. -/
noncomputable def idealHistory (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) :
    CoinHistory :=
  (honestQueries seed coins).flatMap (idealRecords π coins)

/-- **Clean coins**: the path of the honest calls under the coins is the ideal history. -/
def Clean (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) : Prop :=
  (honestRule π seed).explore (coinAnswer coins) maxVisits = idealHistory π seed coins

/-! ## The replay at a history holding the ideal records -/

section replay

variable (π : Equiv.Perm SpongeState) (coins : Coins) {history : CoinHistory}
  (hnodup : (History.cells history).Nodup)
include hnodup

/-- **The replay of a round at a history holding its ideal records** returns the ideal state
after it. -/
theorem roundReplay_of_idealRound (index : CoinSlot) (fields : TweakFields) {round : ℕ}
    (hround : round < maxRounds) (state : SpongeState) (block : RateBits)
    (hmem : ∀ record ∈ idealRound π coins index state block, record ∈ history) :
    roundReplay π history fields round state block = .ok (idealStateAfter coins index) := by
  have h₁ : History.lookup history ⟨.capacityKeyIn, state.1 + block⟩ =
      some (coins ⟨.capacityKeyIn, index⟩ + -state.2) :=
    History.lookup_of_mem history hnodup
      (hmem _ (by unfold idealRound; exact List.mem_cons_self ..))
  have h₂ : History.lookup history ⟨.capacityKeyOut,
      (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1⟩ =
      some (coins ⟨.capacityKeyOut, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2) :=
    History.lookup_of_mem history hnodup
      (hmem _ (by unfold idealRound; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h₃ : History.lookup history ⟨.rateKey,
      (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2 +
        (coins ⟨.capacityKeyOut, index⟩ +
          -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2)⟩ =
      some (coins ⟨.rateKey, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1) :=
    History.lookup_of_mem history hnodup
      (hmem _ (by
        unfold idealRound
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  unfold roundReplay
  rw [dite_eq_left hround, h₁]
  dsimp only
  rw [h₂]
  dsimp only
  rw [h₃]
  dsimp only
  unfold idealStateAfter
  congr 1
  ext1 <;> simp only <;> abel

/-- **The replay of an absorption at a history holding its ideal records** returns the ideal
states of its rounds. -/
theorem absorbReplay_of_idealAbsorb (input : HashInput) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits),
      round + blocks.length ≤ maxRounds →
      (∀ record ∈ idealAbsorb π coins input state round blocks, record ∈ history) →
      absorbReplay π history (slotFields input) state round blocks =
        .ok (idealStatesFrom coins input round blocks.length)
  | _, _, [], _, _ => rfl
  | state, round, block :: rest, hle, hmem => by
    have hround : round < maxRounds := by
      rw [List.length_cons] at hle
      omega
    rw [idealAbsorb, dite_eq_left hround] at hmem
    have hok := roundReplay_of_idealRound π coins hnodup (coinIndexOf input round hround)
      (slotFields input) hround state block fun record h ↦
        hmem record (List.mem_append_left _ h)
    have hrest := absorbReplay_of_idealAbsorb input
      (idealStateAfter coins (coinIndexOf input round hround)) (round + 1) rest
      (by rw [List.length_cons] at hle; omega) fun record h ↦
        hmem record (List.mem_append_right _ h)
    simp only [absorbReplay, hok, Except.ok_bind', hrest, List.length_cons,
      idealStatesFrom_succ]
    rw [idealState, dite_eq_left hround]
    rfl

/-- **The replay of a query at a history holding its ideal records** returns its ideal
answer. -/
theorem queryReplay_of_idealRecords (t : SchemeHashSpec.Domain)
    (hrounds : idealRoundCount t ≤ maxRounds)
    (hmem : ∀ record ∈ idealRecords π coins t, record ∈ history) :
    queryReplay π history t = .ok (coinHashes coins t).run := by
  cases t with
  | inl input =>
    have h := absorbReplay_of_idealAbsorb π coins hnodup input 0 0 (blocks padFirst input)
      (by rw [Nat.zero_add]; exact hrounds) hmem
    simp only [queryReplay, h, Except.ok_bind']
    rfl
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    have h := absorbReplay_of_idealAbsorb π coins hnodup input 0 0
      (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0)
      (by rw [Nat.zero_add, List.length_append, List.length_replicate]; exact hrounds) hmem
    simp only [queryReplay, h, Except.ok_bind', List.length_append, List.length_replicate]
    rfl

/-- **The replay of a computation at a history holding the ideal records of its queries**
under the ideal answers returns the computation's value under the ideal answers. -/
theorem compReplay_of_idealRecords {α : Type} (computation : OracleComp SchemeHashSpec α)
    (h : ∀ t ∈ queries (coinHashes coins) computation,
      idealRoundCount t ≤ maxRounds ∧ ∀ record ∈ idealRecords π coins t, record ∈ history) :
    compReplay π history computation = .ok (simulateQ (coinHashes coins) computation).run := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
    rw [compReplay_pure, simulateQ_pure]
    rfl
  | query_bind t next ih =>
    rw [queries_query_bind] at h
    rw [compReplay_query_bind,
      queryReplay_of_idealRecords π coins hnodup t (h t List.mem_cons_self).1
        (h t List.mem_cons_self).2, Except.ok_bind', simulateQ_bind, simulateQ_spec_query]
    exact ih _ fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')

end replay

/-! ## The replay at the ideal history -/

section ideal

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
  (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
  (hrounds : ∀ t ∈ queries (coinHashes coins) (honestCallsOf seed), idealRoundCount t ≤ maxRounds)
include hnodup hrounds

/-- The ideal records of an honest query under the ideal answers are in the ideal history. -/
theorem mem_idealHistory_of_mem_idealRecords {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed))
    {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (h : record ∈ idealRecords π coins t) : record ∈ idealHistory π seed coins :=
  List.mem_flatMap.2 ⟨t, mem_honestQueries.2 ht, h⟩

/-- **Every honest query under the ideal answers replays at the ideal history to its ideal
answer.** -/
theorem queryReplay_idealHistory {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) :
    queryReplay π (idealHistory π seed coins) t = .ok (coinHashes coins t).run :=
  queryReplay_of_idealRecords π coins hnodup t (hrounds t ht) fun _ h ↦
    mem_idealHistory_of_mem_idealRecords π seed coins hnodup hrounds ht h

/-- **The replay of the honest calls at the ideal history returns.** -/
theorem compReplay_idealHistory :
    compReplay π (idealHistory π seed coins) (honestCallsOf seed) = .ok () :=
  compReplay_of_idealRecords π coins hnodup (honestCallsOf seed) fun t ht ↦
    ⟨hrounds t ht, fun _ h ↦ mem_idealHistory_of_mem_idealRecords π seed coins hnodup hrounds ht h⟩

end ideal

end leanSphincs.Quantum

end
