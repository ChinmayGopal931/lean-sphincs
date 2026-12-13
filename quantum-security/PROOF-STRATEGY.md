# leanSPHINCS against quantum attackers: the proof strategy in detail

This is the middle layer between `OVERVIEW.md` (read it first) and `qrpm-design.md`. The overview
says what the proof does; this file says how, in enough detail that the vocabulary of the Lean
development (coins, slots, fibres, labels, sources, heads, sectors, …) makes sense. It assumes
basic quantum computing, probability and Zhandry's compressed oracle. Lean names are given in
parentheses so that the reader can find the code; §9 is a glossary.

Numbers are given for `λ = 144` (the hash length on this branch, §0 of the overview) and say so.
Where a quantity is "about `2^-something`", it is a bound the development proves or expects, not
an estimate of a real attack.

**Status.** As in the overview: no theorem bounds a forging probability yet. This file describes
the route as designed and as far as it is written; §8 says what is missing.

## 1. The word "key", and other words with two meanings

The Lean development inherited its names from the sponge decomposition paper, which clashes with
the scheme's own vocabulary. Three words need care:

* **Key.** In the quantum modules, a *key* is almost always an entry of one of the three random
  tables of the decomposition (§2): "the key at a cell" is the table's value there, and
  `SpongeKeys`, `KeyTriple`, `keys` are the three tables together. The scheme's keys (the public
  key, the secret key, one-time keys, FORS keys) are named with their kind. The two pruning
  profiles are not keys in either sense, even though Lean's parameter instances are called
  `standardUsersKey` and `automatedUsersKey`.
* **Slot.** Three things are called slots: a *coin slot* is the index of a coin (§5.1); the
  *derivation slots* and *κ-slots* are fresh uniform values a reparametrization moves hidden
  values into (§4); a *structural slot* is a place in the scheme's value graph, such as a chain
  position or a tree node, used by the disclosure schedule.
* **Position.** A *hidden position* is the capacity at which a round of a seed derivation reads
  the table `h` (§4.1). A *position* in the coin labels is a place in the value graph (a chain
  value, a tree node), as in "the coins of a position".

## 2. The decomposition: rates, capacities, cells, rounds

The sponge state is a pair `(x, z)`: the **rate** `x` (1088 bits) and the **capacity** `z` (512
bits). Alagic, Carolan, Majenz and Tokat (2025) show that a uniformly random permutation of the
state is distributed as

```
φ = ω_h ∘ σ_k' ∘ π' ∘ σ_k,    σ_k (x, z) = (x, z + k(x)),    ω_h (x, z) = (x + h(z), z),
```

with `π'` a uniform permutation (the **inner permutation**) and three independent uniform tables:

| paper | Lean | from → to | read at |
|---|---|---|---|
| `k` | `capacityKeyIn` | rate → capacity | the rate entering `π'` |
| `k'` | `capacityKeyOut` | rate → capacity | the rate `x'` leaving `π'` |
| `h` | `rateKey` | capacity → rate | the capacity `z' + k'(x')` reached |

A **cell** is one entry of one table: a table together with an index (a rate for `k` and `k'`, a
capacity for `h`). One evaluation of `φ` is one **round** and reads exactly three cells, one of
each kind. A hash call is a sequence of rounds: one per absorbed block, then one per further
block squeezed (**squeeze rounds**, which absorb nothing; only SHAKE256 calls of more than one
output block have them).

Two cells of a call are special:

* the **head block** of a call is its first block. Round `0` starts from the zero state, so the
  `k` cell of round `0` has the first block itself as its index; whoever knows the first block
  knows that cell.
* the `h` cell of the last round is added to the output rate. If that cell's value is uniform and
  unseen, so is the hash value.

A uniform `π` and the decomposed `φ` are equal in distribution, so nothing is lost in this step
(`Quantum/Decomposition.lean`). From here on the attacker's quantum queries are queries to the
three tables and to `π'`; each table is run as a compressed oracle, whose **database** records
the cells the attacker has touched.

## 3. The game hop that costs: G3 against G4

### 3.1 The two runtimes

A **runtime** is how oracle calls act on the joint register of the attacker, the databases and
the challenger's memory. The development compares two:

* **The table runtime** (`tableRuntime`, G3) **hardwires** a fixed set of cells from the start:
  their values are set to the honest table's, and the attacker's queries at those cells see them.
  With the cells of every honest round hardwired (the **honest log**, `honestLog`), the honest
  side never needs the oracle, and this game is equal in distribution to the real one.
* **The programmed runtime** (`programmedRuntime`, G4) hardwires nothing at the start. The
  challenger issues **program calls** (`program` ports) that hardwire a cell when a signature
  makes its input public (the **disclosure schedule**, design note §3.4): the chain values up
  to the revealed position, the opened FORS leaves and their paths, the tree nodes on the
  hypertree paths, every WOTS+C encoding trial of a disclosed message.

Both runtimes also have **read ports**: a classical read of one cell by the challenger (the
signer's searches, the verifier). A read of a cell that is not hardwired is a projective
measurement of that cell of the database; it disturbs the attacker's state, which is what
`C_floor` pays for.

A cell hardwired in G3 but not yet in G4 is **hidden**. The two games differ only at calls
whose input touches a hidden cell.

### 3.2 The square-root hybrid

Write `P_table` and `P_programmed` for the probabilities that the game outputs "forgery" (Lean
calls an output distribution observed on the verdict a **law**: `tableLaw`, `programmedLaw`,
`gameLaw`). For one adversary call, the **hidden mass** of its input (`hiddenMass`) is the
squared norm of the part of the state whose query input lies at a hidden cell. The Kraus weight of
the difference between the two runtimes at that call is at most 4 times the hidden mass, and
program calls do not differ at all (`Quantum/HiddenHybrid.lean`). VCVio's square-root hybrid
then gives, for one fixed table,

```
√P_table ≤ √P_programmed + Σ_j √(4 · μ_j),
```

with `μ_j` the hidden mass of the `j`-th call, measured in the *programmed* runtime. The number
of calls `N` is the attacker's queries times `6` (one permutation call is simulated by six table
calls), plus the signer's and the program calls per signature, plus the verifier's reads
(`isTotalQueryBound_hardwiredGame`). Summing over all honest tables (Minkowski) and over the calls
(Cauchy–Schwarz) gives the game-level form
`√(Σ_θ P_table) ≤ √(Σ_θ P_programmed) + 2 √(N · Σ_θ Σ_j μ_j)` (`Quantum/GameHybrid.lean`). The
term `Σ_j` is "the per-call hybrid": each call pays its own square root.

Everything that follows is about one question: **why is the hidden mass small on average?** The
hidden cells are cells of honest rounds, whose values the attacker has not been shown. If the
attacker's state after `j` calls depended only on public data, the probability that its query
names a hidden cell would be the probability of guessing that cell, which is tiny. The work is
to make "depends only on public data" true, for hidden values that are not independent of one
another (a tree node is a hash of its children) and that are disclosed one signature at a time.

### 3.3 The view lemma, static and adaptive

The tool is a **view lemma**, in two forms.

* **Static** (`Quantum/HiddenView.lean`): split the randomness into a **public part** and a
  **hidden coordinate**, uniform and independent of the public part. If the challenger's whole
  run is a function of the public part on a **good set** of tables, then the average hidden mass
  at cells determined by the hidden coordinate is at most `1 / |hidden values|` per call, plus
  the fraction of tables outside the good set (the **bad fraction**).
* **Adaptive** (`Quantum/AdaptiveView.lean`): the hidden values are a family of independent
  uniform coordinates, and the run discloses some of them as it goes. The register carries a
  classical **label**: the coordinates disclosed so far. The run is **lazily sampled** if, at
  every call, the state restricted to a label depends on the hidden values only through the
  coordinates of that label. Then if every state counted as "at a hidden cell" names a
  **source**, an undisclosed coordinate whose value lies in a small set `F` of **candidates**
  that does not depend on that coordinate, the masses summed over the hidden values are at most
  `Σ |F| / |Value|` times the trace. The ratio `|F| / |Value|` is the **rate** a source is
  charged at.

The static form handles the two secrets that are never disclosed (the seed and `SK.prf`, §4).
The adaptive form handles everything a signature may later disclose (§5).

The split into public part and hidden coordinate is always made by a **reparametrization**: a
bijection of the tables, usually built from **exchanges** (`exchangeOne`, `exchangeMany`): swap
a table entry with a fresh uniform value drawn beside the table and ignored by the game. Since
an exchange is a bijection, the distribution does not change, and afterwards the entry that was
"the honest secret" is a fresh coordinate.

## 4. The secrets that are never disclosed: the seed and `SK.prf`

### 4.1 The seed stage

Every secret value of the scheme comes from the 256-bit seed through a **seed derivation**: one
SHAKE256 call per object (the key derivation, the surrogates, the chain starts of a one-time key,
the secrets of a FORS tree), absorbing one block that holds the seed and squeezing the bytes
needed. Its output blocks are read off `h` at capacities that depend on the seed: these are the
derivation's **hidden positions** (`hiddenPosition`).

The **seed stage** (`Quantum/SeedStage.lean`) exchanges the `h` entries at all hidden positions
with fresh uniform **derivation slots**, squeeze round by squeeze round. Afterwards every
derived secret is a slot, part of the public part (`PublicTable`: the three tables, the inner
permutation and the slots), and the seed is a hidden coordinate on its own (`seedReparam`). The
**good set** (`GoodSeedStage`) asks that the hidden positions of all derivations and rounds be
pairwise distinct; on it, every hash call that never reads `h` at a hidden position has the same
value before and after the stage.

Only the **reachable** derivations are hidden (`Reachable`): the key derivation, the surrogates,
the one-time keys at the kept leaves, the FORS trees of the landed indices. That is about `2^25`
derivations instead of the `2^70` the address type allows. Hiding all of them would put about
`2^81` hidden positions in the way of every other call (design note §7 item 5).

**Counting the bad tables: the lazy replay.** The honest Keccak-256 calls must avoid the hidden
positions, but their inputs depend on earlier answers, so they cannot be fixed in advance.
`Quantum/ComputationFraction.lean` counts the bad tables by exploring the permutation
adaptively: first the chains of the seed derivations, then the rounds of the honest computation,
each step the **first fresh round** not explored yet (`firstFresh`). Two permutations that agree
on what has been explored make the same next step (`firstFresh_eq_of_agree`), so a bad table is a
**hit**: a fresh step whose output lands on a bad capacity. A fresh output is close to uniform,
so each step hits with probability about `|bad set| / 2^512`, and the total is about
`n² / 2^511` for `n` steps. With the bound `R` on the honest rounds (§6), this is the
`2^178 / 2^511`-type term at `λ = 144`.

### 4.2 Hiding `SK.prf`, and the first kind of fibre

`SK.prf` enters only the randomizer hashes `PRF_msg(SK.prf, P, M')`, one per signed message,
and the messages are the attacker's choice. The `SK.prf` stage (`Quantum/PrfStage.lean`) splits
`SK.prf` out of the key derivation's slot and also hides the `k` entries at every cell starting
with `SK.prf`, exchanging them with fresh **κ-slots** (one per possible 832-bit suffix). The
**lazy challenger** (`Quantum/LazyRandomizers.lean`) then draws each randomizer from a fresh slot
instead of computing it, and is shown to produce the same keys and signatures as long as the
randomizer cells' hidden positions are distinct from each other and from the seed derivations'.

That "as long as" is where the attacker's choice of messages enters, and where the first
**fibre** appears. For a one-block cell `x`, the position at which it reads `h` is

```
positionOf x κ = z' + k'(x'),    (x', z') = π'(x, κ),
```

a function of the hidden key `κ = k(x)`. The **position fibre** of `x` over a capacity `y`
(`positionFiber`) is the set of keys `κ` that send `x` to `y`. The **fiber condition**
`GoodFibers π' k' 320` says that no cell has more than `320` keys in any fibre; a uniform `k'`
fails it for at most a `2^-448` fraction of the tables. Under the condition, two cells with
independent hidden keys collide for at most a `320 / 2^512` fraction of the key pairs, whatever
the cells are. Since the bound holds for *every* pair of cells, it holds for the randomizer cells
of any two messages, and no union over the messages the attacker might choose is needed
(`Quantum/CellPositions.lean`).

### 4.3 The signer's digest calls: the second kind of fibre

The digest calls `H_msg(R ‖ P ‖ root ‖ M')` of the randomizer walk depend on the message, which
the attacker chooses after seeing the public key. A condition on the table with a union over the
messages is far too weak at these sizes (design note §7 item 5). The fix keeps the seed as the
hidden coordinate: at a fixed public part, a digest call's round capacity is fixed, and the
hidden positions are functions of the seed. The **seed fibre** of a derivation's round `k` over
a capacity `y` (`seedFiber`) is the set of seeds that send that round to `y`. The **seed-fiber
condition** `GoodSeedFibers P 2` says that no seed fibre has more than `2` seeds, and then a
digest call hits a hidden position for at most `2 · |hidden positions|` of the `2^256` seeds,
whatever the message.

Why the bound `2` holds for all but a `2^-182` fraction of public parts
(`fraction_not_goodPublicFibers_keccak`): explore the inner permutation along the chains of
*all* seeds at once. At round `0` the inputs of different seeds are distinct cells. At a later
round two seeds have the same input exactly when their chains **merged** at the round before. A
fibre of size `3` needs a fresh chain landing on a position already taken twice (a **heavy
landing**), or on the position of a merged pair, or a merged pair landing on a taken position.
Each is a hit on a small target. The number of **merge hits** per derivation is bounded by the
binomial tail of `Quantum/HitCounts.lean`: the permutations with at least `M` hits among `n`
exploration steps are at most `C(n, M) · (bound / (N - n))^M` of all.

## 5. The values a signature discloses: coins

### 5.1 Coins, coin slots, the ideal answers

The adaptive view lemma needs independent uniform coordinates, and the honest table has none:
every value is a hash of others. The development therefore **re-expresses the honest table as
coins** (`Quantum/CoinReplay.lean`, `Quantum/IdealCoins.lean`):

* A **coin** is a fresh uniform value for one cell of one honest round. Each round has three
  coins, one per kind (`SpongeKind`): the capacity entering `π'` (a `k` coin), the capacity
  leaving the `k'` step (a `k'` coin) and the rate leaving the round (an `h` coin, or **rate
  coin**).
* A coin is indexed by a **coin slot** (`CoinSlot`): the 22 address bytes of its call
  (`slotFields`, the bytes after the public parameter), the round number within the call, and an
  **occurrence**: the WOTS+C counter for an encoding call, `0` for every other call. Indexing by
  address rather than by position in the run makes the coin of a value the same in every run,
  whatever the attacker does.
* The **ideal answers** (`coinHashes`) compute every honest call by reading its rounds' coins at
  its own slots and nothing else: the state after a round is the round's rate coin and `k'`
  coin. In the ideal answers every honest value is a function of a few coins, and a value not
  yet disclosed is simply a coin the label does not contain.

### 5.2 When coins and tables agree: clean coins, distinct indices

Coins and tables are related by an **exchange along the path of the honest calls**
(`coinExchange`, `coinTable`): run the honest calls, and at every fresh cell they visit, swap the
table's entry with the coin. The **replay** (`compReplay`) runs the honest calls against a
**history** of visited cells: a round whose cells the history holds is computed from the recorded
values, otherwise the first unvisited cell is proposed.

For this to be exact, the honest computation must never run into itself. The **ideal history**
(`idealHistory`) lists the three cells of every round of every distinct honest query under the
ideal answers, in the order first made (`honestQueries`, the first occurrences of the query
list; the signer repeats queries, design note §7 item 8). The coins are **clean** (`Clean`) when
the path of the honest calls under them is the ideal history. Clean coins have pairwise distinct
cells, and then the hardwired data of the coins' table is the **ideal data** (`coinData`), the
data read off the coins alone (`tableData_coinTable`).

**Distinct indices** (`IndicesNodup`) is the companion condition: the coin slots of the honest
rounds are pairwise distinct, so that no coin serves two rounds.

### 5.3 Labels

The adaptive view lemma needs a label: the coins the run has committed to. Its parts
(`Quantum/CoinLabel.lean`):

* the **base coins** (`base`): the key derivation and the root, public from the start;
* the **coins of a position** (`positionCoins`): the coin(s) a value of the value graph is read
  off, such as the output coin of the hash computing a chain value;
* the **label of a slot** (`slotLabel`): its own coins and the coins of its payload (the values
  hashed in it);
* the **label of the hardwired cells** (`coinLabel`): the base plus the labels of the programmed
  `k` cells. A program call enlarges the label exactly when it programs a `k` cell whose label is
  not yet disclosed.

The working version is the **bit label** (`coinBitsAt`): labels are taken bit by bit, and a cell
labels nothing unless it **carries the parameter**, that is, its bytes at the place of the public
parameter `P` equal `P`. The parameter sits at a fixed place in the honest Keccak-256 inputs,
while a cell that is a rate coin away from such an input has it there only with probability
`2^-λ` (§5.5), so this keeps random cells from labelling coins by accident.

### 5.4 Sources, and the third kind of fibre

At a hidden cell of the ideal history, the adaptive view lemma needs a **source**: an
undisclosed coin of the same query that the cell's index pins down to few values
(`exists_source`, `Quantum/CellSources.lean`). The three cells of a round, other than the head
cells of §5.5 and the squeeze cells of §5.6:

* the `k` cell of a round after the first has index "previous rate coin + block", so naming
  the cell means guessing the previous round's rate coin: one candidate out of `2^1088`;
* the `h` cell has index "the round's `k'` coin", so naming it means guessing that coin: one
  candidate out of `2^512`;
* the `k'` cell of an absorbing round has index `x'`, the rate of `π'(x, w)` with `w` the
  round's `k` coin. Naming it pins `w` to the capacities that `π'` sends from rate `x` to rate
  `x'`.

That last set is the **honest fibre**, `{w | (π'(x, w)).1 = x'}` (the same count as `rateCount`
in `Quantum/SpongeDatabase.lean`). The **fibre condition** `GoodHonestFibers π seed coins K` says
that, at the rate entering every honest round and at every honest rate coin, no such fibre has
more than `K` capacities. Under it, each round's cells contribute at most `K + 1` candidates per
kind, and the **source rate** (`sourceRate K`) is about `(K + 1) · R · (2 · 2^-512 + 2^-1088)`,
about `(K + 1) · 2^-422` at `λ = 144` with `R = 2^88`. For fixed coins a fibre is the number of
hits of a non-adaptive exploration of `π'` along one rate, so the same binomial tail bounds the
bad fraction: about `2^-548` at `K = 2` (`fraction_not_goodHonestFibers_le`).

### 5.5 Head cells

The `k` cell of round `0` of an honest call has no source among that call's coins: its index is
the call's first block, which is known to whoever knows the input. These are the **head cells**
(`headCells`). They come in two kinds:

* **seed-keyed heads**: the first block of a seed derivation, which contains the seed. Naming it
  means guessing the seed, `2^-256` per call (the `2^-256` in the counted term of §6);
* **payload-keyed heads**: the first block of a Keccak-256 tweakable-hash input. It contains the
  parameter, the address and the start of the payload, so naming it means guessing the hash
  values in the payload. The sources of such a cell are the hash values of at most two
  candidate positions of the value graph, and the attacker's call must spell one of the five
  `λ`-bit hash values the block carries: the **head rate** `headRate`, `10 · 2^-λ` per call
  (`Quantum/HeadSources.lean`).

**The non-head condition** (`GoodNonHeads`) asks that no *other* `k` cell of an honest
Keccak-256 input (the cells of its later blocks) carries the parameter. Such a cell is a rate coin
away from the input's blocks, so it carries the parameter with probability `2^-λ`; over `R`
rounds the bad fraction is `R · 2^-λ`, `2^-56` at `λ = 144` (`fraction_not_goodNonHeads_le`).
With the condition, a programmed cell that carries the parameter is the head block of a public
honest input, which is what makes the bit labels sound.

### 5.6 The squeeze cells and the free-key route

The `k` cell of a squeeze round of a seed derivation has the previous output block as its index,
and that block's only coin is disclosed with the first secret read from it. So it has no source,
and it cannot be programmed without sampling the block's undisclosed secrets (design note §7
item 6). The route taken, the **free-key route**:

1. Run the hybrid not from the honest log to the programmed runtime, but from the honest log to
   the **squeeze table** (`squeezeTable`: only the squeeze cells hardwired). The cost is the
   hidden masses of all other honest cells, measured in the squeeze-table runtime.
2. In that runtime, the key of the squeeze cell of round `j + 1` is
   `k coin of round j + 1  −  k' coin of round j`, and the `k'` coin of round `j` enters nothing
   else. So summed over the coins, the squeeze cell's key is summed uniformly, and **a cell
   hardwired to a uniformly summed value is a random cell** (`Quantum/KeyAveraging.lean`). The
   squeeze table becomes the empty table, and the runtime becomes the programmed one.

Step 2 needs the attacker's register in a form where a table entry is a coordinate that can be
averaged: the **purified** runtime (`Quantum/PurifiedHardwired.lean`) tabulates the compressed
databases into a uniform superposition over whole tables. The hidden sets may depend on the value
being averaged, so the averaged weight is the mass of a **sector set** (`sectorSet`): each basis
state is measured with the set belonging to the key value it carries. The **sector weights**
(`sectorWeight`) are what the sources and heads of §5.4 and §5.5 then bound
(`Quantum/SectorBound.lean`): sourced part at the source rate, head part at the head rates.

**Separated coins** (`Separated`) are the side condition of this route: the squeeze cells of
distinct squeeze slots are distinct, no squeeze cell is a `k` cell of an honest Keccak-256 input,
and no squeeze slot is the slot of such a round. Otherwise averaging one squeeze key would move
another honest cell.

### 5.7 Admissible coins, and the hybrid as proved

**Admissible** coins (`Admissible`) are separated, with distinct indices, good honest fibres
(bound `K`) and the non-head condition. Putting §5.2 to §5.6 together, the hybrid averaged over
the honest tables and the coins reads (`rpow_inv_two_avg_gameLaw_le_counted`,
`Quantum/AdmissibleFraction.lean`):

```
√(average forging probability in the real game)
   ≤ √(   average over tables and coins of  [ G3's forging probability, at coins
                                               that are not clean with distinct indices ]
        + average over tables and coins of  [ the ideal game's forging probability,
                                               at admissible coins ]
        + 2^-55                       (not separated)
        + 2^1177 · 2^(-575 (K + 1))   (bad honest fibres; about 2^-548 at K = 2)
        + 2^-56                       (failing the non-head condition) )
     + 2 √( N² · ((K + 1) · 2^-422  +  10 · 2^-144  +  2^-256) ),
```

with numbers at `λ = 144`. The first average is at most the fraction of coins that are not clean
with distinct indices, since a probability is at most one; that fraction is the part not yet
counted. In the last term, `(K + 1) · 2^-422` is the source rate, `10 · 2^-144` the
payload-keyed heads (the head rate), and `2^-256` the seed-keyed heads. The head weights are
summed only over coins that satisfy the non-head condition, so the non-head fraction is charged
once, additively, and not per call (`OPEN-DECISIONS.md` §1.3). The **ideal game** is the hardwired game run
with the ideal data against the purified programmed runtime; its forging probability is the
**ideal law** (`idealLaw`). What remains is to count the "not clean" fraction and to bound the
ideal law (§8).

## 6. The bound on honest rounds

Every bad fraction above is a union over the honest rounds, so it carries `R = honestRoundBound`,
the number of Keccak-f rounds of key generation plus the signer's calls at every landed index.
Lean bounds it uniformly over every parameter set the class `Params` admits (heights up to 34,
six layers), which gives `R ≤ 2^88`. At the actual parameters it is far smaller. `R` enters
only the additive bad fractions, as a floor on the forging probability (`2^-56` and the `2^-55`
of separation with this `R`); it used to enter the per-call term too, until that charge was
removed as an artifact of one proof step (`OPEN-DECISIONS.md` §1.3). Counting `R` at the actual
parameters is open (`OPEN-DECISIONS.md` §1.4).

## 7. All the fibres, side by side

"Fibre" (also spelled "fiber" in the code) always means "the set of inputs that a map sends to
one output". What varies is the map. Bounding a fibre is always the same move: if a hidden value
`w` is only constrained to lie in a fibre, an attacker who names the output has pinned `w` to at
most that many candidates.

| name in Lean | the map | its fibre over `y` | bound | used for | bad fraction (`λ = 144`) |
|---|---|---|---|---|---|
| `positionFiber`, `GoodFibers` | `κ ↦ z' + k'(x')` for `(x', z') = π'(x, κ)`, at a fixed one-block cell `x` | the keys `κ = k(x)` sending `x` to the capacity `y` | `320` | the randomizer cells of two messages collide rarely, whatever the messages (§4.2) | `2^-448` |
| `seedFiber`, `GoodSeedFibers`, `GoodPublicFibers` | `seed ↦` the hidden position of round `k` of a derivation, at a fixed public part | the seeds sending that round to the capacity `y` | `2` | a message-dependent digest call hits a hidden position for few seeds (§4.3) | `2^-182` |
| `GoodHonestFibers`, `FiberBound` (and `rateCount`, `GoodPermutation` in the toolkit) | `w ↦ (π'(x, w)).1`, at a fixed rate `x` | the capacities `w` sent from `x` to the rate `y` | `K` (`K = 2`) | a hidden `k'` cell names its source coin up to `K + 1` candidates (§5.4) | `2^-548` at `K = 2` |

## 8. What is left

* **The "not clean" fraction** (design note §7 item 7 (a)). The route is the lazy replay of §4.1
  applied through the coin–table correspondence: a table outside the bad set of the exploration
  should have clean coins. That direction is not written. It became statable when the ideal
  history was deduplicated (§7 item 8).
* **The ideal game's forging probability** (§7 item 7 (b) and (e)). The classical classification
  of an accepted forgery (`accepted_full_classification`) is stated against a total answer
  function. In the quantum games that function is the **union view** (`unionKeccak`): the
  answers the databases determine, combined with the hardwired cells. Its conclusions, read at
  the union view, are database events of the toolkit (`Quantum/TraceEvents.lean`): collisions,
  preimages of hidden targets, encodings that decode to a revealed codeword. In the ideal game,
  however, the hidden honest values are coins the union view does not determine. The proposal in
  `OPEN-DECISIONS.md` §2 combines the coins with the databases and splits off the event that the
  verifier's trace contains an undisclosed value.
* **The verifier and the read error.** The verifier runs after the attacker, through read ports,
  and keeps a **read log** (`Quantum/VerifierReads.lean`). A read of a cell the databases hold
  returns their value, except with probability `2 / |Value|` per read (the **read error**).
* **The read-mass bound** for the signer's searches (`C_floor`), the lockstep mass of parallel
  rounds, and the assembly into the headline theorem (overview §6).

## 9. Glossary

Terms in alphabetical order, with the Lean name and the section of this file.

| term | meaning | Lean | § |
|---|---|---|---|
| admissible coins | separated, distinct indices, good honest fibres, non-head condition | `Admissible` | 5.7 |
| bad fraction | fraction of tables or coins outside a good set; added to the bound | `fraction_*` | 3.3 |
| base coins | the key derivation and the root, public from the start | `base` | 5.3 |
| bit label | the label taken bit by bit, counting only cells that carry the parameter | `coinBitsAt` | 5.3 |
| capacity | the inner 512 bits of the sponge state | `CapacityBits` | 2 |
| carries the parameter | a cell's bytes at the parameter's place equal `P` | | 5.3 |
| cell | one entry of one of the three tables: table and index | | 2 |
| clean coins | the honest calls under the coins never run into a visited cell | `Clean` | 5.2 |
| coin | a fresh uniform value for one cell of one honest round | `Coins` | 5.1 |
| coin slot | index of a coin: address bytes, round, occurrence | `CoinSlot` | 5.1 |
| coins' table | the table the coins are exchanged into along the honest path | `coinTable` | 5.2 |
| database | the record of a compressed oracle: the cells the attacker touched | `SpongeDatabases` | 2 |
| derivation slot | fresh uniform value the seed stage moves a derived secret into | `DerivationSlots` | 4.1 |
| disclosure schedule | which cells the challenger programs after each signature | `batchInputs` | 3.1 |
| distinct indices | the coin slots of the honest rounds are pairwise distinct | `IndicesNodup` | 5.2 |
| exchange | swap a table entry with a fresh value beside the table: a bijection | `exchangeOne`, `exchangeMany` | 3.3 |
| fibre / fiber | the inputs a map sends to one output; three kinds | | 7 |
| first fresh round | the next unexplored round of a computation, in the lazy replay count | `firstFresh` | 4.1 |
| free-key route | getting rid of the squeeze cells by averaging their keys | | 5.6 |
| good set | the tables on which the run is a function of the public part | `GoodSeedStage`, … | 3.3 |
| hardwire | fix a cell to its honest value in the runtime | | 3.1 |
| head block, head cell | the first block of an honest call, the `k` cell of its round `0` | `headBlock`, `headCells` | 2, 5.5 |
| head rate | `10 · 2^-λ`, the charge per call at a payload-keyed head cell | `headRate` | 5.5 |
| hidden cell | hardwired in G3 but not yet programmed in G4 | | 3.1 |
| hidden mass | the attacker's mass at hidden cells in one call's input | `hiddenMass`, `hiddenWeight` | 3.2 |
| hidden position | a capacity where a seed derivation's round reads `h` | `hiddenPosition` | 4.1 |
| hit, merge hit, heavy landing | a fresh exploration step landing on a target set | `hitsBefore`, `hitCount` | 4.1, 4.3 |
| honest log | the cells of every honest round with their values | `honestLog` | 3.1 |
| honest queries | the distinct honest queries in the order first made | `honestQueries` | 5.2 |
| ideal answers | honest calls computed from their own coins only | `coinHashes` | 5.1 |
| ideal data, ideal game, ideal law | the challenger's data read off the coins; the game run with it; its forging probability | `coinData`, `idealLaw` | 5.2, 5.7 |
| ideal history | the cells of every round of every distinct honest query under the ideal answers | `idealHistory` | 5.2 |
| inner permutation | `π'` of the decomposition | | 2 |
| key | an entry of a decomposition table, or the three tables together | `SpongeKeys`, `KeyTriple` | 1 |
| κ-slot | fresh value the `SK.prf` stage exchanges a randomizer cell's key with | `KappaSlots` | 4.2 |
| label | the coins the run has committed to so far | `coinLabel` | 3.3, 5.3 |
| law | the output distribution of a game, observed on the verdict | `*Law` | 3.2 |
| lazily sampled | the state depends on hidden values only through their disclosed parts | `LazilySampled` | 3.3 |
| lazy challenger | the challenger that draws randomizers from fresh slots | `lazyTable` | 4.2 |
| non-head condition | no later-block `k` cell of an honest input carries the parameter | `GoodNonHeads` | 5.5 |
| occurrence | the WOTS+C counter of an encoding call, `0` otherwise | `occurrenceOf` | 5.1 |
| program call | the challenger hardwires a cell when its input becomes public | | 3.1 |
| public part | the tables, inner permutation and slots, after a reparametrization | `PublicTable`, `PrfPublic` | 4.1 |
| purified runtime | the runtime with the databases tabulated into whole uniform tables | `purifiedHardwired*` | 5.6 |
| rate | the outer 1088 bits of the sponge state | `RateBits` | 2 |
| rate coin | the coin of a round's `h` cell, the rate leaving the round | | 5.1 |
| reachable derivations | the seed derivations the honest algorithms may make | `Reachable` | 4.1 |
| read port, read error | a classical read of one cell; the chance it disagrees with the database | | 3.1, 8 |
| replay | running the honest calls against a history of visited cells | `compReplay` | 5.2 |
| round | one evaluation of the permutation inside a hash call: three cells | | 2 |
| sector set, sector weight | the hidden set measured per key value, for averaging a key | `sectorSet`, `sectorWeight` | 5.6 |
| seed stage | the reparametrization that makes the seed a hidden coordinate | `seedStage`, `seedReparam` | 4.1 |
| separated coins | squeeze cells distinct and apart from the honest Keccak-256 rounds | `Separated` | 5.6 |
| source, source rate | an undisclosed coin a hidden cell pins down; its charge per round | `exists_source`, `sourceRate` | 3.3, 5.4 |
| squeeze cell, squeeze table | the `k` cell of a squeeze round; the table with only those hardwired | `squeezeCell`, `squeezeTable` | 5.6 |
| table runtime, programmed runtime | G3 and G4 | `tableRuntime`, `programmedRuntime` | 3.1 |
| union view | the total answer function read off databases and hardwired cells | `unionKeccak` | 8 |
| view lemma | public run implies small hidden mass, static or adaptive | `HiddenView`, `AdaptiveView` | 3.3 |
