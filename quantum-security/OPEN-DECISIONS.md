# Open decisions in the quantum proof

A companion to `OVERVIEW.md` (read that first; this file uses its notation: `λ`, cells,
hardwired and programmed, coins, the games G0 to G4) and to `qrpm-design.md` §7. Each section
states the problem, what the Lean development has today, the options, and what the choice
affects. Status as of 2026-12-14, on `experimental-qrom-security`.

Claims about the Lean statements below were checked against the code; estimates are marked as
such.

## 1. The bound on honest rounds (design note §7.7 (c))

This is the most consequential item: as the bound stands today, it is far weaker than the target
of `OVERVIEW.md` §1. Most of the gap came from one step that gave away more than it had to; that
step is fixed (2026-12-14, §1.3). The remainder is a floor that should become small once the honest
rounds are counted at the actual parameters; that is not done yet.

### 1.1 Where the round count enters

The hiding step (G3 → G4) re-expresses the honest table as coins (`OVERVIEW.md` §4). The
re-expression is exact only on *good* coins: the honest computation must not run into itself or
into public data. Each way of failing is an event over the coins, and its probability is bounded
by a union bound over the honest hash rounds. A typical one is the **non-head event**: some block
of an honest hash input other than its first happens to carry the public parameter `P` in the
place where a first block carries it. One block does so with probability `2^-λ`, so with `R`
honest rounds the event has probability at most `R · 2^-λ`. The separation condition is bounded
the same way, and is dominated by the same `R · 2^-λ` term.

`R` is the number of honest hash rounds: every round of every hash call that key generation and
the signer make, for every index the randomizer walk can land on (the honest table is built for
all of them, since which ones are used depends on the messages). In Lean, `R` is the expression
`honestRoundBound`, and it is bounded only through the limits that the parameter class allows
(heights up to 34, six layers, `2^34` landed indices), which gives `R ≤ 2^88`. At `λ = 144` the
event then has probability up to `2^88 · 2^-144 = 2^-56`.

### 1.2 What the bound looks like

The hiding step's bound, as proved (`rpow_inv_two_avg_gameLaw_le_counted`,
`Quantum/AdmissibleFraction.lean`), reads in amplitude (square roots of probabilities), since 2026-12-14:

```
√Pr[win in G3]  ≤  √( Pr[win in G4] + Pr[coins not clean] + ε_bad )
                    + 2 · √( N² · ( (K+1) · 2^-422 + 10 · 2^-144 + 2^-256 ) )
```

with, at `λ = 144`, `ε_bad = 2^-55 + 2^-548 + 2^-56` (separation, fibre condition, non-head
condition; the fibre term is the one at `K = 2`), `K` a parameter of the fibre condition, and `N`
the total number of oracle calls in the game: the attacker's (six table calls per evaluation of
the permutation), the signer's reads and the program calls. `N` grows like `queries`.

Before the fix, `R · 2^-λ` appeared in two places, and they matter very differently.

**(a) The additive bad fraction `ε_bad`.** It sits under the first square root, once, not
multiplied by anything. It is a floor on the forging probability: the bound can never go below
`ε_bad`, whatever the attacker does. This is the right shape. Only its size is a problem:
`2^-55` with the crude `R`.

**(b) The per-call term inside `N²` (fixed).** It was `2^-55`, the sum of two things charged for
every one of the `N` calls: the *head rate* `10 · 2^-λ` (the chance that one call lands on a hidden
value that a first block carries, the genuine Grover-type term) and the non-head fraction
`R · 2^-λ ≤ 2^-56`. The second dominates. Through `2 · √(N² · x) = 2 · N · √x`, it contributes
about `N · √(R · 2^-λ)` in amplitude, `N · 2^-27` at `λ = 144`. The bound's target scale is
`N · 2^(-λ/2) = N · 2^-72`. This term made the bound useless at any interesting `N`. It is now
only the head rate `10 · 2^-λ`.

### 1.3 Why (b) was an artifact, and the fix

The per-call term charged the non-head fraction once per call because the hybrid's head
weights were bounded by summing over **all** coins, and a coin failing the non-head condition was
charged its maximum weight, `1`, at every call (`sum_sum_headWeight_le`,
`Quantum/HeadSources.lean`).

But the hybrid only needs the head weights at **admissible** coins: the sum in
`Quantum/TableHeads.lean` starts as a sum over admissible coins and dropped that restriction when it
applied `sum_headWeight_le` (the `split_ifs … zero_le` step of
`sum_headWeight_decomposedTable_le`). Since 2026-12-12 admissibility includes the non-head
condition, and the non-head condition does not depend on the seed, the restriction could be kept
through the seed average. Then no coin failing the non-head condition is charged per call. The
non-head fraction appears only once, in `ε_bad` (where `Quantum/AdmissibleFraction.lean`
peels it off additively).

**Done (2026-12-14).** `Quantum/HeadAssembly.lean` now keeps the restriction: `sum_headWeight_admissible_le`
and `sum_freeHeadWeight_nodup_le` sum over the coins with distinct indices **and** the non-head
condition, so the bound `freeHeadWeight_le_sourced` is used only where its non-head penalty is
zero. `sum_headWeight_decomposedTable_le_headRate` then reads
`|MasterSeed| · (headRate · |Coins|) + |Coins|` per call, with no count of non-head coins, and
`headRate_add_nonHead_le` (`Quantum/HeadNumbers.lean`) is gone. The per-call term is
`(K+1) · 2^-422 + 10 · 2^-144 + 2^-256`, and the hybrid contributes about
`2 · N · √10 · 2^(-λ/2) ≈ 6.3 · N · 2^(-λ/2)`. That is the expected shape: with `N` about six
times `queries`, it is the origin of the `39` in `C_grover` (`OVERVIEW.md` §3). The order of the
averaging was no obstacle, because the non-head condition does not depend on the seed and
distinct indices hold at every seed or at none (`indicesNodup_seed`).

### 1.4 The floor that remains: counting `R` at the actual parameters

With (b) fixed, `ε_bad` still contains `R · 2^-λ`, a floor on the forging probability that holds
for every attacker, including one that makes no query. With `R ≤ 2^88` the floor is `2^-56` at
`λ = 144` (`2^-72` at `λ = 160`), far above everything else in the bound for small attackers.

At the actual parameters `R` is much smaller. A rough estimate (to be replaced by a count from
`quantum-security/analysis/`): the honest table covers every landed index, `2^20` for the
standard and `2^28` for the automated pruning profile at `λ = 144`. Per index, FORS dominates with
about `k · 2^(a+1) ≈ 2^15` single-block rounds, and the lower layers add a similar amount. So
`R ≈ 2^36` (standard) and `2^44` (automated), and the floor becomes about `2^-108` and `2^-100` at
`λ = 144`, `2^-124` and `2^-116` at `λ = 160`. That is harmless next to the main term at any budget
that matters, though it should be stated in the headline bound as its own term.

### 1.5 The decision

* **Fix (b) by keeping the admissibility restriction in the head term** (§1.3). Done
  2026-12-14. Without it, no count of `R` would have closed the gap (at `R = 2^44`, (b) would
  still have been `N · 2^-50` at `λ = 144`).
* **Count `R` at the actual parameters, not through the parameter class's limits** (§1.4). The
  options are a per-parameter-set bound in Lean (the round counts are already expressions in the
  parameters; the crude step is `honestRoundBound_le`), or a tighter class of admissible
  parameters. Since the parameters are moving to `λ = 160` (§4), this is best done together
  with that move.
* **Put the floor `ε_bad` into the headline statement** as an explicit term, next to `C_floor`
  (§3), rather than hiding it in a constant.

With (b) fixed, the hybrid is sound at the intended size; what is left of this item is the
count of `R` and the form of the headline statement.

## 2. How to state the win in the idealized game (design note §7.7 (e))

**The problem.** The classical proof's case analysis of a forgery
(`accepted_full_classification`) takes a *total* hash function `f` and concludes that an accepted
forgery either matches an honest value under `f` somewhere (one of the events) or falls into the
canonical case. Its conclusions name honest values such as chain values and one-time secrets as
values of `f` at honest inputs. In G4 those honest values that are not yet public are coins: the
challenger reads them, nothing programs them, and the attacker's database does not contain them.
So the union of the attacker's database with the programmed cells, which is how PR 760 obtained
`f`, does not determine them, and the case analysis cannot be applied to it directly.

**The proposal (2026-12-12, not decided).** Take `f` as the coin table at every honest input,
hidden ones included, and the attacker's final databases everywhere else. Then:

* the root under `f` is the coins' root, and the honest values in the case analysis are the
  coins';
* `f` agrees with what the verifier saw unless the verifier's computation touches a hidden honest
  input, where the cell it read is a fresh random value independent of the coin;
* so split the win into the event `H` ("verifying the forgery evaluates a hash whose input
  contains a value the attacker was never shown") and `win ∧ ¬H`;
* under `¬H` the case analysis applies at `f`, and its conclusions are the capacity and hit
  events of the toolkit on the attacker's databases, with targets read off the coins;
* `H` is an event about the final outcome at fixed coins: the hidden values are uniformly random
  given what was disclosed, so its probability is about (positions in the verifier's
  computation) × (hidden values) × `2^-λ`.

**What it costs.** One new general lemma: the analogue, for the game's final outcome, of the
lazy-sampling lemma the hiding step already uses for individual calls
(`sum_queryWeight_adaptive_le`). The count of `H` adds another additive floor term, of the same
kind as `ε_bad` in §1 (its size depends on the count of hidden values, so on `R` again).

**The alternatives.** The design note names the two choices inside the proposal: which reading
of a hidden target the event bound is applied at (the coin value, or the honest table's value),
and how the verifier's own reads enter the final view. A different route would avoid the total
function, restating the case analysis for partial functions; that would mean redoing the
classical classification, which the plan is to reuse.

**What it blocks.** The last part of slice S4 (a win causes an event) and with it the event
probabilities of S5 and the assembly.

## 3. Worst-case versus expected cost of the signer's searches (`C_floor`)

**The problem.** The signer's two searches (the randomizer walk and the WOTS+C counter) read cells
during the game, and each read can disturb a cell the attacker has touched. The proof pays for
the total weight of these reads. The searches stop after at most `2^32` attempts each, but
typically take far fewer: `2^(h_top - b)` walk attempts and about 70 counter attempts per layer.

**The options.** Charge the worst case: simple, and what PR 760 did, but it puts a floor of about
`2^-56` (PR 760's figure) on the forging probability for every attacker. Or charge the expected
number of attempts: the floor drops to around `2^-92` (the design note's estimate for the earlier
parameter set), but the hybrid has to charge an average rather than a per-run maximum, which the
classical proof does in its budget routes and which has not been tried in the quantum hybrid.

**What is written.** Nothing: the read-mass bound is missing from slice T3. The design note's
`C_floor` estimate is for an earlier parameter set.

## 4. Moving to `λ = 160`

**The problem.** The intended level is moving from `λ = 144` to `λ = 160` (branch
`sphincs-160`: `N = 20`, hypertree 20 + 5 + 5, FORS `k = 17`, WOTS+C with 40 chains and sum 375,
new signing limits). The Lean development pins the hash length: the parameter class requires
`hashBytes = 18`, and about 40 quantum modules use `λ = 144` numbers.

**The options.**

* **Re-pin to the new numbers**: change the class constraint and redo every numeric lemma and the
  two coverage certificates at `λ = 160`. Least work now; the same work again at the next change.
* **Make the numeric layer parametric in `λ`**: state the bad fractions and rates as functions of
  `hashBytes` and the parameters, and evaluate them per parameter set in a few certificate
  modules. More work now; it also gives the per-parameter count of `R` that §1.4 needs.

**What it interacts with.** §1 (the count of `R`), the coverage certificates (new rates `ρ`), and
the merge with `main`, which does not have `λ = 160` yet.

## 5. Smaller open points

* **The scaling of the `C_encoding` term.** The bound has `C_encoding · √queries`, not
  `C_encoding · √(queries · depth)`; neither the design note nor the code says why. To be checked
  when the encoding event is bounded.
* **One read length per SHAKE256 input.** The distinct-indices condition needs every SHAKE256
  input of the honest computation to be read at one length only. This is proved for the key
  derivation only; for the other derivations it holds by the way the code is written, but no
  lemma states it. It is needed once a proof relies on distinct indices for all derivations.
