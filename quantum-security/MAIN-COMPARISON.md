# The quantum statement against `main`'s classical statements

A comparison of the *modelling and the theorem forms* (not the proofs) of `main`'s security
statements and of the quantum statement on `experimental-qrom-security`, with options for unifying
them. As of 2026-12-13: `main` at `a6d1db6`, 35 commits past this branch's merge base;
the quantum side is `formal/Quantum/Statement.lean`, `Game.lean` and `ParallelGame.lean`. The
facts below were read off the Lean sources; §4 is a proposal, nothing in it is decided.

## 1. What is shared

* **The model of the permutation.** Keccak-f[1600] is a uniformly random permutation `π` of the
  state; the adversary may call `π` and `π⁻¹`; the honest parties call the same `π` classically.
  `main` samples `π` lazily (`runWithRandomPermutation`), the quantum game samples it whole; the
  two agree on classical programs (`Quantum/ClassicalAdversary.lean`).
* **The scheme.** `Scheme/Spec.lean` is unchanged on `main` apart from the spelling leanSPHINCS:
  the same parameters, the same hash length `λ = 144` (`λ = 160` is on `sphincs-160`, not on
  `main`), the same two pruning profiles with the limits 340,000 and 32,610,000 signatures.
* **The game.** A uniform 32-byte seed and deterministic key generation; classical signing
  requests (in the quantum game the signing port is classical, so a superposition of messages has
  to be measured first); strong unforgeability: the forgery is a pair (message, signature) that
  verifies and that the signer never returned.
* **Who pays for the honest work.** In `main`'s single-user theorems (mode `{direct, verifier}`)
  and in the quantum statement, key generation and the signer's calls are not charged to the
  adversary.

## 2. Where they differ

| aspect | `main` | quantum statement |
|---|---|---|
| scheme in the theorem | `Spec.scheme p`, the byte-level specification at a `Profile` (reached from the proofs' scheme by `Spec.stronglyUnforgeable_of_rpm`) | `Rpm.rpmScheme` at a parameter instance (`standardUsersKey`, `automatedUsersKey`), with the winning condition `withWin signatureLimit` |
| users | `StronglyUnforgeable scheme maxUsers bounds mode securityBits`: every number of users from 1 to `maxUsers`; the signing oracle takes a user; `signTarget` counts the requests for the user of the forgery | one user |
| resources | the work of a run is counted by kind (`direct`, `keygen`, `signer`, `verifier`, `sign`, `signTarget`); a counting mode sums some kinds into one `q`, a list `bounds` caps others | separate budgets: `queries`, `attacker_depth` (and the width `attacker_parallelism`), `num_signatures ≤ signatureLimit` |
| budget semantics | inside the event: `Pr[win ∧ work in mode ≤ q ∧ each listed bound holds]` (`Model/SufCma.lean`, `advantage`) | worst case on every path of the quantum program (`CallsAtMost`, `DepthAtMost`, `SigningRequestsAtMost`) |
| bound | linear: `q · 2^-securityBits`; 143 bits for one user; for up to `2^k` users (`k` a parameter of the theorem), `143 - k` bits by guessing the user (mode with key generation and signer charged), and by a direct multi-user proof 138/134/130/126 bits (standard) and 139/136/133/130 bits (automated) at `2^10`/`2^20`/`2^30`/`2^40` users in the sign mode | `((C_grover √(q · depth) + C_encoding √q + C_floor) / 2^72 + C_capacity · q^(7/4) / 2^163)²` with explicit constants; `2^72` is `2^(λ/2)` with `λ = 144` written in |
| the verifier's calls | charged in the single-user headline (mode `{direct, verifier}`); the slack `829` of `Rpm.standardUsers` is the verification's cost | not charged; the verifier's reads enter the proof as an additive term |
| signing limit | a listed bound on `signTarget`, inside the event | a hypothesis `num_signatures ≤ signatureLimit`, a budget on every path, and `log.length ≤ limit` in the winning condition |
| adversary's randomness | a coin oracle, free | prepared inside the quantum program |

**Only on `main`:**

* multi-user security in two forms (`multiUserUnforgeability*`): the generic guessing reduction
  (`Proof/Transfer/Users.lean`, a loss of `k` bits for `2^k` users) and a direct multi-user proof
  (`Proof/MultiUser/`, a loss of 5 to 17 bits for `2^10` to `2^40` users), see §4, item 6;
* seed-recovery resistance (`Statements/SeedRecovery.lean`, `Model/SeedRecovery.lean`:
  `SeedRecoveryResistant (Spec.scheme p) {direct, signer, verifier} 236`);
* the honest parties' costs (`Statements/Costs.lean`: key generation, verification, and signing
  within 289,468 calls except with probability `(q + 1) · 2^-144` for the standard profile).

**Only on the quantum side:** depth and parallelism, the square-root (Grover) form of the bound,
and the separate capacity term.

## 3. What breaks on a merge

1. **The classical corollaries of `Quantum/Statement.lean` name what `main` removed.**
   `advantage_le_of_quantumStronglyUnforgeableRpm` uses `HasQueryBound`, `WithinSigningLimit` and
   the one-argument `Model.advantage`; on `main` the first two are gone, `advantage` takes users,
   bounds, a mode and `q`, and the old single-user game survives as the proof device
   `Model.SingleUser.*` (`Proof/Transfer/SingleUser.lean`).
   `prEvent_plainForgeryGame_le_of_quantumStronglyUnforgeableRpm` uses `adversaryPermutationCost`
   and `signingRequestCost`, renamed on `main` to `ownCalls` and `signingRequests`.
2. **The bridge itself survives.** `main` still proves its headline from the on-paths form
   (`StronglyUnforgeableOnPaths`, `plainForgeryGame`), the form the quantum corollary already
   targets, so the bridge needs a rewrite against the new names, not a new idea.
3. **`main`'s transfer chain is written for linear bounds.** From the on-paths form to the
   statement: `Spec.stronglyUnforgeable_of_rpm` (the proofs' scheme to the specification),
   `stronglyUnforgeable_directVerifier` (the mode `{direct, verifier}`), `stronglyUnforgeable_one`
   (one user in the multi-user game), `stronglyUnforgeable_users` (many users). Their statements
   are about bounds `(q + slack) · 2^-securityBits`. Reading the quantum bound in `main`'s forms
   needs versions for a general monotone bound; whether the proofs generalize as they stand is not
   checked.
4. **The design documents** (`OVERVIEW.md`, `qrpm-design.md`) quote `main`'s statements in their
   single-user form and would need the multi-user forms and the new budget semantics.

## 4. Options for unifying (proposals, not decided)

Ordered roughly from cheap to expensive.

1. **State the quantum theorem about the same object.** Parametrize by the specification's
   `Profile` and conclude about `Spec.scheme p`, as `main` does, with the transfer from
   `Rpm.rpmScheme` done once by a bound-generic `stronglyUnforgeable_of_rpm`. The `Params`
   instances stay an internal device of the proofs, and the statement no longer shows the names
   `standardUsersKey`/`automatedUsersKey`.
2. **One notion with a bound function.** Generalize `main`'s notions from `securityBits` to a
   bound function of the budget (`q ↦ q · 2^-bits` being the classical instance), and the transfer
   lemmas with them. The quantum bound is then an instance up to its extra resource (depth), and
   the classical corollary of the quantum theorem becomes a one-line instance instead of a
   separate proof.
3. **The same counting vocabulary.** Express the quantum budgets in `main`'s `QueryKind`s:
   `queries` is the `direct` count, the signing budget is `signTarget` (and `sign`), with depth as
   an additional resource that the classical game does not have. Decide whether the quantum
   statement should charge the verifier, as `main`'s headline does (cheap: the verifier's calls
   are classical and bounded by `829`, so charging them adds a constant to `queries`), or whether
   `main`'s headline mode is kept and the quantum one is documented as the mode `{direct}`.
4. **The same budget semantics.** `main` bounds the probability of winning *within* the budget;
   the quantum statement asks for the budget on every path. For classical adversaries `main`
   bridges the two by cutting the adversary at its budget (`Proof/Transfer/CountingModes.lean`).
   Whether the quantum statement can be given in the event form depends on whether a quantum
   program can be cut at a budget counted along its classical control path; to be checked
   against VCVio's `QuantumComp`.
5. **The parameter `λ` instead of `2^72`.** Write the quantum bound with `2^(4 · hashBytes)` (or a
   named `λ`), as the classical theorems already depend on the hash length only through their
   numbers. This is also the first step of the move to `λ = 160` (`OPEN-DECISIONS.md` §4).
6. **Multi-user quantum security, in the tight form.** `main` has two multi-user results, and
   only the second is worth matching.
   * *The guessing reduction* (`stronglyUnforgeable_users`, `Proof/Transfer/Users.lean`): guess
     the user of the forgery, plant the one-key challenge there, and simulate the other users.
     It loses a factor of the number of users, `k` bits for `2^k` users (`k` is the theorem's
     parameter, `maxUsers = 2^k`), and needs a counting mode that charges key generation and the
     signer, since the simulated users' calls become the reduction's own. It is the trivial
     bound; a quantum version would carry over easily (the simulation is classical) and is not
     worth much.
   * *The direct proof* (`Proof/MultiUser/`, the `…SignMode` theorems): a multi-user proof in the
     two-hash random-oracle model, transferred to the permutation. Its bound for `N` users and
     `qH` hash calls (`forgeryBound`, `Reduction/ForgeryBound.lean`) is
     `qH · (c + 6 / 2^144 + 2N / 2^256) + N(N - 1)/2 · (2^-256 + (2 · hashes + 1 + 4 qH) / 2^288)`:
     per hash call, `c` bounds `coverMax`, the expectation of the *largest* covered FORS fraction
     among the `N` users (the adversary attacks the worst-covered user, which costs the maximum
     of `N` fractions, not `N` times one), `6 / 2^144` the 144-bit events as for one user, and
     `2N / 2^256` the guesses of a seed; per pair of users, equal seeds, and an equal 144-bit
     parameter together with a second equal value. The loss grows only with the worst user's
     coverage, certified for `coverMax` at `2^10` to `2^40` users: 5 to 17 bits (standard), 4 to
     13 bits (automated). The mode is `{direct, sign, verifier}`, each signing request one unit;
     the transfer to the permutation (`usersCalls² / 2^509`) uses crude bounds on the honest
     costs.

   The quantum target is the direct form, and it has to be a direct proof too, since there is no
   reduction to reuse. Its ingredients would presumably be the worst user's coverage rate in the
   coverage part `√(24 ρ)` of `C_grover` (a quantum counterpart of `coverMax`, with new
   certificates), the seed guesses per call, and per pair of users the same collision terms as
   above. What decides the quantum loss is whether the hiding hybrid's charges stay per user or
   add up over the hidden cells of all `N` users (the hidden masses of §3 of
   `PROOF-STRATEGY.md`): not checked. The design note's earlier remark of a term
   `num_users² / 2^144` for two keys sharing a public parameter is cruder than `main`'s pair term,
   which needs an equal parameter *and* a second equal value, and has been corrected there.
7. **Quantum seed-recovery resistance.** The seed enters only through the seed derivations, and
   the quantum development already hides it (`Quantum/SeedStage.lean`); a quantum counterpart of
   `SeedRecoveryResistant` at a Grover-type bound `≈ q² · 2^-256` looks within reach of the
   existing machinery. Not designed.
