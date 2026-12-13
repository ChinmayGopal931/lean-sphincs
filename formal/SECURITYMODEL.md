# Security model

How the security theorems of `Statements/Security.lean` are stated: the game of `Model/SufCma.lean`, what counts
as the adversary's work, and the theorems for one and for many users. The theorems for a quantum adversary
(`Statements/QuantumSecurity.lean`, one user) are stated in their own game, described under
[Quantum adversaries](#quantum-adversaries).

## The game

`Model/SufCma.lean` defines strong unforgeability (SUF-CMA) with several users, without corruption. With
`numUsers` users, the game samples a seed for each user and generates that user's key pair from it. The adversary
gets every public key. It can call the random permutation (`π` and `π⁻¹`, one permutation shared by all users) and
a signing oracle that takes a user and a message and answers with a signature of the message under that user's
secret key, or with nothing if the signer gives up. At the end it outputs a user, a message and a signature. It wins
if the signature verifies under that user's public key and the signing oracle never returned this signature for this
user and message. The game counts the work of a run by kind (`QueryKind`): the signing requests (`sign`), the
signing requests for the user of the forgery (`signTarget`, written `q_Target`), the adversary's own calls of `π` and `π⁻¹`
(`direct`), the calls of `π` of key generation (`keygen`), of the signer (`signer`) and of the verification of the
forgery (`verifier`); `sign`, `keygen` and `signer` are summed over all users.

A counting mode is a set of kinds; the work of a run in a mode is the sum of its counts of these kinds.
`StronglyUnforgeable scheme maxUsers bounds mode k` says: for every number of users from 1 to `maxUsers`, every
adversary and every `q ≥ 1`, the probability that the adversary wins with work at most `q` in the counting mode
`mode` and with work at most `b` in the counting mode `m` for each pair `(m, b)` in the list `bounds` is at most
`q / 2^k`. All these bounds are part of the event, so the definition covers every adversary, also one that exceeds
them on runs that it loses. The mode `mode` is the one charged to `q`; the pairs in `bounds` are fixed limits. All
security theorems have `bounds = [({signTarget}, limit)]`, with the signing limit of the profile (340,000 for
`standard`, 32,610,000 for `automated`): the signing limit applies only to the user of the forgery. Signing requests
for the other users are not limited, and in a mode that counts neither `sign` nor `signer` they are not charged
either. The one-user theorems `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` are the case
`maxUsers = 1`.

`signTarget` counts every signing request for the user of the forgery, including repeated requests and requests
that return no signature. It does not count distinct messages or returned signatures. The reference signer and
verifier do not enforce the signing limits. The theorems of `Statements/Security.lean` are for a classical
adversary in the random permutation model: they give no bound for a quantum adversary, which is covered only by the
one-user theorems of `Statements/QuantumSecurity.lean`. Neither file gives a bound for Keccak-f[1600] itself.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition follows their *Definition 5*, with the bounds on the work and on the signing requests as part of the
event: it bounds, for every adversary, the probability of winning within the bounds. For an adversary that stays
within the bounds on every run, this is the probability that it wins.

Our one-user SUF-CMA theorems use their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the
random permutation oracle (`π` and `π⁻¹`), and also the 829 calls to `π` that are needed to verify the forgery (see
`QueryKind`). In their most conservative mode, `{q_H}`, our bound becomes `(q + 829) / 2^143`.

## The multi-user theorems

`multiUserUnforgeabilityStandardUsers k` and `multiUserUnforgeabilityAutomatedUsers k` (`Statements/Security.lean`)
give `143 − k` bits for up to `2^k` users, in the counting mode `{direct, keygen, signer, verifier}`: `q` counts the
adversary's calls of `π` and `π⁻¹`, and the calls of `π` of key generation (of all users), of the signer (for all
users) and of the verification of the forgery.

The loss of `k` bits is not tight. `multiUserUnforgeabilityStandardSignMode` and
`multiUserUnforgeabilityAutomatedSignMode` (`Statements/Security.lean`) come from a direct proof for many users
instead, which follows the random-oracle analysis of
[`b-wagn/sphincs-multi-user-fv`](https://github.com/b-wagn/sphincs-multi-user-fv) (`Proof/MultiUser/`). They give
138, 134, 130 and 126 bits (standard) and 139, 136, 133 and 130 bits (automated) for up to `2^10`, `2^20`, `2^30`
and `2^40` users. Their counting mode is `{direct, sign, verifier}`: `q` counts the adversary's calls of `π` and
`π⁻¹`, its signing requests for all users (one unit each, not the signer's calls) and the calls of `π` of the
verification of the forgery. The signing requests have to be charged: the transfer from the random permutation to
two random oracles (Keccak-256 and SHAKE256) loses `Q² / 2^509` for `Q` calls of `π` and `π⁻¹` in all, including
those of key generation and of the signer, so the number of signatures must be bounded by the work. As before,
only the requests for the user of the forgery are limited (340,000 or 32,610,000); the other users sign as often
as the adversary asks.

In the random-oracle model, for `N` users and `qH` hash calls (the adversary's own and the 812 of verification),
the forgery probability is at most (`MultiUser.muRomBound`, `Reduction/ForgeryBound.lean`)

    qH · (coverMax + 6 / 2^144 + 2N / 2^256) + N (N − 1) / 2 · (1 / 2^256 + (2 · hashes + 1 + 4 qH) / 2^288),

where `hashes ≤ 2^60 + 2^56` counts the hashes of a key and `coverMax` is the expected largest fraction, over the
`N` users, of the digests that are covered by the FORS openings of that user's own signatures, at most 340,000 or
32,610,000 each. The kernel checks an upper bound on `coverMax` for each number of users from a table of moments
of the FORS cover (`Proof/MultiUser/Parameters/`). The terms `6 / 2^144` (collisions and guesses of 144-bit
hashes) cap the bits at about 141 even for few users, so for one user the one-user theorems with 143 bits remain
the stronger ones. For many users the direct proof loses much less than the guessing reduction: at `2^20` users
134 or 136 bits instead of 123, at `2^40` users 126 or 130 instead of 103.

## One profile for all users

The game runs one `scheme`, so all users use the same profile: all users are `standard`, or all are `automated`.
The definition does not cover a mix of users of both profiles that share the same permutation (Keccak-f).

### Why one profile suffices

Security for a mix of profiles follows from security for each profile alone by a generic reduction. Take an
adversary `A` against users of both profiles. For each profile, a reduction plays the game for that profile alone.
It forwards the public keys and signing requests of that profile's users. It simulates the users of the other
profile honestly: it generates their keys and answers their signing requests itself, with the shared random
permutation. When `A` forges for a user of the reduction's profile, the reduction outputs the same forgery and wins
with the same signing requests for that user; otherwise it outputs any forgery. Each profile keeps its own signing
limit (340,000 for `standard`, 32,610,000 for `automated`), and each reduction is held to the limit of its profile.
So the advantage of `A` is at most the sum of the two reductions' advantages. If the profiles give `k₁` and `k₂`
bits of security and each reduction does at most `q` work, the sum is at most
`q / 2^k₁ + q / 2^k₂ ≤ q / 2^(min(k₁, k₂) − 1)`. That is at least `min(k₁, k₂) − 1` bits.

This holds if the costs of the simulation, the key generation and signing for the other profile's users, are
included in the query budget, that is, if the counting mode of the mixed game counts them. Otherwise, a reduction
does more work than `A`, and these costs incur an additional security loss. For signing, this loss is bounded
only if the mode counts the signing requests or the signer's calls: otherwise `A` can make any number of signing
requests for the users of the other profile at no cost, and each of them costs the reduction the signer's calls.

So it suffices to prove multi-user security for each profile separately, and a generic composition lemma, without
complicating the underlying security proofs. This is a sketch: the composition lemma is not formalized yet.

## Quantum adversaries

`Statements/QuantumSecurity.lean` states strong unforgeability for one user and a quantum adversary in three
models of the primitive: the quantum random oracle model (QROM), the quantum random permutation model (QRPM) and
the random permutation model with measured queries (RPM). Each has a theorem for `standard` and for `automated`.

### The game

`Model/Quantum/SufCma.lean` defines the game. A world is sampled once, uniformly (`uniform`, `sampledWin`): the
primitive and the 32-byte seed of the key. Key generation, the signer, the verifier of the forgery and the
adversary all use this one primitive. The adversary (`Adversary`) gets the public key and runs a quantum program
with arbitrary finite workspace, local unitaries and measurements, and two kinds of calls (`Port`):

* `direct i`: a quantum call of port `i` of the primitive on the register `R i` of query input and response. The
  call is not logged and, except in the measured RPM, not measured; the rest of the adversary's state may be
  entangled with the register.
* `sign m`: a classical signing request for a message `m` of 36 bytes, answered with `some` signature bytes or
  with `none` if the signer gives up. The reference signer is deterministic, so a repeated request gets the same
  answer.

The adversary outputs a message and arbitrary signature bytes. It wins (`wins`) if the reference verifier accepts
them and the forgery is fresh (`fresh`): the log of signing requests and answers has no entry of this message
answered with `some` of exactly these bytes. So a different signature of a signed message wins, and a request
answered with `none` blocks no forgery. The winning probability is the mass of the winning outputs in the
distribution of the run (`winOf`).

`Bounded a q s` says that for every public key, every path of the program makes at most `q` direct calls, on all
ports together, and at most `s` signing requests, repeated requests and those answered with `none` included. The
calls of key generation, the signer and the verifier are not charged. `Secure μ O h limit bound` says: every
adversary with `Bounded a q limit` wins with probability at most `bound q`. Unlike the classical definition, the
budgets bound every path, not only the winning runs, and `q` does not include the 829 calls of verification. All
theorems use the signing limit of the profile (`Profile.limit`): 340,000 for `standard`, 32,610,000 for
`automated`.

### The three models

The worlds and oracles are in `Proof/Quantum/Games/Instances.lean`; all oracle calls add the answer into the
response register, `|x, y⟩ ↦ |x, y + f x⟩`, with XOR on bits.

* **QROM** (`quantumHashes`, theorems `qromUnforgeabilityStandard` and `qromUnforgeabilityAutomated`). The world
  is two independent uniform functions `H : D → 256 bits` and `X : D → 147,456 bits`, and the seed. Port `false`
  is `H`, port `true` is `X`. The honest algorithms (`hashHonest enc`, `romHashes`) compute Keccak-256 of `m` as
  the bytes of `H (enc m)` and SHAKE256 of `m` with `l` output bytes as the first `l` of the 18,432 bytes of
  `X (enc m)`; the adversary gets the full answer of `X`. The theorems hold for every finite input type `D` and
  every encoding `enc : Bytes → D` that is injective on strings of at most 688 bytes, the longest input of the
  signer and of the verifier; longer strings may share points with others. `Model/Quantum/Encoding.lean` gives one
  such encoding, `address` (the length and the bytes padded with zeros to 688), used by `romWin`.
* **QRPM** (`quantumPermutation`, theorems `qrpmUnforgeabilityStandard` and `qrpmUnforgeabilityAutomated`). The
  world is a uniform permutation `π` of the Keccak state and the seed. The register is the state as 1,088 rate and
  512 capacity bits (`X × Z`, `keccakStateEquiv`); port `false` adds `π x`, port `true` adds `π⁻¹ x`. The honest
  algorithms (`permHonest`) run the scheme with the same `π` as Keccak-f.
* **Measured RPM** (`classicalPermutation`, theorems `rpmMeasuredUnforgeabilityStandard` and
  `rpmMeasuredUnforgeabilityAutomated`). The world, registers and honest algorithms are those of the QRPM, but each
  direct call first measures its query input and then adds the answer. The outcome is not given to the
  adversary, whose other quantum state is unchanged. Such an adversary is no better than a deterministic classical
  query strategy within the same budgets (`Reverse.derandomize`), so the classical one-user theorems in the mode
  `{direct, verifier}` bound its winning probability by `(q + 829) / 2^143`.

### Coherent choice of port

The ports of `Port` are classical labels. An adversary that chooses the QROM port or the QRPM direction in
superposition calls a single port on a register with the choice: `Bool × (X × Z)` for the QRPM (`Choice.rpmChoiceReg`,
`false` is `π`), the typed sum of the digest and expansion registers for the QROM (`Choice.romChoiceReg`). A
compiler routes the register by controlled swaps to the chosen port and a dummy `|x₀⟩ ⊗ |+⟩`, which every oracle
fixes, to the other, calls both ports once and undoes the routing. It does not measure the choice and makes no
setup call. The game is the same (`Choice.rpmChoiceWin_eq`, `Choice.romChoiceAt_eq`) at `2q` direct calls, so
`leanSphincs.romChoiceWin_le` (with `address`) and `leanSphincs.rpmChoiceWin_le` bound it by the curve at `2q`;
`QuantumGame.Qrom.romChoiceAt_le` holds for every encoding `enc` as above.

### The bounds

The QROM and QRPM bounds are the curves `Curves.Qrom.curve p q` and `Curves.Qrpm.curve p q`
(`Proof/Quantum/Curves/Budget.lean`): `(√total + loss)²`, where `total` sums the costs of the proof at `q` direct
calls and `loss` is the decoupling of SHAKE256 and the randomizer PRF, capped at 1 above `q = 2^65`.
`curve_le_half` proves `curve p q ≤ 1/2` for `q ≤ 2^65`, so through `2^64` coherent-choice calls. The curves are
not linear in `q`, and they do not vanish at `q = 0`: the constant terms (static bad keys, the scan of the
signer, verification) give the floor.

The kernel checks the following upper bounds (`Proof/Quantum/Curves/TablesQrom.lean`, `TablesQrpm.lean`, for
example `Qrom.standard_direct_30 : curve .standard (2 ^ 30) ≤ 870 / 2 ^ 52` and
`Qrom.standard_coherent_30 : curve .standard (2 * 2 ^ 30) ≤ 870 / 2 ^ 52`). Direct is the curve at `q` direct
calls, coherent the curve at `2q` for `q` coherent-choice calls; at `q = 0` both are the same value. Decimals are
rounded up.

| Model, profile, calls | `q = 0` | `2^30` | `2^40` | `2^50` | `2^60` | `2^64` |
|---|---|---|---|---|---|---|
| QROM standard, direct | 869/2^52 ≈ 1.93e-13 | 870/2^52 ≈ 1.94e-13 | 890/2^52 ≈ 1.98e-13 | 850/2^46 ≈ 1.21e-11 | 837/2^28 ≈ 3.12e-6 | 797/2^20 ≈ 7.61e-4 |
| QROM standard, coherent | 869/2^52 ≈ 1.93e-13 | 870/2^52 ≈ 1.94e-13 | 910/2^52 ≈ 2.03e-13 | 603/2^44 ≈ 3.43e-11 | 821/2^26 ≈ 1.23e-5 | 794/2^18 ≈ 3.03e-3 |
| QROM automated, direct | 1001/2^56 ≈ 1.39e-14 | 1001/2^56 ≈ 1.39e-14 | 522/2^55 ≈ 1.45e-14 | 650/2^47 ≈ 4.62e-12 | 798/2^28 ≈ 2.98e-6 | 788/2^20 ≈ 7.52e-4 |
| QROM automated, coherent | 1001/2^56 ≈ 1.39e-14 | 1001/2^56 ≈ 1.39e-14 | 544/2^55 ≈ 1.51e-14 | 565/2^45 ≈ 1.61e-11 | 794/2^26 ≈ 1.19e-5 | 787/2^18 ≈ 3.01e-3 |
| QRPM standard, direct | 988/2^48 ≈ 3.52e-12 | 988/2^48 ≈ 3.52e-12 | 524/2^47 ≈ 3.73e-12 | 840/2^40 ≈ 7.64e-10 | 538/2^21 ≈ 2.57e-4 | 519/2^13 ≈ 6.34e-2 |
| QRPM standard, coherent | 988/2^48 ≈ 3.52e-12 | 988/2^48 ≈ 3.52e-12 | 554/2^47 ≈ 3.94e-12 | 630/2^38 ≈ 2.30e-9 | 531/2^19 ≈ 1.02e-3 | 517/2^11 ≈ 0.253 |
| QRPM automated, direct | 778/2^51 ≈ 3.46e-13 | 778/2^51 ≈ 3.46e-13 | 850/2^51 ≈ 3.78e-13 | 864/2^41 ≈ 3.93e-10 | 603/2^21 ≈ 2.88e-4 | 597/2^13 ≈ 7.29e-2 |
| QRPM automated, coherent | 778/2^51 ≈ 3.46e-13 | 778/2^51 ≈ 3.46e-13 | 925/2^51 ≈ 4.11e-13 | 777/2^39 ≈ 1.42e-9 | 601/2^19 ≈ 1.15e-3 | 597/2^11 ≈ 0.292 |

The measured RPM bound is `(q + 829) / 2^143` for both profiles: `829/2^143 ≈ 2^-133.3` at `q = 0`, about `2^-113`,
`2^-103`, `2^-93`, `2^-83` and `2^-79` at `q = 2^30`, `2^40`, `2^50`, `2^60` and `2^64`. It covers only adversaries
whose direct calls are measured; for queries in superposition the QRPM curve applies.

The quantum theorems are for one user and one profile; they give no multi-user bound and no bits of security in
the sense of the classical theorems.
