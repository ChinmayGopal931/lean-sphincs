# leanSPHINCS specification

This document describes leanSPHINCS in prose. It follows [formal/Scheme/Spec.lean](formal/Scheme/Spec.lean)
definition by definition. The Lean specification is normative: where the two disagree, the Lean text is
correct and this document is wrong.

leanSPHINCS is a stateless hash-based signature scheme in the SPHINCS+ family, which FIPS 205 standardizes as
SLH-DSA. A signature is a FORS signature of the message digest under one leaf of a hypertree of three layers
of Merkle trees, whose leaves are WOTS+C one-time keys. Section 12 lists the differences from FIPS 205.

## 1. Notation

- All values are byte strings. `a ‖ b` is concatenation, `x[i..j]` is bytes `i` to `j - 1` of `x`, and
  `0x00^k` is `k` zero bytes.
- `be(w, x)` is the integer `x` as `w` bytes, big-endian. `int(x)` is the integer of the bytes `x`,
  big-endian.
- `first(k, x)` is `x[0..k]`. `chunks(x, k)` splits `x` into consecutive pieces of `k` bytes.
- `Keccak-256(x)` is the hash Ethereum computes: the sponge over Keccak-f[1600] with a rate of 136 bytes and
  the padding `0x01 ‖ 0x00^* ‖ 0x80`, read to 32 bytes. It is not SHA3-256, which pads with `0x06`.
- `SHAKE256(x, L)` is the extendable-output function of FIPS 202 (padding `0x1F ‖ 0x00^* ‖ 0x80`, rate 136
  bytes), read to `L` bytes.

## 2. Parameters

| Name | Value | Meaning |
| --- | --- | --- |
| `N` | 18 | bytes of a hash value |
| `LAYERS` | 5, 5, 18 | heights of the three layers of trees, the bottom layer first; 28 in all |
| `K`, `A` | 16, 10 | FORS: `K` trees of height `A` |
| `V`, `W`, `T` | 36, 16, 340 | WOTS+C: `V` chains of `W` positions; the digits of a signed value sum to `T` |
| `MSG_LEN` | 36 | bytes of a message |
| `SIG` | 5,646 | bytes of a signature |
| `ATTEMPTS` | 2^32 | attempts of each search of the signer |
| `TAG` | `"leanSPHINCS"` | 11 ASCII bytes |
| `CONTEXT` | `"leanSPHINCS:n18:h5.5.18:k16a10w16v36T340"` | 40 ASCII bytes naming the parameter set |
| `FRAME` | `0x00 ‖ 0x28 ‖ CONTEXT` | FIPS 205's framing of a message under a context |

A key belongs to one of two pruning profiles (section 8). The signer of a key keeps the first `2^b` leaves of
the top tree:

| Profile | `b` | Signing limit per key |
| --- | --- | --- |
| standard | 10 | 340,000 |
| automated | 18 | 32,610,000 |

A signing limit counts every signing request for a key, including repeated requests and requests that return
no signature. The security theorems hold up to these limits ([formal/SECURITYMODEL.md](formal/SECURITYMODEL.md)).
The reference signer and verifier do not enforce them.

## 3. Addresses and hash functions

An address is FIPS 205's 22-byte compressed address:

    ADRS(layer, tree, type, keypair, word2, word3) =
        be(1, layer) ‖ be(8, tree) ‖ be(1, type) ‖ be(4, keypair) ‖ be(4, word2) ‖ be(4, word3)

Words that a use leaves out are zero. Types 0 to 6 are those of FIPS 205; types 7 to 9 are new:

| Type | Name | Use | `keypair` | `word2` | `word3` |
| --- | --- | --- | --- | --- | --- |
| 0 | `CHAIN` | a step of a WOTS+C chain | leaf | chain `i` | position `j` |
| 1 | `WOTS_PK` | a WOTS+C public key | leaf | 0 | 0 |
| 2 | `TREE` | a node of a hypertree tree | 0 | height `z` | index `i` |
| 3 | `FORS_TREE` | a node of a FORS tree | leaf | height `z` | `c·2^(A-z) + i` |
| 4 | `FORS_ROOTS` | the FORS public key | leaf | 0 | 0 |
| 5 | `WOTS_PRF` | the secrets of a WOTS+C key | leaf | 0 | 0 |
| 6 | `FORS_PRF` | the secrets of a FORS tree | leaf | 0 | `c·2^A` |
| 7 | `ENCODING` | the digits of a WOTS+C signature | leaf | 0 | 0 |
| 8 | `SURROGATE` | the surrogates of a pruned top tree | 0 | 0 | 0 |
| 9 | `KEYS` | key generation | 0 | 0 | 0 |

`P` is the public parameter of a key and `S` its seed (section 8). The scheme uses three functions of them:

    th(P, adrs, x)              = first(N, Keccak-256(P ‖ adrs ‖ x))
    secrets(P, S, count, adrs)  = chunks(SHAKE256(P ‖ adrs ‖ S, count·N), N)
    digest(R, P, root, m)       = Keccak-256(R ‖ P ‖ root ‖ FRAME ‖ m)

`th` hashes every node, chain step and public key. `secrets` derives `count` secret values of `N` bytes from
one SHAKE256 call.

## 4. Merkle trees

A tree of height `h` has `2^h` leaves at height 0. Each tree has a node function `node(z, i, x)` that computes
node `i` at height `z ≥ 1` from the concatenation `x` of its two children: nodes `2i` and `2i + 1` at height
`z - 1`, left first. Sections 5 and 6 give the node functions.

The authentication path of leaf `ℓ` is, for `z = 0, …, h - 1`, the sibling at height `z` of the node on the
leaf's path: node `⌊ℓ / 2^z⌋ XOR 1` at height `z`. From a leaf value `v`, its index `ℓ` and its path, the root
is computed by climbing:

    for z = 0, …, h - 1:
        v = node(z + 1, ⌊ℓ / 2^(z+1)⌋, v ‖ path[z])      if bit z of ℓ is 0
        v = node(z + 1, ⌊ℓ / 2^(z+1)⌋, path[z] ‖ v)      if bit z of ℓ is 1

The tree at `(layer, tree)` of the hypertree has the node function

    node(z, i, x) = th(P, ADRS(layer, tree, TREE, 0, z, i), x)

## 5. WOTS+C

A WOTS+C key at `(layer, tree, leaf)` of the hypertree has `V = 36` chains. Its secrets are

    s_0, …, s_35 = secrets(P, S, V, ADRS(layer, tree, WOTS_PRF, leaf))

A chain step hashes position `j` of chain `i` to position `j + 1`:

    chain(i, v, start, stop): for j = start, …, stop - 1: v = th(P, ADRS(layer, tree, CHAIN, leaf, i, j), v)

The public key is the hash of the 36 chain ends:

    pk = th(P, ADRS(layer, tree, WOTS_PK, leaf), chain(0, s_0, 0, 15) ‖ … ‖ chain(35, s_35, 0, 15))

**Digits.** The digits of an `N`-byte value `M` under a 4-byte counter `c` are the first 36 nibbles of

    h = Keccak-256(P ‖ ADRS(layer, tree, ENCODING, leaf) ‖ M ‖ c)

most significant first: `x_0` is the high nibble of `h[0]`, `x_1` its low nibble, and so on to `x_35`, the low
nibble of `h[17]`. Each digit is between 0 and 15.

**Signing** `M`: find the least counter `c = 0, 1, …` whose digits sum to `T = 340`, within `ATTEMPTS`
counters. If there is none, signing fails. The signature is 652 bytes:

    be(4, c) ‖ chain(0, s_0, 0, x_0) ‖ … ‖ chain(35, s_35, 0, x_35)

**Verifying** a signature `σ` of `M` gives the public key or a rejection. Compute the digits of `M` under the
counter `σ[0..4]`. If they do not sum to 340, reject. Otherwise, with `σ_i` the `i`-th 18-byte value after the
counter, the public key is

    th(P, ADRS(layer, tree, WOTS_PK, leaf), chain(0, σ_0, x_0, 15) ‖ … ‖ chain(35, σ_35, x_35, 15))

The fixed digit sum replaces the checksum chains of WOTS+: raising any digit to forge would have to lower
another, which would mean inverting a chain.

## 6. FORS

A FORS key lives under the bottom-layer position `(tree, leaf)`. It has `K = 16` trees of height `A = 10`.
Tree `c` has the secrets

    sk_c,0, …, sk_c,1023 = secrets(P, S, 2^A, ADRS(0, tree, FORS_PRF, leaf, 0, c·2^A))

and the node function

    node_c(z, i, x) = th(P, ADRS(0, tree, FORS_TREE, leaf, z, c·2^(A-z) + i), x)

Its leaf `j` is `node_c(0, j, sk_c,j)`: unlike the hypertree's trees, leaves are hashes at height 0. With
`root_c` the root of tree `c`, the FORS public key is

    th(P, ADRS(0, tree, FORS_ROOTS, leaf), root_0 ‖ … ‖ root_15)

**Signing** the indices `i_0, …, i_15`: for each tree `c` in order, the opened secret `sk_c,i_c` and the
authentication path of leaf `i_c`, 11 values of 18 bytes. The signature is 3,168 bytes.

**Verifying** gives the public key: for each tree `c`, take the leaf `node_c(0, i_c, secret)` of the opened
secret, climb to `root_c` with the path, then hash the 16 roots as above.

## 7. Message digest and positions

The digest of a message `m` under a randomizer `R` and a public key `P ‖ root` is
`d = digest(R, P, root, m)`, 32 bytes. It selects:

- **FORS indices:** `int(d[0..20])` is 160 bits, read as 16 indices of 10 bits, most significant first:
  `i_c = ⌊int(d[0..20]) / 2^(160 - 10(c+1))⌋ mod 2^10`.
- **Leaf index:** `index = (int(d[20..23]) mod 2^23)·2^5 + (d[23] mod 2^5)`, 28 bits. Bytes 24 to 31 are
  unused.

The leaf index fixes a position `(tree, leaf)` on each layer. With `below` the sum of the heights of the
layers below layer `ℓ` and `h` the height of layer `ℓ`:

    e = ⌊index / 2^below⌋,    tree = ⌊e / 2^h⌋,    leaf = e mod 2^h

So layer 0 is at `(⌊index / 2^5⌋, index mod 2^5)`, layer 1 at `(⌊index / 2^10⌋, ⌊index / 2^5⌋ mod 2^5)` and
the top layer at `(0, ⌊index / 2^10⌋)`.

## 8. Key generation

Key generation takes a 32-byte seed `S` and the profile's `b`.

1. Derive the public parameter `P` and the randomizer secret `PRF`:

       o = SHAKE256(TAG ‖ 0x00^6 ‖ be(1, b) ‖ ADRS(0, 0, KEYS) ‖ S, N + 32)
       P = o[0..18],    PRF = o[18..50]

2. Build the kept part of the top tree (layer 2, tree 0): its leaves `j = 0, …, 2^b - 1` are the WOTS+C public
   keys at `(2, 0, j)`. Keep every level of this subtree of height `b`.
3. If `b < 18`, derive `18 - b` surrogates `u_0, …, u_(17-b) = secrets(P, S, 18 - b, ADRS(2, 0, SURROGATE))`.
4. The root starts as the root of the kept subtree and climbs the top tree's left edge, with the surrogates as
   right siblings: for `j = 0, …, 17 - b`, `root = th(P, ADRS(2, 0, TREE, 0, b + j + 1, 0), root ‖ u_j)`.

The public key is `P ‖ root`, 36 bytes. The secret key holds `S`, `P`, `PRF`, `root`, `b`, the kept levels
and the surrogates.

The surrogates stand in for the roots of the rest of the top tree, which is never computed, so only the first
`2^b` top-layer leaves can sign. This is hypertree pruning ([Conduition](https://github.com/conduition/hypertree-pruning-paper)).
The automated profile (`b = 18`) keeps the whole top tree and has no surrogates. Since `b` enters step 1 and
changes the root, one seed gives different keys under the two profiles.

## 9. Signing

Signing takes the secret key and a message `m`. A message that is not 36 bytes is not signed.

1. `R_0 = int(first(N, Keccak-256(PRF ‖ P ‖ FRAME ‖ m)))`.
2. **Randomizer search.** For `R = R_0, R_0 + 1, …` modulo `2^144`, within `ATTEMPTS` attempts, compute the
   digest of `m` under `be(N, R)` and take the first `R` whose top-layer leaf `⌊index / 2^10⌋` is below
   `2^b`, so that it lies in the kept subtree. Under the automated profile the first attempt succeeds; under
   the standard profile an attempt succeeds with probability 1/256. If no attempt succeeds, signing fails.
3. **FORS.** Sign the 16 indices of the digest with the FORS key at the layer-0 position. Its public key is
   `M_0`.
4. **Layers 0 and 1.** At the layer's position `(tree, leaf)`, sign the value from the layer below (`M_0`,
   then `M_1`) with the WOTS+C key at `leaf`. Rebuild the layer's tree from its 32 WOTS+C public keys for the
   authentication path of `leaf`. Its root is the value the next layer signs.
5. **Top layer.** Sign `M_2` with the WOTS+C key at `(2, 0, leaf)`. The authentication path is the `b`
   siblings from the kept levels, followed by the `18 - b` surrogates.

If any WOTS+C counter search fails, signing fails. Otherwise the signature is the concatenation in section 10.
Signing is deterministic: a key signs a message the same way every time.

## 10. Signature layout

| Bytes | Content |
| --- | --- |
| 0 to 18 | the randomizer `R` |
| 18 to 3,186 | FORS: for each of the 16 trees, the opened secret and 10 path nodes |
| 3,186 to 3,928 | layer 0: counter (4), 36 chain values (648), 5 path nodes (90) |
| 3,928 to 4,670 | layer 1: counter (4), 36 chain values (648), 5 path nodes (90) |
| 4,670 to 5,646 | layer 2: counter (4), 36 chain values (648), 18 path nodes (324) |

## 11. Verification

Verification takes a public key `pk`, a message `m` and a signature `σ`, and accepts or rejects.

1. Reject unless `pk` is 36 bytes, `m` 36 bytes and `σ` 5,646 bytes.
2. `P = pk[0..18]`, `root = pk[18..36]`, `R = σ[0..18]`. Compute the FORS indices and the leaf index from
   `digest(R, P, root, m)`.
3. Compute the FORS public key from the FORS part of `σ`, at the layer-0 position.
4. For layers 0, 1 and 2 in turn: compute the WOTS+C public key of the value from below with the layer's
   counter and chain values, rejecting if its digits do not sum to 340, then climb the layer's tree with its
   path to the layer's root.
5. Accept if the top layer's root equals `root`.

The verifier does not know the profile: a pruned key's surrogates are ordinary path nodes to it.

## 12. Relationship to FIPS 205

leanSPHINCS keeps FIPS 205's structure: address-separated tweakable hashing, WOTS chains, FORS and a hypertree
of Merkle trees. It differs as follows.

- **Hash functions.** Keccak-256 (Ethereum's) computes every node, chain step, public key, digit encoding,
  randomizer and message digest, and SHAKE256 derives the key's parameters and secrets. FIPS 205 uses SHA-2 or
  SHAKE256 throughout.
- **Hash size.** `n = 18` bytes, where FIPS 205 has 16, 24 or 32. `th` hashes `P ‖ ADRS ‖ x` directly,
  without the SHA-2 parameter sets' padding of the public seed to a full block.
- **Message digest.** `digest` is one Keccak-256 call, of which 188 bits are used. It replaces `H_msg`,
  which the SHA-2 parameter sets of FIPS 205 build with MGF1.
- **Secret derivation.** One SHAKE256 call derives all 36 secrets of a WOTS+C key, or all 1,024 secrets of a
  FORS tree, where FIPS 205 calls `PRF` once per secret.
- **WOTS+C instead of WOTS+.** From [SPHINCS+C](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf):
  a counter fixes the digit sum at 340, and there are no checksum chains.
- **Tree shape.** FORS has 16 trees of height 10. The hypertree has three layers of heights 5, 5 and 18 instead
  of `d` layers of one height.
- **Messages.** Messages are 36 bytes, framed as in pure SLH-DSA, `0x00 ‖ len(ctx) ‖ ctx ‖ m`, under the
  fixed context `CONTEXT`.
- **Randomizer.** The randomizer is deterministic: FIPS 205's hedged variant, which mixes fresh randomness
  `addrnd` into it, is not available. The signer also searches it, incrementing `R` until the top-layer leaf
  is in the kept subtree.
- **Pruning.** A key's signer keeps `2^b` leaves of the top tree, with surrogates for the rest, under one of
  two profiles.
- **Key generation.** `P` and `PRF` are derived from the seed and the profile with SHAKE256, where FIPS 205
  samples `SK.seed`, `SK.prf` and `PK.seed` independently. Address types 7 to 9 are new.
- **Signing limits.** A key signs at most 340,000 or 32,610,000 messages, where FIPS 205's parameter sets
  target `2^64`.

## 13. Security

For one user, leanSPHINCS is strongly unforgeable (SUF-CMA) at 143 bits against a classical adversary, in the
random permutation model for Keccak-f[1600], up to the profile's signing limit. [formal/README.md](formal/README.md) lists the theorems,
including the multi-user ones, and [formal/SECURITYMODEL.md](formal/SECURITYMODEL.md) states exactly what they
count.
