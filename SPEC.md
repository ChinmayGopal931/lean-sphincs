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
| `N` | 20 | bytes of a hash value |
| `LAYERS` | 5, 5, 20 | heights of the three layers of trees, the bottom layer first; 30 in all |
| `K`, `A` | 17, 10 | FORS: `K` trees of height `A` |
| `V`, `W`, `T` | 40, 16, 375 | WOTS+C: `V` chains of `W` positions; the digits of a signed value sum to `T` |
| `MSG_LEN` | 40 | bytes of a message |
| `SIG` | 6,772 | bytes of a signature (section 10) |
| `ATTEMPTS` | 2^32 | attempts of each search of the signer |
| `TAG` | `"leanSPHINCS"` | 11 ASCII bytes |
| `CONTEXT` | `"leanSPHINCS:160-v1"` | 18 ASCII bytes naming the parameter set |
| `FRAME` | `0x00 ‖ 0x12 ‖ CONTEXT` | FIPS 205's framing of a message under a context |

A key belongs to one of two pruning profiles (section 8). The signer of a key keeps the first `2^b` leaves of
the top tree:

| Profile | `b` | Signing limit per key |
| --- | --- | --- |
| standard | 10 | 130,687 |
| automated | 20 | 33,981,680 |

A signing limit counts every signing request for a key, including repeated requests and requests that return
no signature ([formal/SECURITYMODEL.md](formal/SECURITYMODEL.md)). The reference signer and verifier do not
enforce the limits.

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

A WOTS+C key at `(layer, tree, leaf)` of the hypertree has `V` chains. Its secrets are

    s_0, …, s_(V-1) = secrets(P, S, V, ADRS(layer, tree, WOTS_PRF, leaf))

A chain step hashes position `j` of chain `i` to position `j + 1`:

    chain(i, v, start, stop): for j = start, …, stop - 1: v = th(P, ADRS(layer, tree, CHAIN, leaf, i, j), v)

The public key is the hash of the chain ends:

    pk = th(P, ADRS(layer, tree, WOTS_PK, leaf), chain(0, s_0, 0, W - 1) ‖ … ‖ chain(V - 1, s_(V-1), 0, W - 1))

**Digits.** The digits of an `N`-byte value `M` under a 4-byte counter `c` are the first `V` nibbles of

    h = Keccak-256(P ‖ ADRS(layer, tree, ENCODING, leaf) ‖ M ‖ c)

most significant first: `x_0` is the high nibble of `h[0]`, `x_1` its low nibble, and so on to `x_(V-1)`.

**Signing** `M`: find the least counter `c = 0, 1, …` whose digits sum to `T`, within `ATTEMPTS` counters. If
there is none, signing fails. The signature is

    be(4, c) ‖ chain(0, s_0, 0, x_0) ‖ … ‖ chain(V - 1, s_(V-1), 0, x_(V-1))

**Verifying** a signature `σ` of `M` gives the public key or a rejection. Compute the digits of `M` under the
counter `σ[0..4]`. If they do not sum to `T`, reject. Otherwise, with `σ_i` the `i`-th `N`-byte value after
the counter, the public key is

    th(P, ADRS(layer, tree, WOTS_PK, leaf), chain(0, σ_0, x_0, W - 1) ‖ … ‖ chain(V - 1, σ_(V-1), x_(V-1), W - 1))

## 6. FORS

A FORS key lives under the bottom-layer position `(tree, leaf)`. It has `K` trees of height `A`. Tree `c` has
the secrets

    sk_c,0, …, sk_c,(2^A - 1) = secrets(P, S, 2^A, ADRS(0, tree, FORS_PRF, leaf, 0, c·2^A))

and the node function

    node_c(z, i, x) = th(P, ADRS(0, tree, FORS_TREE, leaf, z, c·2^(A-z) + i), x)

Its leaf `j` is `node_c(0, j, sk_c,j)`: unlike the hypertree's trees, leaves are hashes at height 0. With
`root_c` the root of tree `c`, the FORS public key is

    th(P, ADRS(0, tree, FORS_ROOTS, leaf), root_0 ‖ … ‖ root_(K-1))

**Signing** the indices `i_0, …, i_(K-1)`: for each tree `c` in order, the opened secret `sk_c,i_c` and the
`A` nodes of the authentication path of leaf `i_c`.

**Verifying** gives the public key: for each tree `c`, take the leaf `node_c(0, i_c, secret)` of the opened
secret, climb to `root_c` with the path, then hash the `K` roots as above.

## 7. Message digest and positions

The digest of a message `m` under a randomizer `R` and a public key `P ‖ root` is
`d = digest(R, P, root, m)`, 32 bytes. It selects:

- **FORS indices:** `i_c = ⌊int(d[0..22]) / 2^(176 - A(c+1))⌋ mod 2^A` for `c = 0, …, K - 1`: the top
  `K·A` bits of `d[0..22]`, `A` bits each, most significant first.
- **Leaf index:** `index = (int(d[22..26]) mod 2^25)·2^5 + (d[26] mod 2^5)`, 30 bits.

The leaf index fixes a position `(tree, leaf)` on each layer. With `below` the sum of the heights of the
layers below layer `ℓ` and `h` the height of layer `ℓ`:

    e = ⌊index / 2^below⌋,    tree = ⌊e / 2^h⌋,    leaf = e mod 2^h

So layer 0 is at `(⌊index / 2^5⌋, index mod 2^5)`, layer 1 at `(⌊index / 2^10⌋, ⌊index / 2^5⌋ mod 2^5)` and
the top layer at `(0, ⌊index / 2^10⌋)`.

## 8. Key generation

Key generation takes a 32-byte seed `S` and the profile's `b`.

1. Derive the public parameter `P` and the randomizer secret `PRF`:

       o = SHAKE256(TAG ‖ 0x00^8 ‖ be(1, b) ‖ ADRS(0, 0, KEYS) ‖ S, N + 32)
       P = o[0..N],    PRF = o[N..N+32]

2. Build the kept part of the top tree (layer 2, tree 0): its leaves `j = 0, …, 2^b - 1` are the WOTS+C public
   keys at `(2, 0, j)`. Keep every level of this subtree of height `b`.
3. If `b < 20`, the height of the top tree, derive `20 - b` surrogates
   `u_0, …, u_(19-b) = secrets(P, S, 20 - b, ADRS(2, 0, SURROGATE))`.
4. The root starts as the root of the kept subtree and climbs the top tree's left edge, with the surrogates as
   right siblings: for `j = 0, …, 19 - b`, `root = th(P, ADRS(2, 0, TREE, 0, b + j + 1, 0), root ‖ u_j)`.

The public key is `P ‖ root`, `2N` bytes. The secret key holds `S`, `P`, `PRF`, `root`, `b`, the kept levels
and the surrogates.

The surrogates take the place of the rest of the top tree, which is never computed, so the signer signs only
at the first `2^b` top-layer leaves. This is hypertree pruning ([Conduition](https://github.com/conduition/hypertree-pruning-paper)).
The automated profile keeps the whole top tree and has no surrogates. Since `b` enters step 1, one seed gives
different keys under the two profiles.

## 9. Signing

Signing takes the secret key and a message `m`. A message that is not `MSG_LEN` bytes is not signed.

1. `R_0 = int(first(N, Keccak-256(PRF ‖ P ‖ FRAME ‖ m)))`.
2. **Randomizer search.** For `R = R_0, R_0 + 1, …` modulo `2^(8N)`, within `ATTEMPTS` attempts, compute the
   digest of `m` under `be(N, R)` and take the first `R` whose top-layer leaf `⌊index / 2^10⌋` is below
   `2^b`, so that it lies in the kept subtree. Under the automated profile the first attempt succeeds. If no
   attempt succeeds, signing fails.
3. **FORS.** Sign the `K` indices of the digest with the FORS key at the layer-0 position. Its public key is
   `M_0`.
4. **Layers 0 and 1.** At the layer's position `(tree, leaf)`, sign the value from the layer below (`M_0`,
   then `M_1`) with the WOTS+C key at `leaf`. Rebuild the layer's tree from its 32 WOTS+C public keys for the
   authentication path of `leaf`. Its root is the value the next layer signs.
5. **Top layer.** Sign `M_2` with the WOTS+C key at `(2, 0, leaf)`. The authentication path is the `b`
   siblings from the kept levels, followed by the `20 - b` surrogates.

If any WOTS+C counter search fails, signing fails. Otherwise the signature is the concatenation in section 10.

## 10. Signature layout

| Bytes | Content |
| --- | --- |
| 0 to 20 | the randomizer `be(N, R)` |
| 20 to 3,760 | FORS: for each of the 17 trees, the opened secret and 10 path nodes |
| 3,760 to 4,664 | layer 0: counter (4), 40 chain values (800), 5 path nodes (100) |
| 4,664 to 5,568 | layer 1: counter (4), 40 chain values (800), 5 path nodes (100) |
| 5,568 to 6,772 | layer 2: counter (4), 40 chain values (800), 20 path nodes (400) |

## 11. Verification

Verification takes a public key `pk`, a message `m` and a signature `σ`, and accepts or rejects.

1. Reject unless `pk` is `2N` bytes, `m` is `MSG_LEN` bytes and `σ` is `SIG` bytes.
2. `P = pk[0..N]`, `root = pk[N..2N]`, `R = σ[0..N]`. Compute the FORS indices and the leaf index from
   `digest(R, P, root, m)`.
3. Compute the FORS public key from the FORS part of `σ`, at the layer-0 position.
4. For layers 0, 1 and 2 in turn: compute the WOTS+C public key of the value from below with the layer's
   counter and chain values, rejecting if its digits do not sum to `T`, then climb the layer's tree with its
   path to the layer's root.
5. Accept if the top layer's root equals `root`.

The verifier does not know the profile: a pruned key's surrogates are ordinary path nodes to it.

## 12. Differences from FIPS 205

leanSPHINCS keeps FIPS 205's structure: address-separated tweakable hashing, WOTS chains, FORS and a hypertree
of Merkle trees. It differs as follows.

- **Hash functions.** Keccak-256 computes every node, chain step, public key, digit encoding, randomizer and
  message digest, and SHAKE256 derives the key's parameters and secrets. FIPS 205 uses SHA-2 or SHAKE256
  throughout.
- **Hash size.** Hash values are `N` bytes, where FIPS 205 has 16, 24 or 32. `th` hashes `P ‖ ADRS ‖ x`
  directly, without the SHA-2 parameter sets' padding of the public seed to a full block.
- **Message digest.** `digest` is one Keccak-256 call. It replaces `H_msg`, which the SHA-2 parameter sets
  build with MGF1.
- **Secret derivation.** One SHAKE256 call derives all the secrets of a WOTS+C key or of a FORS tree, where
  FIPS 205 calls `PRF` once per secret.
- **WOTS+C instead of WOTS+**, from [SPHINCS+C](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf):
  a counter fixes the digit sum at `T`, and there are no checksum chains.
- **Hypertree.** Three layers of different heights instead of `d` layers of one height, with a pruned top tree.
- **Messages.** Messages are `MSG_LEN` bytes, framed as in pure SLH-DSA, `0x00 ‖ len(ctx) ‖ ctx ‖ m`, under
  the fixed context `CONTEXT`.
- **Randomizer.** The randomizer is deterministic, with no hedged variant, and the signer searches it.
- **Key generation.** `P` and `PRF` are derived from the seed and the profile, where FIPS 205 samples
  `SK.seed`, `SK.prf` and `PK.seed` independently. Address types 7 to 9 are new.
