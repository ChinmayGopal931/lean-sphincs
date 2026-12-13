module

public import Proof.Checkers.Covers

@[expose] public section

/-! Pure decidable rational checker for the unified Monotone-Poissonization + Cell-Thinning + Bellman
small-budget bound (`Proof/Unified/ThinningCert.lean`). No proof is imported, so certificates evaluate
fast under `decide +kernel`. -/

set_option exponentiation.threshold 512

namespace leanSphincs.Security.Unified

open leanSphincs.Base.H0 leanSphincs.Security.H0

/-- A big-count cell `(n4?, n5, n6, n7, n8)`. When `n4? = none`, counts `{0..4}` are pooled in `pSm`;
when `n4? = some k4`, exact `k4` bins have count `4` and `{0..3}` are pooled in `pSm3`. -/
abbrev UCell := Option ℕ × ℕ × ℕ × ℕ × ℕ

def defUCell : UCell := (none, 0, 0, 0, 0)

def n4OfQ (c : UCell) : ℕ := c.1.getD 0

def smCutQ (c : UCell) : ℕ := if c.1.isSome then 4 else 5

def cellSumQ (c : UCell) : ℕ := n4OfQ c + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2

/-- `O(k)` kernel-fast binomial coefficient `n.choose k` via `descFactorial`. -/
def chooseFast (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

def cellCountQ (M : ℕ) (c : UCell) : ℕ :=
  let n4 := n4OfQ c
  chooseFast M n4 * chooseFast (M - n4) c.2.1 * chooseFast (M - n4 - c.2.1) c.2.2.1 *
    chooseFast (M - n4 - c.2.1 - c.2.2.1) c.2.2.2.1 *
    chooseFast (M - n4 - c.2.1 - c.2.2.1 - c.2.2.2.1) c.2.2.2.2

/-- Two cells are provably disjoint if their `(n5, n6, n7, n8)` counts differ, or both split `n4` at different values. -/
def cellDisjoint (c₁ c₂ : UCell) : Bool :=
  c₁.2 != c₂.2 || (match c₁.1, c₂.1 with | some a, some b => a != b | _, _ => false)

def checkCellsDisjoint : List UCell → Bool
  | [] => true
  | c :: rest => rest.all (cellDisjoint c) && checkCellsDisjoint rest

/-- Rounded-up binary exponentiation `x ^ e` (valid for `0 ≤ x`, fuel `bits` ≥ `log2 e + 1`). -/
def powUpGo (P : ℕ) : ℕ → ℚ → ℕ → ℚ
  | 0, _, _ => 1
  | _ + 1, _, 0 => 1
  | bits + 1, x, e =>
      let h := powUpGo P bits (rup (x * x) P) (e / 2)
      if e % 2 = 0 then h else rup (x * h) P

/-- Rounded-down binary exponentiation `x ^ e` (valid for `0 ≤ x`, fuel `bits` ≥ `log2 e + 1`). -/
def powLoGo (P : ℕ) : ℕ → ℚ → ℕ → ℚ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 1
  | bits + 1, x, e =>
      let h := powLoGo P bits (rdown (x * x) P) (e / 2)
      if e % 2 = 0 then h else rdown (x * h) P

def powUpQ (P : ℕ) (x : ℚ) (e : ℕ) : ℚ := powUpGo P 32 x e
def powLoQ (P : ℕ) (x : ℚ) (e : ℕ) : ℚ := powLoGo P 32 x e

/-- Exact integer ceiling over `2^128` for `Ψ1R n` and `Ψ2R n` (direct `O(1)` lookup without building a 256-entry list). -/
def p1HiQ (a n : ℕ) : ℚ := (p1N a n : ℚ) / 2 ^ 128
def p2HiQ (a n : ℕ) : ℚ := (p2N a n : ℚ) / 2 ^ 128

/-- Exact integer floor over `2^64` for `Ψ1R n = ((2^a)^n - (2^a - 1)^n) / (2^a)^n`. -/
def p1LoQ (a n : ℕ) : ℚ :=
  ((2 ^ 64 * ((2 ^ a) ^ n - (2 ^ a - 1) ^ n) / (2 ^ a) ^ n : ℕ) : ℚ) / 2 ^ 64

/-- Scaled moments (`× 2^(D - H)`) of `yM`, `yN`, `yZ = yM + yN` at count `n`, rounded to 64 bits. -/
def yM1Hi (D H k a n : ℕ) : ℚ := rup ((p1HiQ a n) ^ k * (2 : ℚ) ^ (D - H)) 64
def yM1Lo (D H k a n : ℕ) : ℚ := rdown ((p1LoQ a n) ^ k * (2 : ℚ) ^ (D - H)) 64
def yM2Hi (D H k a n : ℕ) : ℚ := rup ((p2HiQ a n) ^ k * (2 : ℚ) ^ (2 * (D - H))) 64
def yMMax (D H k a n : ℕ) : ℚ := rup (((n : ℚ) / 2 ^ a) ^ k * (2 : ℚ) ^ (D - H)) 64

def yN1Hi (D H k a n : ℕ) : ℚ := rup ((k : ℚ) * (p1HiQ a n) ^ (k - 1) * (2 : ℚ) ^ (D - H)) 64
def yN1Lo (D H k a n : ℕ) : ℚ := rdown ((k : ℚ) * (p1LoQ a n) ^ (k - 1) * (2 : ℚ) ^ (D - H)) 64
def yN2Hi (D H k a n : ℕ) : ℚ :=
  rup (((k : ℚ) * (p2HiQ a n) ^ (k - 1) +
        ((k * (k - 1) : ℕ) : ℚ) * (p1HiQ a n) ^ 2 * (p2HiQ a n) ^ (k - 2)) *
       (2 : ℚ) ^ (2 * (D - H))) 64
def yNMax (D H k a n : ℕ) : ℚ := rup ((k : ℚ) * ((n : ℚ) / 2 ^ a) ^ (k - 1) * (2 : ℚ) ^ (D - H)) 64

def yZ1Hi (D H k a n : ℕ) : ℚ := yM1Hi D H k a n + yN1Hi D H k a n
def yZ1Lo (D H k a n : ℕ) : ℚ := yM1Lo D H k a n + yN1Lo D H k a n
def yZ2Hi (D H k a n : ℕ) : ℚ :=
  rup (yM2Hi D H k a n +
    2 * (k : ℚ) * (p1HiQ a n) * (p2HiQ a n) ^ (k - 1) * (2 : ℚ) ^ (2 * (D - H)) +
    yN2Hi D H k a n) 64
def yZMax (D H k a n : ℕ) : ℚ := yMMax D H k a n + yNMax D H k a n

/-- Variable selector: `0 = P (yM)`, `1 = C (yN)`, `2 = Z (yM + yN)`. -/
def varM1Hi (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yM1Hi D H k a n else if var = 1 then yN1Hi D H k a n else yZ1Hi D H k a n

def varM1Lo (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yM1Lo D H k a n else if var = 1 then yN1Lo D H k a n else yZ1Lo D H k a n

def varM2Hi (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yM2Hi D H k a n else if var = 1 then yN2Hi D H k a n else yZ2Hi D H k a n

def varMax (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yMMax D H k a n else if var = 1 then yNMax D H k a n else yZMax D H k a n

/-- Poisson environment certificate (shared across all `x`-intervals; one for `exc`, one for `delta`). -/
structure PoisEnvCert where
  kMax : ℕ
  mu : ℚ
  jExp : ℕ
  sExp : ℕ
  jTail : ℕ
  pW : List ℚ         -- length 45: upper bounds on `poisW mu n` for `n = 0..44`
  pWLo : List ℚ       -- length 10: lower bounds on `poisW mu n` for `n = 0..9`
  pSmHi : ℚ
  pSmLo : ℚ
  pSm3Hi : ℚ          -- upper bound on `∑_{n<4} poisW mu n`
  pSm3Lo : ℚ          -- lower bound on `∑_{n<4} poisW mu n`
  tail : ℚ            -- Stirling upper bound on `Pr[Pois(2^b * mu) < N + kMax]`
  cells : List UCell
  cellP : List ℚ      -- upper bounds on `cellProb mu c`
  cellPLo : List ℚ    -- lower bounds on `cellProb mu c`
  restProb : ℚ        -- upper bound on `1 - ∑ cellProb`
  meanPTot : ℚ        -- upper bound on `poisIID mu (avgK (2^D * price)) 0`
  meanCTot : ℚ        -- upper bound on `poisIID mu (avgK (2^D * priceNear)) 0`
  restP : ℚ           -- upper bound on `2^D * restPrice`
  restC : ℚ           -- upper bound on `2^D * restNear`

def envPSmHi (env : PoisEnvCert) (c : UCell) : ℚ :=
  if c.1.isSome then env.pSm3Hi else env.pSmHi

def envPSmLo (env : PoisEnvCert) (c : UCell) : ℚ :=
  if c.1.isSome then env.pSm3Lo else env.pSmLo

/-- Precomputed per-cell conditional mean upper/lower bounds. -/
def cellMeanHi (D H b k a var : ℕ) (env : PoisEnvCert) (c : UCell) : ℚ :=
  let sm := ((List.range (smCutQ c)).map fun n => (env.pW.getD n 0 / envPSmLo env c) * varM1Hi D H k a var n).sum
  (n4OfQ c : ℚ) * varM1Hi D H k a var 4 +
    (c.2.1 : ℚ) * varM1Hi D H k a var 5 + (c.2.2.1 : ℚ) * varM1Hi D H k a var 6 +
    (c.2.2.2.1 : ℚ) * varM1Hi D H k a var 7 + (c.2.2.2.2 : ℚ) * varM1Hi D H k a var 8 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * sm

/-- Conditional mean upper bound with optional 5-cap (`isCap5 = true` replaces `n ∈ {6, 7, 8}` means by `yMMax 5`). -/
def cellMeanHiCap5 (D H b k a var : ℕ) (isCap5 : Bool) (env : PoisEnvCert) (c : UCell) : ℚ :=
  let sm := ((List.range (smCutQ c)).map fun n => (env.pW.getD n 0 / envPSmLo env c) * varM1Hi D H k a var n).sum
  let cap := isCap5 && decide (var = 0)
  let m6 := if cap then yMMax D H k a 5 else varM1Hi D H k a var 6
  let m7 := if cap then yMMax D H k a 5 else varM1Hi D H k a var 7
  let m8 := if cap then yMMax D H k a 5 else varM1Hi D H k a var 8
  (n4OfQ c : ℚ) * varM1Hi D H k a var 4 +
    (c.2.1 : ℚ) * varM1Hi D H k a var 5 + (c.2.2.1 : ℚ) * m6 +
    (c.2.2.2.1 : ℚ) * m7 + (c.2.2.2.2 : ℚ) * m8 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * sm

def cellMeanLo (D H b k a var : ℕ) (env : PoisEnvCert) (c : UCell) : ℚ :=
  let sm := ((List.range (smCutQ c)).map fun n => (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo D H k a var n).sum
  (n4OfQ c : ℚ) * varM1Lo D H k a var 4 +
    (c.2.1 : ℚ) * varM1Lo D H k a var 5 + (c.2.2.1 : ℚ) * varM1Lo D H k a var 6 +
    (c.2.2.2.1 : ℚ) * varM1Lo D H k a var 7 + (c.2.2.2.2 : ℚ) * varM1Lo D H k a var 8 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * sm

/-- Verify a `PoisEnvCert`. -/
def checkPoisEnv (D H b k a N : ℕ) (env : PoisEnvCert) : Bool :=
  let S := N + env.kMax
  let m := S - 1
  let lam := (2 ^ b : ℚ) * env.mu
  let delta := lam - (m : ℚ)
  let eLo := delta * delta / (2 * (m : ℚ)) - delta * delta * delta / (3 * (m : ℚ) * (m : ℚ))
  let cellSumP := env.cellPLo.sum
  let sumP := ((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi D H k a n).sum
  let sumC := ((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi D H k a n).sum
  let tail44 := env.pW.getD 44 0 / (1 - env.mu / 45)
  let cellsMeanPLo := (env.cells.zip env.cellPLo).map (fun p => p.2 * cellMeanLo D H b k a 0 env p.1) |>.sum
  let cellsMeanCLo := (env.cells.zip env.cellPLo).map (fun p => p.2 * cellMeanLo D H b k a 1 env p.1) |>.sum
  decide (0 < env.mu) &&
  decide (env.mu < 45) &&
  decide (env.mu < (2 : ℚ) ^ env.sExp) &&
  decide (2 ^ b < 2 ^ 32) &&
  decide (2 ≤ S) &&
  decide (0 < delta) &&
  decide (0 ≤ eLo) &&
  decide (0 < env.tail) &&
  decide (env.tail < 1) &&
  -- Stirling lower tail check: `lam^2 ≤ tail^2 * delta^2 * (628/100 * m) * expLow(eLo)^2`
  decide (lam * lam ≤ env.tail * env.tail * delta * delta * ((628 / 100 : ℚ) * (m : ℚ)) *
    (expLow eLo env.jTail 64) ^ 2) &&
  -- Poisson upper weights `pW[0..44]`
  decide (env.pW.length = 45) &&
  decide (env.pW.all fun x => decide (0 ≤ x)) &&
  decide (1 ≤ env.pW.getD 0 0 * expLow env.mu env.jExp 64) &&
  ((List.range 44).all fun n =>
    decide (env.pW.getD n 0 * env.mu ≤ ((n + 1 : ℕ) : ℚ) * env.pW.getD (n + 1) 0)) &&
  -- Poisson lower weights `pWLo[0..9]`
  decide (env.pWLo.length = 10) &&
  decide (env.pWLo.all fun x => decide (0 ≤ x)) &&
  decide (env.pWLo.getD 0 0 * expUp env.mu env.sExp 128 ≤ 1) &&
  ((List.range 9).all fun n =>
    decide (((n + 1 : ℕ) : ℚ) * env.pWLo.getD (n + 1) 0 ≤ env.pWLo.getD n 0 * env.mu)) &&
  -- Small-count probability sums (`n < 5` and `n < 4`)
  decide (((List.range 5).map fun n => env.pW.getD n 0).sum ≤ env.pSmHi) &&
  decide (env.pSmLo ≤ ((List.range 5).map fun n => env.pWLo.getD n 0).sum) &&
  decide (0 < env.pSmLo) &&
  decide (env.pSmHi ≤ 1) &&
  decide (((List.range 4).map fun n => env.pW.getD n 0).sum ≤ env.pSm3Hi) &&
  decide (env.pSm3Lo ≤ ((List.range 4).map fun n => env.pWLo.getD n 0).sum) &&
  decide (0 < env.pSm3Lo) &&
  decide (env.pSm3Hi ≤ 1) &&
  -- Cells pairwise disjointness and probability bounds
  checkCellsDisjoint env.cells &&
  decide (env.cellP.length = env.cells.length) &&
  decide (env.cellPLo.length = env.cells.length) &&
  ((List.range env.cells.length).all fun i =>
    let c := env.cells.getD i defUCell
    let n4 := n4OfQ c
    let cnt : ℚ := (cellCountQ (2 ^ b) c : ℚ)
    let pHi := cnt * env.pW.getD 4 0 ^ n4 * env.pW.getD 5 0 ^ c.2.1 * env.pW.getD 6 0 ^ c.2.2.1 *
      env.pW.getD 7 0 ^ c.2.2.2.1 * env.pW.getD 8 0 ^ c.2.2.2.2 *
      powUpQ 128 (envPSmHi env c) (2 ^ b - cellSumQ c)
    let pLo := cnt * env.pWLo.getD 4 0 ^ n4 * env.pWLo.getD 5 0 ^ c.2.1 * env.pWLo.getD 6 0 ^ c.2.2.1 *
      env.pWLo.getD 7 0 ^ c.2.2.2.1 * env.pWLo.getD 8 0 ^ c.2.2.2.2 *
      powLoQ 128 (envPSmLo env c) (2 ^ b - cellSumQ c)
    decide (cellSumQ c ≤ 2 ^ b) &&
    decide (0 ≤ env.cellPLo.getD i 0) &&
    decide (env.cellPLo.getD i 0 ≤ pLo) &&
    decide (pHi ≤ env.cellP.getD i 0)) &&
  -- Rest probability and global/rest means
  decide (0 ≤ env.restProb) &&
  decide (1 - cellSumP ≤ env.restProb) &&
  decide ((2 ^ b : ℚ) * (sumP + tail44 * (2 : ℚ) ^ (D - H)) ≤ env.meanPTot) &&
  decide ((2 ^ b : ℚ) * (sumC + tail44 * (k : ℚ) * (2 : ℚ) ^ (D - H)) ≤ env.meanCTot) &&
  decide (0 ≤ env.restP) &&
  decide (env.meanPTot - cellsMeanPLo ≤ env.restP) &&
  decide (0 ≤ env.restC) &&
  decide (env.meanCTot - cellsMeanCLo ≤ env.restC)

/-- Leaf witness for a single-cell hinge `E[(Y - thr)_+]` or tail probability `Pr[Y > thr]` bound.
- `mode = 0`: trivial bound (`cellMeanHiCap5` for hinge, `1` for prob)
- `mode = 1`: positive-tail Chernoff (`t > 0`), using `ClassLaw (T = 4)` on `n ∈ 4..8` when `var = 0` (and `yMMax 5` cap on `n ∈ 6..8` when `isCap5`), quadratic MGF otherwise
- `mode = 2`: negative-tail Chernoff (`t > 0`, hinge only), using `avgN_classLaw_antitone (T = 4)` on `n ∈ 4..8` when `var = 0` (and `1` on `n ∈ 6..8` when `isCap5`) -/
structure ChernoffLeaf where
  mode : ℕ
  t : ℚ
  sM : ℕ          -- squaring steps for `expUp` in MGF
  jE : ℕ          -- series terms for `expLow` in Chernoff denominator / antitone ClassLaw
  mSm : ℚ         -- bound on `smAvg (exp(±t * y_sc))`
  m4 : ℚ          -- bound on `avgN (exp(±t * y_sc)) 4 0` (used only when `n4OfQ c > 0`)
  m6 : ℚ
  m7 : ℚ
  m8 : ℚ
  m9 : ℚ
  negVal : ℚ      -- only used in `mode = 2`: upper bound on `E[(thr - Y)_+]`
  val : ℚ         -- claimed upper bound

/-- Single-cell Chernoff certificate: either a direct `leaf` or a 4-bucket `ClassLaw` `split5`
on a cell `c = (n4?, 1, 0, 0, 0)` (conditioning on the `n = 5` bin's collision weight `w ∈ {0, 1, 2, ≥ 3}`). -/
inductive ChernoffCert where
  | leaf (c : ChernoffLeaf)
  | split5 (s0 s1 s2 s3 : ChernoffLeaf) (val : ℚ)

def ChernoffCert.val : ChernoffCert → ℚ
  | .leaf c => c.val
  | .split5 _ _ _ _ v => v

def defChernoffLeaf : ChernoffLeaf := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def defChernoff : ChernoffCert := .leaf defChernoffLeaf

/-- Quadratic positive MGF upper bound at count `n` (`n ≤ 4` or `var ≠ 0`):
`1 + t * m1 + ((expUp(t * ymax) - 1 - t * ymax) / ymax^2) * m2`, returning excess above `1`. -/
def quadPosExcess (D H k a var n sM : ℕ) (t : ℚ) : ℚ :=
  if n = 0 then 0
  else
    let ym := varMax D H k a var n
    let e := expUp (t * ym) sM 128
    let a2 := (e - 1 - t * ym) / (ym * ym)
    rup (t * varM1Hi D H k a var n + a2 * varM2Hi D H k a var n) 64

/-- ClassLaw (`T = 4`) positive MGF upper bound on `avgN (exp(t * yM_sc)) n 0` for `n ∈ 5..8`. -/
def classLawPosMGF (D H k a n sM : ℕ) (t : ℚ) : ℚ :=
  let den : ℚ := ((2 ^ a : ℚ) ^ (n * k))
  let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  let s1 := ((lawStates 4).map fun p =>
    (lawWt k a n p.1 p.2 : ℚ) * expUp (t * (lawY k n p.1 p.2 : ℚ) * sc) sM 64).sum
  let rem : ℚ := (((2 ^ a) ^ (n * k) - lawMass k a n 4 : ℕ) : ℚ)
  let eT := expUp (t * (lawY k n 4 0 : ℚ) * sc) sM 64
  rup ((s1 + rem * eT) / den) 64

/-- Quadratic negative MGF deficit `1 - avgN (exp(-t * y_sc)) n ≥ max(0, t * m1Lo - t^2/2 * m2Hi)`. -/
def quadNegDeficit (D H k a var n : ℕ) (t : ℚ) : ℚ :=
  if n = 0 then 0
  else
    let d := t * varM1Lo D H k a var n - (t * t / 2) * varM2Hi D H k a var n
    if d ≤ 0 then 0 else rdown d 64

/-- Antitone ClassLaw (`T = 4`) negative MGF upper bound on `avgN (exp(-t * yM_sc)) n 0` for `n ∈ 5..8`. -/
def classLawNegMGF (D H k a n jE : ℕ) (t : ℚ) : ℚ :=
  let den : ℚ := ((2 ^ a : ℚ) ^ (n * k))
  let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  let s1 := ((List.range 4).map fun w =>
    (lawWt k a n w 0 : ℚ) / expLow (t * (lawY k n w 0 : ℚ) * sc) jE 64).sum
  let mass0 := ((List.range 4).map fun w => lawWt k a n w 0).sum
  let rem : ℚ := (((2 ^ a) ^ (n * k) - mass0 : ℕ) : ℚ)
  rup ((s1 + rem) / den) 64

/-- ClassLaw (`T = 4`) upper bound on `avgN (fun Xs => (varMark 0 Xs - thr)_+) n 0` for `n ≥ 2`. -/
def classLawHinge (D H k a n : ℕ) (thr : ℚ) : ℚ :=
  let den : ℚ := ((2 ^ a : ℚ) ^ (n * k))
  let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  let hinge (y : ℚ) : ℚ := if y ≤ thr then 0 else y - thr
  let s1 := ((lawStates 4).map fun p =>
    (lawWt k a n p.1 p.2 : ℚ) * hinge ((lawY k n p.1 p.2 : ℚ) * sc)).sum
  let rem : ℚ := (((2 ^ a) ^ (n * k) - lawMass k a n 4 : ℕ) : ℚ)
  let hT := hinge ((lawY k n 4 0 : ℚ) * sc)
  rup ((s1 + rem * hT) / den) 64

/-- Check a `ChernoffLeaf` on cell `c` for variable `var`, optional 5-cap `isCap5`, threshold `thr`, and `isHinge` flag. -/
def checkChernoffLeaf (D H b k a var : ℕ) (isCap5 : Bool) (env : PoisEnvCert) (c : UCell) (thr : ℚ) (isHinge : Bool)
    (ch : ChernoffLeaf) : Bool :=
  let n4 := n4OfQ c
  let Ksm := smCutQ c
  let cap := isCap5 && decide (var = 0)
  decide (0 ≤ ch.val) &&
  if ch.mode = 0 then
    if isHinge then decide (cellMeanHiCap5 D H b k a var isCap5 env c ≤ ch.val)
    else decide (1 ≤ ch.val)
  else if ch.mode = 1 then
    let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
    let okArgs :=
      decide (0 < ch.t) &&
      decide (0 ≤ thr) &&
      ((List.range 5).all fun n => decide (ch.t * varMax D H k a var n < (2 : ℚ) ^ ch.sM)) &&
      (if var = 0 then
        (n4 = 0 || decide (ch.t * (lawY k 4 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
        (c.2.1 = 0 || decide (ch.t * (lawY k 5 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
        (if isCap5 then
          ((c.2.2.1 = 0 && c.2.2.2.1 = 0 && c.2.2.2.2 = 0) ||
            decide (ch.t * yMMax D H k a 5 < (2 : ℚ) ^ ch.sM))
        else
          (c.2.2.1 = 0 || decide (ch.t * (lawY k 6 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
          (c.2.2.2.1 = 0 || decide (ch.t * (lawY k 7 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
          (c.2.2.2.2 = 0 || decide (ch.t * (lawY k 8 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)))
      else
        (c.2.1 = 0 || decide (ch.t * varMax D H k a var 5 < (2 : ℚ) ^ ch.sM)) &&
        (c.2.2.1 = 0 || decide (ch.t * varMax D H k a var 6 < (2 : ℚ) ^ ch.sM)) &&
        (c.2.2.2.1 = 0 || decide (ch.t * varMax D H k a var 7 < (2 : ℚ) ^ ch.sM)) &&
        (c.2.2.2.2 = 0 || decide (ch.t * varMax D H k a var 8 < (2 : ℚ) ^ ch.sM)))
    let smEx := ((List.range Ksm).map fun n =>
      (env.pW.getD n 0 / envPSmLo env c) * quadPosExcess D H k a var n ch.sM ch.t).sum
    let b4 := if var = 0 then classLawPosMGF D H k a 4 ch.sM ch.t else 1 + quadPosExcess D H k a var 4 ch.sM ch.t
    let b6 := if var = 0 then classLawPosMGF D H k a 5 ch.sM ch.t else 1 + quadPosExcess D H k a var 5 ch.sM ch.t
    let bCap := expUp (ch.t * yMMax D H k a 5) ch.sM 64
    let b7 := if cap then bCap else if var = 0 then classLawPosMGF D H k a 6 ch.sM ch.t else 1 + quadPosExcess D H k a var 6 ch.sM ch.t
    let b8 := if cap then bCap else if var = 0 then classLawPosMGF D H k a 7 ch.sM ch.t else 1 + quadPosExcess D H k a var 7 ch.sM ch.t
    let b9 := if cap then bCap else if var = 0 then classLawPosMGF D H k a 8 ch.sM ch.t else 1 + quadPosExcess D H k a var 8 ch.sM ch.t
    let mgfProd :=
      (if n4 = 0 then 1 else powUpQ 64 ch.m4 n4) *
      (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
      (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
      (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
      (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) *
      powUpQ 64 ch.mSm (2 ^ b - cellSumQ c)
    okArgs &&
    decide (0 ≤ ch.mSm) &&
    decide (1 + smEx ≤ ch.mSm) &&
    (n4 = 0 || (decide (0 ≤ ch.m4) && decide (b4 ≤ ch.m4))) &&
    (c.2.1 = 0 || (decide (0 ≤ ch.m6) && decide (b6 ≤ ch.m6))) &&
    (c.2.2.1 = 0 || (decide (0 ≤ ch.m7) && decide (b7 ≤ ch.m7))) &&
    (c.2.2.2.1 = 0 || (decide (0 ≤ ch.m8) && decide (b8 ≤ ch.m8))) &&
    (c.2.2.2.2 = 0 || (decide (0 ≤ ch.m9) && decide (b9 ≤ ch.m9))) &&
    if isHinge then
      decide (mgfProd ≤ ch.val * ch.t * expLow (ch.t * thr + 1) ch.jE 64)
    else
      decide (mgfProd ≤ ch.val * expLow (ch.t * thr) ch.jE 64)
  else if ch.mode = 2 && isHinge then
    let smDef := ((List.range Ksm).map fun n =>
      (env.pWLo.getD n 0 / envPSmHi env c) * quadNegDeficit D H k a var n ch.t).sum
    let b4 := if var = 0 then classLawNegMGF D H k a 4 ch.jE ch.t else 1 - quadNegDeficit D H k a var 4 ch.t
    let b6 := if var = 0 then classLawNegMGF D H k a 5 ch.jE ch.t else 1 - quadNegDeficit D H k a var 5 ch.t
    let b7 := if cap then 1 else if var = 0 then classLawNegMGF D H k a 6 ch.jE ch.t else 1 - quadNegDeficit D H k a var 6 ch.t
    let b8 := if cap then 1 else if var = 0 then classLawNegMGF D H k a 7 ch.jE ch.t else 1 - quadNegDeficit D H k a var 7 ch.t
    let b9 := if cap then 1 else if var = 0 then classLawNegMGF D H k a 8 ch.jE ch.t else 1 - quadNegDeficit D H k a var 8 ch.t
    let mgfProd :=
      (if n4 = 0 then 1 else powUpQ 64 ch.m4 n4) *
      (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
      (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
      (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
      (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) *
      powUpQ 64 ch.mSm (2 ^ b - cellSumQ c)
    let meanHi := cellMeanHiCap5 D H b k a var isCap5 env c
    decide (0 < ch.t) &&
    decide (0 ≤ thr) &&
    decide (0 ≤ ch.mSm) &&
    decide (1 - smDef ≤ ch.mSm) &&
    (n4 = 0 || (decide (0 ≤ ch.m4) && decide (b4 ≤ ch.m4))) &&
    (c.2.1 = 0 || (decide (0 ≤ ch.m6) && decide (b6 ≤ ch.m6))) &&
    (c.2.2.1 = 0 || (decide (0 ≤ ch.m7) && decide (b7 ≤ ch.m7))) &&
    (c.2.2.2.1 = 0 || (decide (0 ≤ ch.m8) && decide (b8 ≤ ch.m8))) &&
    (c.2.2.2.2 = 0 || (decide (0 ≤ ch.m9) && decide (b9 ≤ ch.m9))) &&
    decide (0 ≤ ch.negVal) &&
    -- `exp(t * thr - 1) / t * mgfProd ≤ negVal`: split `t * thr ≥ 1` vs `< 1` via `exp(t*thr) / (e * t)`!
    decide (ch.t * thr < (2 : ℚ) ^ ch.sM) &&
    decide (expUp (ch.t * thr) ch.sM 64 * mgfProd ≤ ch.negVal * ch.t * eLowQ) &&
    decide ((if meanHi ≤ thr then 0 else meanHi - thr) + ch.negVal ≤ ch.val)
  else false

/-- Check a `ChernoffCert` (`leaf` or 4-bucket `split5`) on cell `c`. -/
def checkChernoff (D H b k a var : ℕ) (isCap5 : Bool) (env : PoisEnvCert) (c : UCell) (thr : ℚ) (isHinge : Bool) :
    ChernoffCert → Bool
  | .leaf ch => checkChernoffLeaf D H b k a var isCap5 env c thr isHinge ch
  | .split5 s0 s1 s2 s3 val =>
      let c0 : UCell := (c.1, 0, 0, 0, 0)
      let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
      let den : ℚ := ((2 ^ a : ℚ) ^ (5 * k))
      let w0 : ℚ := (lawWt k a 5 0 0 : ℚ)
      let w1 : ℚ := ((lawWt k a 5 1 0 + lawWt k a 5 1 1 : ℕ) : ℚ)
      let w2 : ℚ := ((lawWt k a 5 2 0 + lawWt k a 5 2 1 + lawWt k a 5 2 2 : ℕ) : ℚ)
      let w3 : ℚ := (((2 ^ a) ^ (5 * k) - lawMass k a 5 3 : ℕ) : ℚ)
      let checkB (w : ℕ) (sw : ChernoffLeaf) : Bool :=
        let yw : ℚ := (lawY k 5 w 0 : ℚ) * sc
        decide (0 ≤ sw.val) &&
        if thr ≤ yw then
          if isHinge then decide ((yw - thr) + cellMeanHi D H b k a 0 env c0 ≤ sw.val)
          else decide (1 ≤ sw.val)
        else
          checkChernoffLeaf D H b k a 0 false env c0 (thr - yw) isHinge sw
      decide (var = 0) &&
      decide (c.2.1 = 1) && decide (c.2.2.1 = 0) && decide (c.2.2.2.1 = 0) && decide (c.2.2.2.2 = 0) &&
      decide (0 ≤ thr) &&
      decide (0 ≤ val) &&
      checkB 0 s0 && checkB 1 s1 && checkB 2 s2 && checkB 3 s3 &&
      decide ((w0 * s0.val + w1 * s1.val + w2 * s2.val + w3 * s3.val) / den ≤ val)

/-- A precomputed `bellmanDelta` threshold cut `(cellIdx, rEff, pCut)` on `envD.cells[cellIdx]`. -/
structure DeltaCandCert where
  cellIdx : ℕ
  rEff : ℚ
  pCut : ChernoffCert

def checkDeltaCand (D H b k a : ℕ) (envD : PoisEnvCert) (dc : DeltaCandCert) : Bool :=
  let c := envD.cells.getD dc.cellIdx defUCell
  decide (dc.cellIdx < envD.cells.length) &&
  decide (1 / (2 : ℚ) ^ 100 ≤ dc.rEff) &&
  decide (dc.rEff ≤ 1) &&
  decide (((k + 1 : ℕ) : ℚ) * (2 - dc.rEff) ≤ 1561 * dc.rEff) &&
  decide (((k + 1 : ℕ) : ℚ) * 2 ≤ (2 : ℚ) ^ D) &&
  decide (1561 * dc.rEff ≤ (2 : ℚ) ^ D) &&
  checkChernoff D H b k a 0 false envD c (2 - dc.rEff) false dc.pCut

/-- Monotone staircase credit for `bellmanDelta` over a cell's chosen `DeltaCandCert` indices. -/
def staircaseVal (uHi1 : ℚ) (jDel : ℕ) (deltaCands : List DeltaCandCert) (prevExp : ℚ) : List ℕ → ℚ
  | [] => 0
  | j :: rest =>
      let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
      let expF := 1 - 1 / expLow (uHi1 * (1561 * dc.rEff)) jDel 64
      let step := if prevExp ≤ expF then expF - prevExp else 0
      let keep := if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0
      step * keep + staircaseVal uHi1 jDel deltaCands (if prevExp ≤ expF then expF else prevExp) rest

/-- A precomputed threshold table of `ChernoffCert`s over all cells of `envExc`. -/
structure HingeTableCert where
  thr : ℚ
  certs : List ChernoffCert

def checkHingeTable (D H b k a var : ℕ) (isCap5 : Bool) (env : PoisEnvCert) (tab : HingeTableCert) : Bool :=
  decide (0 ≤ tab.thr) &&
  decide (tab.certs.length = env.cells.length) &&
  ((List.range env.cells.length).all fun i =>
    checkChernoff D H b k a var isCap5 env (env.cells.getD i defUCell) tab.thr true
      (tab.certs.getD i defChernoff))

/-- The cells `lo, …, lo + n - 1` of `checkHingeTable`. A certificate module checks a table in several
declarations (`checkHingeCells_append`, `hingeTables_one_of_cells`): the kernel then holds the terms of
fewer cells at once. -/
def checkHingeCells (D H b k a var : ℕ) (isCap5 : Bool) (env : PoisEnvCert) (tab : HingeTableCert) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun i =>
    checkChernoff D H b k a var isCap5 env (env.cells.getD i defUCell) tab.thr true
      (tab.certs.getD i defChernoff)

theorem checkHingeCells_append {D H b k a var : ℕ} {isCap5 : Bool} {env : PoisEnvCert} {tab : HingeTableCert}
    {lo m n : ℕ} (h₁ : checkHingeCells D H b k a var isCap5 env tab lo m = true)
    (h₂ : checkHingeCells D H b k a var isCap5 env tab (lo + m) n = true) :
    checkHingeCells D H b k a var isCap5 env tab lo (m + n) = true := by
  unfold checkHingeCells at *
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

/-- A one-table list passes `checkHingeTable` when its table passes the cell ranges `[0, n)`, `n` cells. -/
theorem hingeTables_one_of_cells {D H b k a var : ℕ} {isCap5 : Bool} {env : PoisEnvCert} {l : List HingeTableCert}
    (n : ℕ) (hl : l.length = 1) (hn : env.cells.length = n)
    (h0 : (decide (0 ≤ (l.getD 0 ⟨0, []⟩).thr) &&
      decide ((l.getD 0 ⟨0, []⟩).certs.length = n)) = true)
    (h : checkHingeCells D H b k a var isCap5 env (l.getD 0 ⟨0, []⟩) 0 n = true) :
    l.all (checkHingeTable D H b k a var isCap5 env) = true := by
  match l, hl with
  | [t], _ =>
    subst hn
    simp only [List.getD_cons_zero] at h0 h
    simp only [List.all_cons, List.all_nil, Bool.and_true, checkHingeTable, List.range_eq_range']
    unfold checkHingeCells at h
    rw [h0, h, Bool.true_and]

def checkProbTable (D H b k a var : ℕ) (env : PoisEnvCert) (tab : HingeTableCert) : Bool :=
  decide (0 ≤ tab.thr) &&
  decide (tab.certs.length = env.cells.length) &&
  ((List.range env.cells.length).all fun i =>
    checkChernoff D H b k a var false env (env.cells.getD i defUCell) tab.thr false
      (tab.certs.getD i defChernoff))

def checkProbCells (D H b k a var : ℕ) (env : PoisEnvCert) (tab : HingeTableCert) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun i =>
    checkChernoff D H b k a var false env (env.cells.getD i defUCell) tab.thr false
      (tab.certs.getD i defChernoff)

theorem checkProbCells_append {D H b k a var : ℕ} {env : PoisEnvCert} {tab : HingeTableCert}
    {lo m n : ℕ} (h₁ : checkProbCells D H b k a var env tab lo m = true)
    (h₂ : checkProbCells D H b k a var env tab (lo + m) n = true) :
    checkProbCells D H b k a var env tab lo (m + n) = true := by
  unfold checkProbCells at *
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

theorem probTables_one_of_cells {D H b k a var : ℕ} {env : PoisEnvCert} {l : List HingeTableCert}
    (n : ℕ) (hl : l.length = 1) (hn : env.cells.length = n)
    (h0 : (decide (0 ≤ (l.getD 0 ⟨0, []⟩).thr) &&
      decide ((l.getD 0 ⟨0, []⟩).certs.length = n)) = true)
    (h : checkProbCells D H b k a var env (l.getD 0 ⟨0, []⟩) 0 n = true) :
    l.all (checkProbTable D H b k a var env) = true := by
  match l, hl with
  | [t], _ =>
    subst hn
    simp only [List.getD_cons_zero] at h0 h
    simp only [List.all_cons, List.all_nil, Bool.and_true, checkProbTable, List.range_eq_range']
    unfold checkProbCells at h
    rw [h0, h, Bool.true_and]

/-- Per-cell probability tail certificate for `covFnW`: threshold `thr ≥ 0` and Chernoff bound on `Pr[P > thr]`. -/
structure CovCellCert where
  thr : ℚ
  cert : ChernoffCert

def checkCovCerts (D H b k a : ℕ) (env : PoisEnvCert) (covCerts : List CovCellCert) : Bool :=
  decide (covCerts.length = env.cells.length) &&
  ((List.range env.cells.length).all fun i =>
    let cc := covCerts.getD i ⟨0, defChernoff⟩
    decide (0 ≤ cc.thr) &&
    checkChernoff D H b k a 0 false env (env.cells.getD i defUCell) cc.thr false cc.cert)

def checkCovCells (D H b k a : ℕ) (env : PoisEnvCert) (covCerts : List CovCellCert) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun i =>
    let cc := covCerts.getD i ⟨0, defChernoff⟩
    decide (0 ≤ cc.thr) &&
    checkChernoff D H b k a 0 false env (env.cells.getD i defUCell) cc.thr false cc.cert

theorem checkCovCells_append {D H b k a : ℕ} {env : PoisEnvCert} {covCerts : List CovCellCert}
    {lo m n : ℕ} (h₁ : checkCovCells D H b k a env covCerts lo m = true)
    (h₂ : checkCovCells D H b k a env covCerts (lo + m) n = true) :
    checkCovCells D H b k a env covCerts lo (m + n) = true := by
  unfold checkCovCells at *
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

theorem checkCovCerts_of_cells {D H b k a : ℕ} {env : PoisEnvCert} {covCerts : List CovCellCert}
    (n : ℕ) (hn : env.cells.length = n) (hlen : covCerts.length = n)
    (h : checkCovCells D H b k a env covCerts 0 n = true) :
    checkCovCerts D H b k a env covCerts = true := by
  subst hn
  simp only [checkCovCerts, List.range_eq_range', hlen, decide_true, Bool.true_and]
  exact h

/-- Exact Multinomial `n ≥ 6` certificate for `excFn` (eliminates Poissonization inflation on `n ≥ 6`). -/
structure ExactN6Cert where
  pBin6 : ℚ      -- upper bound on `binW (1 / 2^b) (N + kMax) 6`
  pBin7 : ℚ      -- upper bound on `binW (1 / 2^b) (N + kMax) 7`
  pBin8Ge : ℚ    -- upper bound on `∑_{k ≥ 8} binW (1 / 2^b) (N + kMax) k`
  meanRest : ℚ   -- upper bound on `2^D * fresh U0 (avgMs (∑ l ∈ U0, κE * yM)) (N + kMax - 6) 0`
  price8Ge : ℚ   -- upper bound on `2^b * 2^D * ∑_{k ≥ 8} binW pM S k * E[price d | k_l0 = k]`

def checkExactN6 (D H b k a N kMax : ℕ) (n6 : ExactN6Cert) : Bool :=
  let S := N + kMax
  let M : ℕ := 2 ^ b
  let M1 : ℕ := M - 1
  let M2 : ℕ := M - 2
  let pM : ℚ := 1 / (M : ℚ)
  let qM : ℚ := (M1 : ℚ) / (M : ℚ)
  let r8 : ℚ := ((S - 8 : ℕ) : ℚ) / (9 * (M1 : ℚ))
  let pBin6Hi : ℚ := (chooseFast S 6 : ℚ) * pM ^ 6 * powUpQ 128 qM (S - 6)
  let pBin7Hi : ℚ := (chooseFast S 7 : ℚ) * pM ^ 7 * powUpQ 128 qM (S - 7)
  let pBin8Hi : ℚ := (chooseFast S 8 : ℚ) * pM ^ 8 * powUpQ 128 qM (S - 8)
  let R := S - 6
  let p0 : ℚ := 1 / (M1 : ℚ)
  let q0 : ℚ := (M2 : ℚ) / (M1 : ℚ)
  let r44 : ℚ := ((R - 44 : ℕ) : ℚ) / (45 * (M2 : ℚ))
  let sumRest : ℚ := ((List.range 44).map fun j =>
    let w := (chooseFast R j : ℚ) * p0 ^ j * (if j < 8 then powUpQ 128 q0 (R - j) else 1)
    w * yM1Hi D H k a j).sum
  let tailRest : ℚ := (chooseFast R 44 : ℚ) * p0 ^ 44 / (1 - r44) * (2 : ℚ) ^ (D - H)
  let r44M : ℚ := ((S - 44 : ℕ) : ℚ) / (45 * (M1 : ℚ))
  let sum8M : ℚ := ((List.range' 8 36).map fun j =>
    (chooseFast S j : ℚ) * pM ^ j * yM1Hi D H k a j).sum
  let tail44M : ℚ := (chooseFast S 44 : ℚ) * pM ^ 44 / (1 - r44M) * (2 : ℚ) ^ (D - H)
  decide (2 ≤ b) &&
  decide (50 ≤ S) &&
  decide (S < 2 ^ 32) &&
  decide (0 ≤ n6.pBin6) &&
  decide (pBin6Hi ≤ n6.pBin6) &&
  decide (0 ≤ n6.pBin7) &&
  decide (pBin7Hi ≤ n6.pBin7) &&
  decide (r8 < 1) &&
  decide (0 ≤ n6.pBin8Ge) &&
  decide (pBin8Hi / (1 - r8) ≤ n6.pBin8Ge) &&
  decide (r44 < 1) &&
  decide (0 ≤ n6.meanRest) &&
  decide ((M1 : ℚ) * (sumRest + tailRest) ≤ n6.meanRest) &&
  decide (r44M < 1) &&
  decide (0 ≤ n6.price8Ge) &&
  decide ((M : ℚ) * (sum8M + tail44M + n6.pBin8Ge * n6.meanRest) ≤ n6.price8Ge)

/-- Exact Multinomial `n ≥ 6` contribution to `excRat` (named helper to keep `checkInterval` small). -/
def excN6Val (D H b k a xLo : ℕ) (bStar bLoUb uLo binE : ℚ) (exactN6 : Option ExactN6Cert) : ℚ :=
  let S : ℚ := (2 : ℚ) ^ D
  match exactN6 with
  | none => 0
  | some n6 =>
      let h6 := classLawHinge D H k a 6 bStar + n6.meanRest
      let h7 := yM1Hi D H k a 7 + n6.meanRest
      let a6 := h6 / (S - bStar)
      let a7 := h7 / (S - bStar)
      let f6 :=
        let lin := (xLo : ℚ) * a6
        let expB := if (xLo : ℚ) * a6 / (1 - a6) < 16 then
            1 - 1 / expUp ((xLo : ℚ) * a6 / (1 - a6)) 12 64 else 1
        if lin ≤ expB then lin else expB
      let f7 :=
        let lin := (xLo : ℚ) * a7
        let expB := if (xLo : ℚ) * a7 / (1 - a7) < 16 then
            1 - 1 / expUp ((xLo : ℚ) * a7 / (1 - a7)) 12 64 else 1
        if lin ≤ expB then lin else expB
      let t8 :=
        if bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge ≤ uLo * n6.price8Ge then
          bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge
        else uLo * n6.price8Ge
      (bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * f6 + n6.pBin7 * f7) + t8 + binE) / (2 * uLo)

/-- Sanity check that `h6, h7 < S - bStar` when `exactN6 = some n6`. -/
def okExactN6 (D H k a : ℕ) (bStar S : ℚ) (exactN6 : Option ExactN6Cert) : Bool :=
  match exactN6 with
  | none => true
  | some n6 =>
      decide (classLawHinge D H k a 6 bStar + n6.meanRest < S - bStar) &&
      decide (yM1Hi D H k a 7 + n6.meanRest < S - bStar)

/-- Certificate for one `x`-interval `[xLo, xHi]`. -/
structure IntervalCert where
  xLo : ℕ
  xHi : ℕ
  useBellman : Bool
  useMulDelta : Bool
  excIdx : ℕ          -- index into `excTabs` (threshold `bStarSc`)
  nearIdx : ℕ         -- index into `nearTabs` (hinge at `P_1`, only used when `useBellman`)
  p1Idx : ℕ           -- index into `p1Tabs` (prob tail at `P_1`, only used when `useBellman`)
  bLo : ℚ             -- lower bound on `budget 0 xLo`
  bHi : ℚ             -- lower bound on `budget 0 xHi` (also used for `B_min ≤ (1-ν)*budget 0 xHi`)
  rCap : ℚ            -- `s_cap = rCap * bHi`
  jDel : ℕ            -- series terms for `expLow` in `bellmanDelta`
  candChoices : List (List ℕ)  -- per cell in `envDelta.cells`, staircase of indices into `deltaCands`

def checkInterval (D v H b k a N : ℕ) (envE envD : PoisEnvCert)
    (exactN6 : Option ExactN6Cert)
    (excTabs nearTabs p1Tabs : List HingeTableCert) (covCerts : List CovCellCert)
    (deltaCands : List DeltaCandCert) (iv : IntervalCert) : Bool :=
  let S : ℚ := (2 : ℚ) ^ D
  let uLo : ℚ := (iv.xLo : ℚ) / S
  let uHi : ℚ := (iv.xHi : ℚ) / S
  let Mscan := scanMb H b
  let lmaxHi := lmaxB H b iv.xHi
  let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
  let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
  let xlw := (iv.xHi : ℚ) * lwHi
  let binE := expUp (31 * xlw) 12 64 / (32 : ℚ) ^ (envE.kMax + 1)
  let binD := expUp (31 * xlw) 12 64 / (32 : ℚ) ^ (envD.kMax + 1)
  let excTab := excTabs.getD iv.excIdx ⟨0, []⟩
  let bStar := excTab.thr
  let cStar := bStar / (1 - bStar / S) - 1
  -- Upper bound on `budget 0 x` for `x ≥ xLo`: `budget 0 x ≤ (1 - uLo) * exp(-uLo) ≤ (1 - uLo) / expLow(uLo)`
  let bLoUb : ℚ := (1 - uLo) / expLow uLo 16 64
  -- Exc ratio
  let excCells := ((List.range envE.cells.length).map fun i =>
    let p := envE.cellP.getD i 0
    let h := (excTab.certs.getD i defChernoff).val
    let a0 := h / (S - bStar)
    let lin := (iv.xLo : ℚ) * a0
    let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then
        1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
    p * (if lin ≤ expB then lin else expB)).sum
  let excRest := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
  let excN6 : ℚ := excN6Val D H b k a iv.xLo bStar bLoUb uLo binE exactN6
  let excRat := ((bLoUb * excCells + excRest) / (1 - envE.tail) + binE) / (2 * uLo) + excN6
  -- Loss ratio `(1 - budget 0 x) / (2 * x * ν)`
  let lossRat := (1 - iv.bLo) / (2 * uLo)
  -- `gNew` and `x * ν * landing * wbar * price` terms (divided by `2 * x * ν`)
  let meanP_mul := envE.meanPTot / (1 - envE.tail) + S * binE
  let gNewRat := (lwHi / 2) * (meanP_mul * (1 + (if iv.useBellman then ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)))
  let price2Rat := (uHi * lwHi / 2) * meanP_mul
  -- Common `probeFactor` / `wMinOf` lower bounds on `[xLo, xHi]`
  let pfLo := 1 - 1 / (S - (iv.xHi : ℚ))
  let wMinArg := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
  let wMinLo := 1 / expUp wMinArg 4 64
  let covAQ : ℚ := (N : ℚ) / (2 : ℚ) ^ b + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
  let c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b)
  let l1Q : ℚ := covAQ + uHi * c1Q
  -- Common sanity checks
  let okCommon :=
    decide (1 ≤ iv.xLo) &&
    decide (iv.xLo ≤ iv.xHi) &&
    decide (2 * iv.xHi < 2 ^ D) &&
    decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ D) &&
    decide (xlw < 16) &&
    decide (wMinArg < 16) &&
    decide (iv.excIdx < excTabs.length) &&
    decide (0 ≤ bStar) && decide (bStar < S) &&
    decide (0 ≤ cStar) && decide (uLo * cStar < 16) &&
    (decide (cStar ≤ 1) || decide ((1 - uLo) * expUp (uLo * cStar) 4 64 ≤ 1)) &&
    -- `bLo ≤ budget 0 xLo` and `bHi ≤ (1 - 1/S) * budget 0 xHi` (via Bernoulli or `expUp`)
    decide (0 ≤ iv.bLo) &&
    (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
      (decide ((iv.xLo : ℚ) / (S - 1) < 16) &&
       decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 10 64 ≤ 1 - uLo))) &&
    decide (0 ≤ iv.bHi) &&
    (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
      (decide ((iv.xHi : ℚ) / (S - 1) < 16) &&
       decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 10 64 ≤ (1 - 1 / S) * (1 - uHi)))) &&
    -- All `a0 < 1` in `excCells` (and `a6, a7 < 1` when `exactN6.isSome`)
    ((List.range envE.cells.length).all fun i =>
      let h := (excTab.certs.getD i defChernoff).val
      decide (h < S - bStar)) &&
    okExactN6 D H k a bStar S exactN6
  -- Target upper bound on total ratio:
  -- `cHit = 1 - 2^32 / 2^D`, target is `(2*x + 2)*ν`, so we require ratio `≤ (1 - 2^(-40)) * (1 + 1 / xHi)`!
  let targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
  -- `hExtraRate` bound via `nearTab` (hinge at `P_1`) and `p1Tab` (prob tail at `P_1`)
  let nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
  let p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
  let useTabs := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
    decide (nearTab.thr = p1Tab.thr)
  let p1Thr := if useTabs then p1Tab.thr else 0
  let p1Hinge :=
    if useTabs then
      let nearCells := ((List.range envE.cells.length).map fun i =>
        envE.cellP.getD i 0 * (nearTab.certs.getD i defChernoff).val).sum
      (nearCells + envE.restP) / (1 - envE.tail) + S * binE
    else meanP_mul
  let p1Prob :=
    if useTabs then
      let p1Cells := ((List.range envE.cells.length).map fun i =>
        envE.cellP.getD i 0 * (p1Tab.certs.getD i defChernoff).val).sum
      (p1Cells + envE.restProb) / (1 - envE.tail) + binE
    else 1
  -- `covFnW` ratio via per-cell `covCerts`
  let covCells := ((List.range envE.cells.length).map fun i =>
    let p := envE.cellP.getD i 0
    let c := envE.cells.getD i defUCell
    let cc := covCerts.getD i ⟨0, defChernoff⟩
    let m := cellMeanHi D H b k a 0 envE c
    let lin := (covAQ / 2 + uHi * (c1Q + cc.thr) / 6) * (uHi * m) + cc.cert.val
    p * (if lin ≤ 1 then lin else 1)).sum
  let covRat := ((covCells + envE.restProb) / (1 - envE.tail) + binE) / 2
  if !iv.useBellman then
    -- Pure `RouteOnlyA` (`large_seedFree_boundOnlyA`): ZERO `covRat`, ZERO `hRat`, ZERO `nearDropRat`!
    okCommon &&
    decide (lossRat + excRat + gNewRat ≤ targetRat)
  else
    let ccArg := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    let ccLo := 1 / expUp ccArg 4 64
    let dcap := iv.bHi / 1561
    let sCap := iv.rCap * iv.bHi
    let hRat := (uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob) / 2
    -- `bellmanDelta` staircase lower bound on `envD.cells`!
    let okCands :=
      decide (iv.candChoices.length = envD.cells.length) &&
      ((List.range envD.cells.length).all fun i =>
        (iv.candChoices.getD i []).all fun j =>
          let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
          decide (j < deltaCands.length) && decide (dc.cellIdx = i) && decide (dc.rEff ≤ iv.rCap))
    let uHi1 : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S
    let dlbPois := ((List.range envD.cells.length).map fun i =>
      envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
        staircaseVal uHi1 iv.jDel deltaCands 0 (iv.candChoices.getD i [])).sum
    let dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    let dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * (((iv.xHi - 1 : ℕ) : ℚ) / S)))
    let dlbRat : ℚ :=
      if iv.useMulDelta then
        dlbPosRat / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD)
      else
        dlbPosRat - dcapRatHi * (envD.tail + binD)
    -- `cNearDrop` bound: `(2^32 / S) * (sCap + 3 * dcap) / 2`
    let nearDropRat := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
    okCommon &&
    decide (2 ≤ iv.xLo) &&
    decide (0 < iv.bHi) &&
    decide (0 ≤ iv.rCap) && decide (iv.rCap ≤ 1) &&
    decide (ccArg < 16) &&
    -- `BellmanParams`: `sCap + 3 * dcap ≤ (1/2) * (1 - ν) * pfLo * bHi` and `≤ pfLo * ccLo * bHi`
    decide (sCap + 3 * dcap ≤ (1 / 2 : ℚ) * (1 - 1 / S) * pfLo * iv.bHi) &&
    decide (sCap + 3 * dcap ≤ pfLo * ccLo * iv.bHi) &&
    -- `hExtraRate_le_capped` hypotheses (branch 1: `price < 3ν`; branch 2: `price ≤ P_1`)
    decide (covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap ≤ wMinLo * pfLo * iv.bHi) &&
    decide (covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap + wMinLo * pfLo * (3 * uHi) ≤ wMinLo * pfLo) &&
    decide (l1Q + uHi * p1Thr ≤ wMinLo * pfLo * iv.bHi) &&
    decide (l1Q + uHi * p1Thr + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo) &&
    okCands &&
    decide (0 ≤ dlbRat) &&
    decide (lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat)

/-- Verify that a list of intervals covers `[1, qCut]` contiguously. -/
def checkIntervalsCover (qCut : ℕ) : ℕ → List IntervalCert → Bool
  | cur, [] => decide (qCut < cur)
  | cur, iv :: rest =>
      decide (iv.xLo ≤ cur) && decide (cur ≤ iv.xHi) &&
      checkIntervalsCover qCut (iv.xHi + 1) rest

/-- Complete unified small-budget certificate covering `x ∈ [1, qCut]`. -/
structure UnifiedCert where
  qCut : ℕ
  envExc : PoisEnvCert
  envDelta : PoisEnvCert
  exactN6 : Option ExactN6Cert
  excTabs : List HingeTableCert
  nearTabs : List HingeTableCert
  p1Tabs : List HingeTableCert
  covCerts : List CovCellCert
  deltaCands : List DeltaCandCert
  intervals : List IntervalCert

def checkUnifiedCert (D v H b k a N : ℕ) (cert : UnifiedCert) : Bool :=
  decide (H ≤ D) &&
  decide (4 ≤ k) &&
  decide (1 ≤ cert.qCut) &&
  checkPoisEnv D H b k a N cert.envExc &&
  checkPoisEnv D H b k a N cert.envDelta &&
  (match cert.exactN6 with | none => true | some n6 => checkExactN6 D H b k a N cert.envExc.kMax n6) &&
  cert.excTabs.all (checkHingeTable D H b k a 0 cert.exactN6.isSome cert.envExc) &&
  cert.nearTabs.all (checkHingeTable D H b k a 0 false cert.envExc) &&
  cert.p1Tabs.all (checkProbTable D H b k a 0 cert.envExc) &&
  checkCovCerts D H b k a cert.envExc cert.covCerts &&
  cert.deltaCands.all (checkDeltaCand D H b k a cert.envDelta) &&
  checkIntervalsCover cert.qCut 1 cert.intervals &&
  cert.intervals.all (checkInterval D v H b k a N cert.envExc cert.envDelta cert.exactN6
    cert.excTabs cert.nearTabs cert.p1Tabs cert.covCerts cert.deltaCands)

theorem list_all_append {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h₁ : l₁.all p = true) (h₂ : l₂.all p = true) : (l₁ ++ l₂).all p = true := by
  simp [List.all_append, h₁, h₂]

theorem checkUnifiedCert_of_parts {D v H b k a N : ℕ} {cert : UnifiedCert}
    (hH : H ≤ D) (hk : 4 ≤ k) (hq : 1 ≤ cert.qCut)
    (hEnvE : checkPoisEnv D H b k a N cert.envExc = true)
    (hEnvD : checkPoisEnv D H b k a N cert.envDelta = true)
    (hN6 : (match cert.exactN6 with | none => true | some n6 => checkExactN6 D H b k a N cert.envExc.kMax n6) = true)
    (hExc : cert.excTabs.all (checkHingeTable D H b k a 0 cert.exactN6.isSome cert.envExc) = true)
    (hNear : cert.nearTabs.all (checkHingeTable D H b k a 0 false cert.envExc) = true)
    (hP1 : cert.p1Tabs.all (checkProbTable D H b k a 0 cert.envExc) = true)
    (hCovCerts : checkCovCerts D H b k a cert.envExc cert.covCerts = true)
    (hDC : cert.deltaCands.all (checkDeltaCand D H b k a cert.envDelta) = true)
    (hCov : checkIntervalsCover cert.qCut 1 cert.intervals = true)
    (hIvs : cert.intervals.all (checkInterval D v H b k a N cert.envExc cert.envDelta cert.exactN6
      cert.excTabs cert.nearTabs cert.p1Tabs cert.covCerts cert.deltaCands) = true) :
    checkUnifiedCert D v H b k a N cert = true := by
  simp [checkUnifiedCert, hH, hk, hq, hEnvE, hEnvD, hN6, hExc, hNear, hP1, hCovCerts, hDC, hCov, hIvs]

end leanSphincs.Security.Unified
