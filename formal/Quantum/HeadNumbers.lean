module

public import Quantum.HeadAssembly

@[expose] public section

/-!
# The head term at Keccak's sizes

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), the payload-keyed head cells: the numbers.
The head term of the table-level hybrid (`rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate'`,
`Quantum/HeadAssembly.lean`) is, per inner permutation and call, `|MasterSeed| · |Coins| ·
headRate + |Coins|`. At Keccak's sizes the head rate is `10 · 2^-144` (`headRate_eq`); with
`|MasterSeed| = 2^256`, the head term is `|DecomposedTable| · |Coins| · N · (10 · 2^-144 +
2^-256)` (`rpow_inv_two_card_nsmul_sum_gameLaw_le_headNumeric`). The coins failing the non-head
condition are not charged here: they are not admissible, and their fraction (at most
`honestRoundBound / 2^144`) enters the hybrid once, as a bad fraction
(`Quantum/AdmissibleFraction.lean`). So the round bound `honestRoundBound ≤ 2^88` does not enter
the per-call term.

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal NNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-- **The head rate at Keccak's sizes**: `10 · 2^-144`. -/
theorem headRate_eq : headRate = 10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
  rw [headRate, digestBits_eq]

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- **The hybrid over the decomposed tables, the head term at Keccak's sizes**:
`|DecomposedTable| · |Coins| · N · (10 · 2^-144 + 2^-256)`. -/
theorem rpow_inv_two_card_nsmul_sum_gameLaw_le_headNumeric {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    (Fintype.card Coins • ∑ θ, gameLaw θ A {true}) ^ (2⁻¹ : ℝ) ≤
      (∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) ^ (2⁻¹ : ℝ) +
      2 * (N * (Fintype.card DecomposedTable * (N * (sourceRate K * Fintype.card Coins)) +
        Fintype.card DecomposedTable * (Fintype.card Coins *
          (N * (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹))))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate' A K hsign hN).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (add_le_add le_rfl ?_)) (by norm_num))))
  have hcard : (Fintype.card DecomposedTable : ℝ≥0∞) =
      Fintype.card (SpongeKeys RateBits CapacityBits) *
        (Fintype.card (Equiv.Perm SpongeState) * Fintype.card MasterSeed) := by
    rw [show Fintype.card DecomposedTable = Fintype.card (SpongeKeys RateBits CapacityBits) *
      (Fintype.card (Equiv.Perm SpongeState) * Fintype.card MasterSeed) by
        rw [Fintype.card_prod, Fintype.card_prod]]
    push_cast
    rfl
  have hseed : (Fintype.card MasterSeed : ℝ≥0∞) = 2 ^ 256 := by
    rw [card_masterSeed, Nat.cast_pow, Nat.cast_ofNat]
  have hkey : ∀ M x : ℝ≥0∞, M ≠ 0 → M ≠ ⊤ →
      M * Fintype.card Coins * x + Fintype.card Coins = M * Fintype.card Coins * (x + M⁻¹) :=
    fun M x hM0 hMtop ↦ by
      rw [mul_add, mul_comm M (Fintype.card Coins : ℝ≥0∞), mul_assoc _ M M⁻¹,
        ENNReal.mul_inv_cancel hM0 hMtop, mul_one]
  refine le_of_eq ?_
  calc (Fintype.card (SpongeKeys RateBits CapacityBits) : ℝ≥0∞) *
        (Fintype.card (Equiv.Perm SpongeState) * (N * (Fintype.card MasterSeed *
          (headRate * Fintype.card Coins) + Fintype.card Coins)))
      = Fintype.card (SpongeKeys RateBits CapacityBits) *
        (Fintype.card (Equiv.Perm SpongeState) * (N * (Fintype.card MasterSeed *
          Fintype.card Coins * (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹) + Fintype.card Coins))) := by
        rw [headRate_eq]
        ring
    _ = Fintype.card DecomposedTable * (Fintype.card Coins *
          (N * (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹))) := by
        rw [hcard, hseed, hkey (2 ^ 256) _ (pow_ne_zero _ two_ne_zero)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
        generalize (2 : ℝ≥0∞) ^ 256 = M
        ring

end SufCma

end leanSphincs.Quantum

end
