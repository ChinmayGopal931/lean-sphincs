module

public import Proof.Quantum.Curves.Budget

@[expose] public section

/-!
# Evaluated dyadic tables: Qrom

**Scalar evaluations of `curve`, not win claims.** For each mode and profile, the curve at the
direct counts `q = 0, 2^30, 2^40, 2^50, 2^60, 2^64` (`direct`) and at `2q` (`coherent`, the
choice-register compilation doubling the count). Each entry is an upper bound `m / 2^k` with
`512 ≤ m < 1024`, obtained from `raw_le_num` (the scan term bounded through one integer inequality
at resolution `2^-100`) and an exact rational comparison. Columns: the count passed to `curve`
(`2^31` is the coherent `2 · 2^30`, and so on). Values (`≈`, rounded up):

| mode, profile | 0 | 2^30 | 2^31 | 2^40 | 2^41 | 2^50 | 2^51 | 2^60 | 2^61 | 2^64 | 2^65 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Qrom automated | 1.39e-14 | 1.39e-14 | 1.39e-14 | 1.45e-14 | 1.51e-14 | 4.62e-12 | 1.61e-11 | 2.97e-06 | 1.18e-05 | 0.000751 | 0.003 |
| Qrom standard | 1.93e-13 | 1.93e-13 | 1.93e-13 | 1.98e-13 | 2.02e-13 | 1.21e-11 | 3.43e-11 | 3.12e-06 | 1.22e-05 | 0.00076 | 0.00303 |
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Curves

open Spec Stopped


namespace Qrom

theorem automated_direct_0 : curve .automated (0) ≤ 1001 / 2 ^ 56 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 4503599627370496 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_direct_30 : curve .automated (2 ^ 30) ≤ 1001 / 2 ^ 56 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 4503633986977793 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_coherent_30 : curve .automated (2 * 2 ^ 30) ≤ 1001 / 2 ^ 56 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 4503668346322952 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_direct_40 : curve .automated (2 ^ 40) ≤ 522 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 4538647623875281 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_coherent_40 : curve .automated (2 * 2 ^ 40) ≤ 544 / 2 ^ 55 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 4573427041482764 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_direct_50 : curve .automated (2 ^ 50) ≤ 650 / 2 ^ 47 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 18568816959140892 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_coherent_50 : curve .automated (2 * 2 ^ 50) ≤ 565 / 2 ^ 45 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 25871210194355137 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_direct_60 : curve .automated (2 ^ 60) ≤ 798 / 2 ^ 28 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 576478344221040640 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_coherent_60 : curve .automated (2 * 2 ^ 60) ≤ 794 / 2 ^ 26 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 815251053542441973 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_direct_64 : curve .automated (2 ^ 64) ≤ 788 / 2 ^ 20 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 2305847407256010760 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem automated_coherent_64 : curve .automated (2 * 2 ^ 64) ≤ 787 / 2 ^ 18 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 3260957566220224620 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_0 : curve .standard (0) ≤ 869 / 2 ^ 52 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 1630477228166597777 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_30 : curve .standard (2 ^ 30) ≤ 870 / 2 ^ 52 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 1630489667673192908 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_coherent_30 : curve .standard (2 * 2 ^ 30) ≤ 870 / 2 ^ 52 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 1630502107084883946 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_40 : curve .standard (2 ^ 40) ≤ 890 / 2 ^ 52 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 1643165958276311897 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_coherent_40 : curve .standard (2 * 2 ^ 40) ≤ 910 / 2 ^ 52 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 1655757452438728717 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_50 : curve .standard (2 ^ 50) ≤ 850 / 2 ^ 46 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 6722629831895189191 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_coherent_50 : curve .standard (2 * 2 ^ 50) ≤ 603 / 2 ^ 44 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 9366378580956700131 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_60 : curve .standard (2 ^ 60) ≤ 837 / 2 ^ 28 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 208707454159815990879 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_coherent_60 : curve .standard (2 * 2 ^ 60) ≤ 821 / 2 ^ 26 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 295152408744620982263 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_direct_64 : curve .standard (2 ^ 64) ≤ 797 / 2 ^ 20 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 834805933082697695680 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

theorem standard_coherent_64 : curve .standard (2 * 2 ^ 64) ≤ 794 / 2 ^ 18 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 1180592746616781275648 (by norm_num [limit])).trans ?_
  simp only [envelope, Profile.limit]
  ennreal_num

end Qrom


end leanSphincs.QuantumGame.Curves
