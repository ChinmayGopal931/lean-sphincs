module

public import Proof.Quantum.Curves.Budget

@[expose] public section

/-!
# Evaluated dyadic tables: Qrpm

**Scalar evaluations of `curve`, not win claims.** For each mode and profile, the curve at the
direct counts `q = 0, 2^30, 2^40, 2^50, 2^60, 2^64` (`direct`) and at `2q` (`coherent`, the
choice-register compilation doubling the count). Each entry is an upper bound `m / 2^k` with
`512 ≤ m < 1024`, obtained from `raw_le_num` (the scan term bounded through one integer inequality
at resolution `2^-100`) and an exact rational comparison. Columns: the count passed to `curve`
(`2^31` is the coherent `2 · 2^30`, and so on). Values (`≈`, rounded up):

| mode, profile | 0 | 2^30 | 2^31 | 2^40 | 2^41 | 2^50 | 2^51 | 2^60 | 2^61 | 2^64 | 2^65 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Qrpm automated | 3.46e-13 | 3.46e-13 | 3.46e-13 | 3.77e-13 | 4.11e-13 | 3.93e-10 | 1.41e-09 | 0.000288 | 0.00115 | 0.0729 | 0.292 |
| Qrpm standard | 3.51e-12 | 3.51e-12 | 3.51e-12 | 3.72e-12 | 3.94e-12 | 7.64e-10 | 2.29e-09 | 0.000257 | 0.00101 | 0.0634 | 0.252 |
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Curves

open Spec Stopped


namespace Qrpm

theorem automated_direct_0 : curve .automated (0) ≤ 778 / 2 ^ 51 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 18014398509481984 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_direct_30 : curve .automated (2 ^ 30) ≤ 778 / 2 ^ 51 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 18014810821623916 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_coherent_30 : curve .automated (2 * 2 ^ 30) ≤ 778 / 2 ^ 51 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 18015223124329312 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_direct_40 : curve .automated (2 ^ 40) ≤ 850 / 2 ^ 51 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 18431775846650412 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_coherent_40 : curve .automated (2 * 2 ^ 40) ≤ 925 / 2 ^ 51 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 18839908918673260 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_direct_50 : curve .automated (2 ^ 50) ≤ 864 / 2 ^ 41 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 126100789566373888 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_coherent_50 : curve .automated (2 * 2 ^ 50) ≤ 777 / 2 ^ 39 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 177421249304775759 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_direct_60 : curve .automated (2 ^ 60) ≤ 603 / 2 ^ 21 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 3993877873442382678 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_coherent_60 : curve .automated (2 * 2 ^ 60) ≤ 601 / 2 ^ 19 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 5648167527383694679 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_direct_64 : curve .automated (2 ^ 64) ≤ 597 / 2 ^ 13 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 15975359141792634705 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem automated_coherent_64 : curve .automated (2 * 2 ^ 64) ≤ 597 / 2 ^ 11 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .automated _ 22592562380127698867 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_0 : curve .standard (0) ≤ 988 / 2 ^ 48 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 6521908912666391107 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_30 : curve .standard (2 ^ 30) ≤ 988 / 2 ^ 48 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 6522058185606692247 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_coherent_30 : curve .standard (2 * 2 ^ 30) ≤ 988 / 2 ^ 48 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 6522207455130602411 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_40 : curve .standard (2 ^ 40) ≤ 524 / 2 ^ 47 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 6673015649524185085 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_coherent_40 : curve .standard (2 * 2 ^ 40) ≤ 554 / 2 ^ 47 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 6820775604905358236 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_50 : curve .standard (2 ^ 50) ≤ 840 / 2 ^ 40 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 45653362388664737744 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_coherent_50 : curve .standard (2 * 2 ^ 50) ≤ 630 / 2 ^ 38 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 64233353477117936237 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_60 : curve .standard (2 ^ 60) ≤ 538 / 2 ^ 21 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 1445938241301512516584 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_coherent_60 : curve .standard (2 * 2 ^ 60) ≤ 531 / 2 ^ 19 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 2044855070664020667222 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_direct_64 : curve .standard (2 ^ 64) ≤ 519 / 2 ^ 13 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 5783697807898663011683 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

theorem standard_coherent_64 : curve .standard (2 * 2 ^ 64) ≤ 517 / 2 ^ 11 := by
  rw [curve_eq _ (by norm_num)]
  refine (raw_le_num .standard _ 8179381280444611633371 (by norm_num [limit])).trans ?_
  simp only [envelope, freshCoeff, Profile.limit]
  ennreal_num

end Qrpm


end leanSphincs.QuantumGame.Curves
