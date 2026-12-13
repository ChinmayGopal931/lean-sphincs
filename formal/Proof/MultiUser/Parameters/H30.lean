module

public import Proof.MultiUser.Parameters.Fors17x10

@[expose] public section

/-!
# Height 30 with FORS 17 × 10: the certificates

The largest covered fraction among `2^ν` users, `coverMax`, for a key of height `h = 30` that keeps
`2^b` FORS instances and signs `r` times: `b = 20`, `r = 129725` for the standard profile and
`b = 30`, `r = 33935679` for the automated one, at `ν = 10, 20, 30, 40`. Each `Certificate` is
checked by the kernel, with thresholds refined on a dyadic grid and eight moments for both terms.
-/

namespace leanSphincs.MultiUser.Cover.Fors

/-- The certificate that `coverMax` of the standard profile at `2^10` users is at most
`690 / 1000 / 2^154` (`coverMax_le`). -/
theorem standard_users10 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 10) (r := 129725)
      { θ := 3 / 2 ^ 127, σ := 529, L := 40, pb := 8 } (690 / 1000 / 2 ^ 154) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^10` users is at most
`678 / 1000 / 2^155` (`coverMax_le`). -/
theorem automated_users10 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 10) (r := 33935679)
      { θ := 7 / 2 ^ 129, σ := 431, L := 40, pb := 8 } (678 / 1000 / 2 ^ 155) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^20` users is at most
`611 / 1000 / 2^148` (`coverMax_le`). -/
theorem standard_users20 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 20) (r := 129725)
      { θ := 7 / 2 ^ 122, σ := 867, L := 40, pb := 8 } (611 / 1000 / 2 ^ 148) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^20` users is at most
`719 / 1000 / 2^151` (`coverMax_le`). -/
theorem automated_users20 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 20) (r := 33935679)
      { θ := 5 / 2 ^ 124, σ := 983, L := 40, pb := 8 } (719 / 1000 / 2 ^ 151) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^30` users is at most
`664 / 1000 / 2^144` (`coverMax_le`). -/
theorem standard_users30 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 30) (r := 129725)
      { θ := 3 / 2 ^ 117, σ := 1382, L := 40, pb := 8 } (664 / 1000 / 2 ^ 144) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^30` users is at most
`577 / 1000 / 2^147` (`coverMax_le`). -/
theorem automated_users30 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 30) (r := 33935679)
      { θ := 3 / 2 ^ 120, σ := 1342, L := 40, pb := 8 } (577 / 1000 / 2 ^ 147) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^40` users is at most
`550 / 1000 / 2^140` (`coverMax_le`). -/
theorem standard_users40 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 40) (r := 129725)
      { θ := 7 / 2 ^ 114, σ := 1733, L := 40, pb := 8 } (550 / 1000 / 2 ^ 140) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^40` users is at most
`763 / 1000 / 2^144` (`coverMax_le`). -/
theorem automated_users40 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 40) (r := 33935679)
      { θ := 7 / 2 ^ 118, σ := 1789, L := 40, pb := 8 } (763 / 1000 / 2 ^ 144) := by decide +kernel

end leanSphincs.MultiUser.Cover.Fors

end
