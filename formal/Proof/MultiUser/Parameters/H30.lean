module

public import Proof.MultiUser.Parameters.Fors17x10

@[expose] public section

/-!
# Height 30 with FORS 17 × 10: the certificates

The largest covered fraction among `2^ν` users, `coverMax`, for a key of height `h = 30` that keeps
`2^b` FORS instances and signs `r` times: `b = 20`, `r = 126300` for the standard profile and
`b = 30`, `r = 32050000` for the automated one, at `ν = 10, 20, 30, 40`. Each `Certificate` is
checked by the kernel; `Search.certificate` found the tunings.
-/

namespace leanSphincs.MultiUser.Cover.Fors

/-- The certificate that `coverMax` of the standard profile at `2^10` users is at most
`643 / 1000 / 2^154` (`coverMax_le`). -/
theorem standard_users10 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 10) (r := 126300)
      { θ := 5 / 2 ^ 128, σ := 433, L := 40 } (643 / 1000 / 2 ^ 154) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^10` users is at most
`585 / 1000 / 2^155` (`coverMax_le`). -/
theorem automated_users10 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 10) (r := 32050000)
      { θ := 7 / 2 ^ 130, σ := 446, L := 40 } (585 / 1000 / 2 ^ 155) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^20` users is at most
`569 / 1000 / 2^148` (`coverMax_le`). -/
theorem standard_users20 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 20) (r := 126300)
      { θ := 5 / 2 ^ 122, σ := 880, L := 40 } (569 / 1000 / 2 ^ 148) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^20` users is at most
`631 / 1000 / 2^151` (`coverMax_le`). -/
theorem automated_users20 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 20) (r := 32050000)
      { θ := 7 / 2 ^ 125, σ := 828, L := 40 } (631 / 1000 / 2 ^ 151) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^30` users is at most
`605 / 1000 / 2^144` (`coverMax_le`). -/
theorem standard_users30 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 30) (r := 126300)
      { θ := 1 / 2 ^ 116, σ := 1196, L := 40 } (605 / 1000 / 2 ^ 144) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^30` users is at most
`994 / 1000 / 2^148` (`coverMax_le`). -/
theorem automated_users30 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 30) (r := 32050000)
      { θ := 5 / 2 ^ 121, σ := 1220, L := 40 } (994 / 1000 / 2 ^ 148) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^40` users is at most
`518 / 1000 / 2^140` (`coverMax_le`). -/
theorem standard_users40 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 40) (r := 126300)
      { θ := 3 / 2 ^ 113, σ := 1733, L := 40 } (518 / 1000 / 2 ^ 140) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^40` users is at most
`640 / 1000 / 2^144` (`coverMax_le`). -/
theorem automated_users40 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 40) (r := 32050000)
      { θ := 3 / 2 ^ 117, σ := 1652, L := 40 } (640 / 1000 / 2 ^ 144) := by decide +kernel

end leanSphincs.MultiUser.Cover.Fors

end
