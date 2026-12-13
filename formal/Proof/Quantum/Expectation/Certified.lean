module

public import Proof.Quantum.Expectation.Stream
public import Proof.Quantum.Certificate.Bound

@[expose] public section

/-! The certified single-user expected FORS price of the two keys.

For the `16 × 10` FORS shape the load expectation `coverLoad` is the certificate's `coverBinom`. With
`streamPrice_toReal` and the kernel-checked bounds of `Proof.Quantum.Certificate.Bound`, the expected
price of a full independent kept-view stream of `Spec.Profile.limit` views is

* automated (`2^28` kept instances, `32,610,000` views): within `[1.3342, 1.3343] · 2^-144`;
* standard (`2^20` kept instances, `340,000` views): within `[1.2394, 1.2395] · 2^-145`.

By monotonicity the upper bounds hold for every shorter stream. -/

open ENNReal

namespace leanSphincs.Quantum.Expectation

open leanSphincs.Quantum.Certificate

theorem coverLoad_eq_coverBinom [Params] (hk : forsTrees = 16) (ha : forsHeight = 10) (B n : ℕ) :
    coverLoad B n = coverBinom B n := by
  unfold coverLoad coverBinom Security.H0.leavesR
  rw [hk, ha]

theorem streamPrice_automated :
    (@streamPrice automatedUsersKey (Spec.Profile.limit .automated)).toReal =
      coverBinom (2 ^ 28) 32610000 := by
  rw [@streamPrice_toReal automatedUsersKey, @coverLoad_eq_coverBinom automatedUsersKey rfl rfl]
  change (2 : ℝ) ^ 28 / 2 ^ 28 * coverBinom (2 ^ 28) 32610000 = _
  rw [div_self (by positivity), one_mul]

theorem streamPrice_standard :
    (@streamPrice standardUsersKey (Spec.Profile.limit .standard)).toReal =
      (2 ^ 20 / 2 ^ 28 : ℝ) * coverBinom (2 ^ 20) 340000 := by
  rw [@streamPrice_toReal standardUsersKey, @coverLoad_eq_coverBinom standardUsersKey rfl rfl]
  rfl

theorem streamPrice_automated_le :
    (@streamPrice automatedUsersKey (Spec.Profile.limit .automated)).toReal ≤ 13343 / 10000 / 2 ^ 144 :=
  streamPrice_automated ▸ automated_le

theorem streamPrice_automated_ge :
    13342 / 10000 / 2 ^ 144 ≤ (@streamPrice automatedUsersKey (Spec.Profile.limit .automated)).toReal :=
  streamPrice_automated ▸ automated_ge

theorem streamPrice_standard_le :
    (@streamPrice standardUsersKey (Spec.Profile.limit .standard)).toReal ≤ 12395 / 10000 / 2 ^ 145 :=
  streamPrice_standard ▸ standard_le

theorem streamPrice_standard_ge :
    12394 / 10000 / 2 ^ 145 ≤ (@streamPrice standardUsersKey (Spec.Profile.limit .standard)).toReal :=
  streamPrice_standard ▸ standard_ge

/-- Automated key: every stream of at most `Spec.Profile.limit .automated` independent uniform kept views
has expected price at most `1.3343 · 2^-144`. -/
theorem streamPrice_automated_le_of_le {n : ℕ} (hn : n ≤ Spec.Profile.limit .automated) :
    @streamPrice automatedUsersKey n ≤ ENNReal.ofReal (13343 / 10000 / 2 ^ 144) :=
  (@streamPrice_mono automatedUsersKey _ _ hn).trans <| by
    rw [← ENNReal.ofReal_toReal (@streamPrice_ne_top automatedUsersKey _)]
    exact ENNReal.ofReal_le_ofReal streamPrice_automated_le

/-- Standard key: every stream of at most `Spec.Profile.limit .standard` independent uniform kept views
has expected price at most `1.2395 · 2^-145`. -/
theorem streamPrice_standard_le_of_le {n : ℕ} (hn : n ≤ Spec.Profile.limit .standard) :
    @streamPrice standardUsersKey n ≤ ENNReal.ofReal (12395 / 10000 / 2 ^ 145) :=
  (@streamPrice_mono standardUsersKey _ _ hn).trans <| by
    rw [← ENNReal.ofReal_toReal (@streamPrice_ne_top standardUsersKey _)]
    exact ENNReal.ofReal_le_ofReal streamPrice_standard_le

end leanSphincs.Quantum.Expectation
