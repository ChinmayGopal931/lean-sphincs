module

public import Proof.Quantum.Windows.Defs

@[expose] public section

/-!
# Standard landing: 8 bits of the digest

A digest of at least 24 bytes lands in the first `2^10` top leaves exactly when 7 bits of byte 20
and 1 bit of byte 21 vanish (`lands_ten_iff`). Hence exactly `255/256` of all byte vectors miss:
`255 · 256^(n - 1)` of the `256^n` vectors of `n = 32` (the digest) or `n = 136` (a rate) bytes.
-/

namespace leanSphincs.Quantum.Windows

open leanSphincs.Spec

theorem take_three_drop (d : Bytes) (i : ℕ) (h : i + 3 ≤ d.length) :
    (d.drop i).take 3 = [d.getD i 0, d.getD (i + 1) 0, d.getD (i + 2) 0] := by
  refine List.ext_getElem (by simp; omega) fun k h1 h2 ↦ ?_
  simp only [List.length_cons, List.length_nil] at h2
  rw [List.getElem_take, List.getElem_drop]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp [List.getD_eq_getElem?_getD, show i < d.length by omega,
      show i + 1 < d.length by omega, show i + 2 < d.length by omega]

/-- The standard landing condition on the bytes of a digest. -/
theorem lands_ten_iff (d : Bytes) (hd : 24 ≤ d.length) :
    Lands 10 d ↔ (d.getD 20 0).toNat % 128 = 0 ∧ (d.getD 21 0).toNat < 128 := by
  simp only [Lands, digestIndex, position, LAYERS, take_three_drop d 20 (by omega), toNat,
    List.foldl_cons, List.foldl_nil, List.take_succ_cons, List.take_zero, List.sum_cons,
    List.sum_nil, List.getD_cons_succ, List.getD_cons_zero]
  have h0 := (d.getD 20 0).toNat_lt
  have h1 := (d.getD 21 0).toNat_lt
  have h2 := (d.getD 22 0).toNat_lt
  generalize (d.getD 20 0).toNat = a at *
  generalize (d.getD 21 0).toNat = b at *
  generalize (d.getD 22 0).toNat = c at *
  generalize (d.getD 23 0).toNat = e
  norm_num
  omega

/-! ### Counting byte vectors -/

/-- The condition that byte `k` of a landing digest satisfies. -/
def LandsByte (k : ℕ) (b : UInt8) : Prop := (k = 20 → b.toNat % 128 = 0) ∧ (k = 21 → b.toNat < 128)

instance (k : ℕ) : DecidablePred (LandsByte k) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- A subtype count as a filter count, stated symbolically. -/
theorem card_filter_eq {S : Type} [Fintype S] (q : S → Prop) [DecidablePred q] {c : ℕ}
    (h : Fintype.card {s // q s} = c) : (Finset.univ.filter q).card = c := by
  rw [← h, Fintype.card_subtype]

theorem card_uInt8 : Fintype.card UInt8 = 256 := by decide +kernel

theorem card_landsByte (k : ℕ) :
    Fintype.card {b // LandsByte k b} = if k = 20 then 2 else if k = 21 then 128 else 256 := by
  by_cases h20 : k = 20
  · subst h20; decide +kernel
  by_cases h21 : k = 21
  · subst h21; decide +kernel
  have hall : ∀ b, LandsByte k b := fun _ ↦ ⟨fun h ↦ absurd h h20, fun h ↦ absurd h h21⟩
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall), card_uInt8]
  simp [h20, h21]

/-- The vectors whose bytes all satisfy a per-position condition. -/
theorem card_vector_forall (n : ℕ) (p : ℕ → UInt8 → Prop) [∀ k, DecidablePred (p k)] :
    Fintype.card {v : Vector UInt8 n // ∀ i : Fin n, p i v[i]} =
      ∏ i : Fin n, Fintype.card {b // p i b} := by
  rw [← Fintype.card_pi]
  exact Fintype.card_congr ((Equiv.subtypeEquiv (arrayVectorEquivFin UInt8 n) fun _ ↦ Iff.rfl).trans
    Equiv.subtypePiEquivPi)

theorem lands_ten_vector_iff {n : ℕ} (hn : 24 ≤ n) (v : Vector UInt8 n) :
    Lands 10 v.toList ↔ ∀ i : Fin n, LandsByte i v[i] := by
  have e : ∀ k (hk : k < n), v.toList.getD k 0 = v[k] := fun k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [lands_ten_iff _ (by simpa using hn), e 20 (by omega), e 21 (by omega)]
  constructor
  · rintro ⟨h20, h21⟩ i
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : i = ⟨20, by omega⟩ := Fin.ext h
      rw [this]; exact h20
    · have : i = ⟨21, by omega⟩ := Fin.ext h
      rw [this]; exact h21
  · intro h
    exact ⟨(h ⟨20, by omega⟩).1 rfl, (h ⟨21, by omega⟩).2 rfl⟩

theorem card_vector_uInt8 (n : ℕ) : Fintype.card (Vector UInt8 n) = 256 ^ n := by
  rw [Fintype.card_congr (arrayVectorEquivFin UInt8 n), Fintype.card_fun, Fintype.card_fin,
    card_uInt8]

/-- The vectors of `n ≥ 24` bytes that land, counted position by position. -/
theorem card_lands_vector {n : ℕ} (hn : 24 ≤ n) :
    Fintype.card {v : Vector UInt8 n // Lands 10 v.toList} =
      ∏ i : Fin n, if i.val = 20 then 2 else if i.val = 21 then 128 else 256 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (lands_ten_vector_iff hn)),
    card_vector_forall]
  exact Finset.prod_congr rfl fun i _ ↦ card_landsByte i

theorem prod_lands_32 :
    (∏ i : Fin 32, if i.val = 20 then 2 else if i.val = 21 then 128 else 256 : ℕ) = 256 ^ 31 := by
  decide +kernel

theorem prod_lands_136 :
    (∏ i : Fin 136, if i.val = 20 then 2 else if i.val = 21 then 128 else 256 : ℕ) = 256 ^ 135 := by
  decide +kernel

/-- The vectors of `r + 1 ≥ 24` bytes that miss, given the count of the landing ones. Stated for a
symbolic length, so that no instance on a concrete vector type is ever unfolded. -/
theorem card_miss_vector {r : ℕ} (hr : 23 ≤ r)
    (hprod : (∏ i : Fin (r + 1), if i.val = 20 then 2 else if i.val = 21 then 128 else 256 : ℕ) =
      256 ^ r) :
    Fintype.card {v : Vector UInt8 (r + 1) // ¬ Lands 10 v.toList} = 255 * 256 ^ r := by
  rw [Fintype.card_subtype_compl, card_lands_vector (by omega), card_vector_uInt8, hprod,
    pow_succ', ← Nat.sub_one_mul]

/-- Exactly `255/256` of the 32-byte digests miss. -/
theorem card_miss_digest :
    Fintype.card {v : Vector UInt8 32 // ¬ Lands 10 v.toList} = 255 * 256 ^ 31 :=
  card_miss_vector (r := 31) (by norm_num) prod_lands_32

/-- Exactly `255/256` of the 136-byte rates miss (the digest is their first 32 bytes). -/
theorem card_miss_rate :
    Fintype.card {v : Vector UInt8 136 // ¬ Lands 10 v.toList} = 255 * 256 ^ 135 :=
  card_miss_vector (r := 135) (by norm_num) prod_lands_136

end leanSphincs.Quantum.Windows
