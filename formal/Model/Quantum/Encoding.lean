module

/- Bit correspondence adapted from leanEthereum/leanVM 0042b0f7, Quantum/Xmss/Keccak.lean.
   Copyright (c) 2026 leanEthereum. MIT, see ../../Proof/Quantum/LICENSE-MIT. -/

public import Model.Quantum.Xor

@[expose] public section

namespace leanSphincs.QuantumBridge

/-! ## Bits -/

/-- A bit as an element of `ZMod 2`. -/
def bitOf (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bitOf_xor (a b : Bool) : bitOf (a ^^ b) = bitOf a + bitOf b := by
  cases a <;> cases b <;> decide

@[simp]
theorem bitOf_eq_one_iff (b : Bool) : bitOf b = 1 ↔ b = true := by
  cases b <;> decide

@[simp]
theorem bitOf_false : bitOf false = 0 := rfl

@[simp]
theorem bitOf_true : bitOf true = 1 := rfl

theorem bitOf_injective : Function.Injective bitOf := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem bitOf_decide_eq_one (z : ZMod 2) : bitOf (decide (z = 1)) = z := by
  revert z
  decide

/-- The bit vector with the given `ZMod 2` digits, least significant first. -/
def ofBits {n : ℕ} (f : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fun i ↦ decide (f i = 1))).cast List.length_ofFn

theorem getLsbD_ofBits {n : ℕ} (f : Fin n → ZMod 2) (i : ℕ) (hi : i < n) :
    (ofBits f).getLsbD i = decide (f ⟨i, hi⟩ = 1) := by
  rw [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp [hi]

/-- The bits of a bit vector as `ZMod 2` digits, least significant first. -/
def bitsEquiv (n : ℕ) : BitVec n ≃ (Fin n → ZMod 2) where
  toFun v i := bitOf (v.getLsbD i)
  invFun := ofBits
  left_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_ofBits _ i hi]
    simp
  right_inv f := by
    funext i
    show bitOf ((ofBits f).getLsbD i) = f i
    rw [getLsbD_ofBits _ i i.isLt, bitOf_decide_eq_one]

theorem bitsEquiv_apply (n : ℕ) (v : BitVec n) (i : Fin n) : bitsEquiv n v i = bitOf (v.getLsbD i) :=
  rfl

theorem getLsbD_bitsEquiv_symm (n : ℕ) (f : Fin n → ZMod 2) (i : ℕ) (hi : i < n) :
    ((bitsEquiv n).symm f).getLsbD i = decide (f ⟨i, hi⟩ = 1) :=
  getLsbD_ofBits f i hi

/-- Action of the XOR QROM on the bit representation of the scheme's digest. -/
theorem bitsEquiv_xor {n : ℕ} (x y : BitVec n) :
    bitsEquiv n (x ^^^ y) = bitsEquiv n x + bitsEquiv n y := by
  funext i
  simp only [Pi.add_apply, bitsEquiv_apply, BitVec.getLsbD_xor, bitOf_xor]

/-- Finite address register for static sampling. The input is unchanged by an oracle call.
Its group structure is not the XOR action on the separate answer register. -/
abbrev Address := ZMod 689 × (Fin 688 → ZMod 256)

/-- Separate length and zero-padded byte fields. The table is read here only on short inputs. -/
def address (s : List UInt8) : Address :=
  (s.length, fun i ↦ ((s.getD i 0).toNat : ZMod 256))

theorem address_inj {a b : List UInt8} (ha : a.length ≤ 688) (hb : b.length ≤ 688)
    (h : address a = address b) : a = b := by
  have hl := congrArg (fun u : Address ↦ u.1.val) h
  simp only [address, ZMod.val_natCast, Nat.mod_eq_of_lt (show a.length < 689 by omega),
    Nat.mod_eq_of_lt (show b.length < 689 by omega)] at hl
  refine List.ext_getElem hl fun i hi hi' ↦ ?_
  have he := congrArg (fun u : Address ↦ (u.2 ⟨i, by omega⟩).val) h
  simp only [address, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', Option.getD_some, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show a[i].toNat < 256 from UInt8.toNat_lt _),
    Nat.mod_eq_of_lt (show b[i].toNat < 256 from UInt8.toNat_lt _)] at he
  exact UInt8.toNat_inj.mp he

end leanSphincs.QuantumBridge

end
