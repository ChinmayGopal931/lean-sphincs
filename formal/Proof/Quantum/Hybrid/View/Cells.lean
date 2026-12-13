module

public import Proof.Quantum.Hybrid.ViewBy

@[expose] public section

/-!
# Revealing cells: visibility and disclosure invariants of runtime 2

The hidden values are the values of the three functions at their cells: `Cell X Z = Z ⊕ X ⊕ X`
(`h` at `z`, `k` at `x`, `k'` at `x`), with the value type `CellVal X Z c` (`X` for an `h`-cell, `Z`
otherwise). A family `v : (c : Cell X Z) → CellVal X Z c` is a table of the three functions. The
disclosed coordinates are the **hardwired cells**: `cellLabel (W, m)` is the set of cells hardwired
in `W`, read off the classical data of the register of runtime 2.

**Visibility invariants.**

* `cellLabel_progUpdate`: hardwiring never forgets a hardwired cell (`isHw_progUpdate`), and
  `mem_cellLabel_progUpdate`: it adds the programmed cell; `isHw_hwEmpty`: no cell is visible at
  the start of runtime 2.
* `readMono_cellLabel`: the label does not read the memory, so every read port keeps it.
* `kraus2_ne_zero_cellLabel_subset`: every Kraus operator of runtime 2 (sponge, read and program
  ports) maps a basis state to basis states with at least its hardwired cells: the visible set
  never shrinks along a run.
* `notMem_cellLabel_iff`: a cell is undisclosed exactly when it is not hardwired, which is the
  condition under which the hidden mass (`hiddenMass`) counts a query to it.

**Disclosure.** `revealProg c` is the template program port that hardwires the cell `c` to its
hidden value `v c`; it needs only the coordinate `c` (`need_revealProg`) and records it
(`selfDisc_revealProg`: it is self-disclosing for `cellLabel`). `realize_revealProg`,
`progUpdate_realize_revealProg`: at the table `v` it is the program port of `c` with the value `v c`.

* `viewByOn_cells` (**lazy sampling of revealed cells**): for every template program over the
  sponge ports, all read ports and self-disclosing program ports (`revealProg` among them), from
  any initial state not depending on the table, runtime 2 has the lazy-sampling property `ViewByOn`
  at every call, with no hypothesis on the run.
* `sum_queryWeight_landing_le`, `avg_queryWeight_landing_le` (**landing on undisclosed cells**):
  the mass of the queries, at the `j`-th call, to cells that are not yet hardwired and whose hidden
  value lands in a fixed target set (`FH z`, `FK x`, `FK' x`) is at most `κ` on average over the
  uniform table, where `κ` bounds `|FH z| / |X|`, `|FK x| / |Z|` and `|FK' x| / |Z|`.
-/

open Matrix
open scoped ENNReal ComplexOrder

universe u v w

namespace Quantum.Xmss.Hybrid

open Quantum QuantumRuntime Quantum.Sponge

/-! ## Cells and their values -/

section cells

variable (X Z : Type)

/-- The cells of the three functions: `h` at `z`, `k` at `x`, `k'` at `x`. -/
abbrev Cell := Z ⊕ X ⊕ X

/-- The value type of a cell: `X` for an `h`-cell, `Z` for a `k`- or `k'`-cell. -/
@[reducible]
def CellVal : Cell X Z → Type
  | .inl _ => X
  | .inr _ => Z

variable {X Z}

instance instFintypeCellVal [Fintype X] [Fintype Z] : ∀ c : Cell X Z, Fintype (CellVal X Z c)
  | .inl _ => inferInstanceAs (Fintype X)
  | .inr _ => inferInstanceAs (Fintype Z)

instance instDecidableEqCellVal [DecidableEq X] [DecidableEq Z] :
    ∀ c : Cell X Z, DecidableEq (CellVal X Z c)
  | .inl _ => inferInstanceAs (DecidableEq X)
  | .inr _ => inferInstanceAs (DecidableEq Z)

instance instNonemptyCellVal [Nonempty X] [Nonempty Z] : ∀ c : Cell X Z, Nonempty (CellVal X Z c)
  | .inl _ => inferInstanceAs (Nonempty X)
  | .inr _ => inferInstanceAs (Nonempty Z)

/-- Whether a cell is hardwired in `W`. -/
def isHw (W : Hw X Z) : Cell X Z → Bool
  | .inl z => (W.1 z).isSome
  | .inr (.inl x) => (W.2.1 x).isSome
  | .inr (.inr x) => (W.2.2 x).isSome

/-- No cell is hardwired at the start of runtime 2. -/
theorem isHw_hwEmpty (c : Cell X Z) : isHw (hwEmpty X Z) c = false := by
  rcases c with z | x | x <;> rfl

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {M : Type}

/-- **The disclosed cells**: those hardwired in the classical data. -/
def cellLabel (b : Hw X Z × M) : Finset (Cell X Z) :=
  Finset.univ.filter fun c ↦ isHw b.1 c = true

theorem mem_cellLabel_iff (b : Hw X Z × M) (c : Cell X Z) :
    c ∈ cellLabel b ↔ isHw b.1 c = true :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ c))

omit [Fintype X] [Fintype Z] in
/-- Hardwiring never forgets a hardwired cell. -/
theorem isHw_progUpdate (p : HwProg X Z) (W : Hw X Z) {c : Cell X Z} (hc : isHw W c = true) :
    isHw (progUpdate p W) c = true := by
  cases p with
  | programH z x =>
    rcases c with z' | x' | x'
    · by_cases h : z' = z
      · subst h
        simp [isHw, progUpdate]
      · simpa [isHw, progUpdate, Function.update_of_ne h] using hc
    · exact hc
    · exact hc
  | programK y w =>
    rcases c with z' | x' | x'
    · exact hc
    · by_cases h : x' = y
      · subst h
        simp [isHw, progUpdate]
      · simpa [isHw, progUpdate, Function.update_of_ne h] using hc
    · exact hc
  | programK' y w =>
    rcases c with z' | x' | x'
    · exact hc
    · exact hc
    · by_cases h : x' = y
      · subst h
        simp [isHw, progUpdate]
      · simpa [isHw, progUpdate, Function.update_of_ne h] using hc

/-- **Hardwiring never lowers the label.** -/
theorem cellLabel_progUpdate (p : HwProg X Z) (b : Hw X Z × M) :
    cellLabel b ⊆ cellLabel (progUpdate p b.1, b.2) := by
  intro c hc
  simp only [cellLabel, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact isHw_progUpdate p b.1 hc

/-- The cell a program port hardwires. -/
def progCell : HwProg X Z → Cell X Z
  | .programH z _ => .inl z
  | .programK x _ => .inr (.inl x)
  | .programK' x _ => .inr (.inr x)

/-- **Hardwiring discloses the programmed cell.** -/
theorem mem_cellLabel_progUpdate (p : HwProg X Z) (b : Hw X Z × M) :
    progCell p ∈ cellLabel (progUpdate p b.1, b.2) := by
  simp only [cellLabel, Finset.mem_filter, Finset.mem_univ, true_and]
  cases p <;> simp [progCell, isHw, progUpdate]

/-- An undisclosed `h`-cell is one that is not hardwired. -/
theorem notMem_cellLabel_iff_h (b : Hw X Z × M) (z : Z) :
    (.inl z : Cell X Z) ∉ cellLabel b ↔ b.1.1 z = none := by
  rw [mem_cellLabel_iff]
  show ¬ (b.1.1 z).isSome = true ↔ _
  cases b.1.1 z <;> simp

/-- An undisclosed `k`-cell is one that is not hardwired. -/
theorem notMem_cellLabel_iff_k (b : Hw X Z × M) (x : X) :
    (.inr (.inl x) : Cell X Z) ∉ cellLabel b ↔ b.1.2.1 x = none := by
  rw [mem_cellLabel_iff]
  show ¬ (b.1.2.1 x).isSome = true ↔ _
  cases b.1.2.1 x <;> simp

/-- An undisclosed `k'`-cell is one that is not hardwired. -/
theorem notMem_cellLabel_iff_k' (b : Hw X Z × M) (x : X) :
    (.inr (.inr x) : Cell X Z) ∉ cellLabel b ↔ b.1.2.2 x = none := by
  rw [mem_cellLabel_iff]
  show ¬ (b.1.2.2 x).isSome = true ↔ _
  cases b.1.2.2 x <;> simp

/-- **Every read port keeps the label**: it reads only the hardwired cells. -/
theorem readMono_cellLabel (c : HwRead X Z M) : ReadMono (cellLabel (M := M)) c := by
  cases c <;> exact fun _ _ _ ↦ subset_rfl

end cells

/-! ## The visible set never shrinks -/

section kraus

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]

/-- **The visible set never shrinks along a run of runtime 2.** Every nonzero entry of a Kraus
operator of runtime 2 leads from a basis state to one with at least its hardwired cells. -/
theorem kraus2_ne_zero_cellLabel_subset (m₀ : M) (i : (hwSpec X Z M).Port)
    (r : (hwSpec X Z M).Result i) {a : (hwSpec X Z M).In i} {a' : (hwSpec X Z M).Out i}
    {s s' : HwReg X Z M} (h : kraus2 X Z m₀ i r (a', s') (a, s) ≠ 0) :
    cellLabel s.2 ⊆ cellLabel s'.2 := by
  rcases i with (i | c) | c
  · rw [spongeHardwired_U_ne_zero_snd (hwEmpty X Z) m₀ i h]
  · exact hwReadKraus_ne_zero_label c (readMono_cellLabel c) r h
  · rw [hwProgKraus_ne_zero_snd c r h]
    exact cellLabel_progUpdate c s.2

end kraus

/-! ## Revealing a cell -/

section reveal

variable {X Z : Type}

/-- **The reveal of a cell**: the template program port that hardwires the cell `c` to its hidden
value. -/
def revealProg : Cell X Z → LazyProg X Z (Cell X Z) (CellVal X Z)
  | .inl z => .programH {.inl z} fun w ↦ (z, w ⟨.inl z, Finset.mem_singleton_self _⟩)
  | .inr (.inl x) => .programK {.inr (.inl x)} fun w ↦ (x, w ⟨.inr (.inl x),
      Finset.mem_singleton_self _⟩)
  | .inr (.inr x) => .programK' {.inr (.inr x)} fun w ↦ (x, w ⟨.inr (.inr x),
      Finset.mem_singleton_self _⟩)

/-- The reveal of `c` needs only the coordinate `c`. -/
theorem need_revealProg (c : Cell X Z) : (revealProg c).need = {c} := by
  rcases c with z | x | x <;> rfl

/-- At the table `v`, the reveal of an `h`-cell programs it with its value. -/
theorem realize_revealProg_h (v : (c : Cell X Z) → CellVal X Z c) (z : Z) :
    (revealProg (.inl z)).realize v = .programH z (v (.inl z)) :=
  rfl

/-- At the table `v`, the reveal of a `k`-cell programs it with its value. -/
theorem realize_revealProg_k (v : (c : Cell X Z) → CellVal X Z c) (x : X) :
    (revealProg (.inr (.inl x))).realize v = .programK x (v (.inr (.inl x))) :=
  rfl

/-- At the table `v`, the reveal of a `k'`-cell programs it with its value. -/
theorem realize_revealProg_k' (v : (c : Cell X Z) → CellVal X Z c) (x : X) :
    (revealProg (.inr (.inr x))).realize v = .programK' x (v (.inr (.inr x))) :=
  rfl

/-- The reveal of `c` programs the cell `c`. -/
theorem cell_realize_revealProg (v : (c : Cell X Z) → CellVal X Z c) (c : Cell X Z) :
    progCell ((revealProg c).realize v) = c := by
  rcases c with z | x | x <;> rfl

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {M : Type}

/-- **The reveal is self-disclosing**: hardwiring the cell records it in the label. -/
theorem selfDisc_revealProg (c : Cell X Z) : SelfDisc (cellLabel (M := M)) (revealProg c) := by
  intro v b
  rw [need_revealProg, Finset.singleton_subset_iff]
  have h := mem_cellLabel_progUpdate ((revealProg c).realize v) b
  rwa [cell_realize_revealProg] at h

omit [Fintype X] [Fintype Z] in
/-- After the reveal of an `h`-cell at the table `v`, the cell holds its value. -/
theorem progUpdate_realize_revealProg_h (v : (c : Cell X Z) → CellVal X Z c) (z : Z)
    (W : Hw X Z) : (progUpdate ((revealProg (.inl z)).realize v) W).1 z = some (v (.inl z)) := by
  simp [realize_revealProg_h, progUpdate]

omit [Fintype X] [Fintype Z] in
/-- After the reveal of a `k`-cell at the table `v`, the cell holds its value. -/
theorem progUpdate_realize_revealProg_k (v : (c : Cell X Z) → CellVal X Z c) (x : X)
    (W : Hw X Z) :
    (progUpdate ((revealProg (.inr (.inl x))).realize v) W).2.1 x = some (v (.inr (.inl x))) := by
  simp [realize_revealProg_k, progUpdate]

omit [Fintype X] [Fintype Z] in
/-- After the reveal of a `k'`-cell at the table `v`, the cell holds its value. -/
theorem progUpdate_realize_revealProg_k' (v : (c : Cell X Z) → CellVal X Z c) (x : X)
    (W : Hw X Z) :
    (progUpdate ((revealProg (.inr (.inr x))).realize v) W).2.2 x = some (v (.inr (.inr x))) := by
  simp [realize_revealProg_k', progUpdate]

end reveal

/-! ## Lazy sampling of revealed cells -/

section lazy

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z (Cell X Z) (CellVal X Z) → Prop}
  {L : LocalSig.{u, v}} (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- **Lazy sampling of revealed cells.** For a template program over the sponge ports, the read
ports and self-disclosing program ports (the reveals among them), started from a state that does
not depend on the table, runtime 2 has the lazy-sampling property at every call for the weights
vanishing on the program ports: the part of the input labelled by a set `T` of hardwired cells
depends on the table only through its values on `T`. -/
theorem viewByOn_cells (m₀ : M) (hgood : ∀ p, good p → SelfDisc (cellLabel (M := M)) p)
    (y : QuantumComp L (lazySpec X Z M cellLabel (CellVal X Z) good) Ω A)
    (ρ : Matrix (A × QReg.of (HwReg X Z M)) (A × QReg.of (HwReg X Z M)) ℂ) (j : ℕ) :
    ViewByOn (runtime2 X Z m₀) I (fun i ↦ i.isLeft = true) (fun r ↦ cellLabel r.2)
      (fun v ↦ realize v y) (fun _ ↦ ρ) j :=
  viewByOn_runtime2_realize I m₀ cellLabel_progUpdate hgood y _
    (lazy_const (fun p : A × QReg.of (HwReg X Z M) ↦ cellLabel p.2.2) ρ) j

/-- The target set of a cell, for targets of the `h`-, `k`- and `k'`-cells. -/
def cellTarget (FH : Z → Finset X) (FK FK' : X → Finset Z) : (c : Cell X Z) → Finset (CellVal X Z c)
  | .inl z => FH z
  | .inr (.inl x) => FK x
  | .inr (.inr x) => FK' x

/-- **Landing on undisclosed cells.** Run a template program as in `viewByOn_cells` against
runtime 2 at the table `v`. Count, at the `j`-th call, the mass of the queries (sponge and read
ports) to cells that are not hardwired and whose value in the table lands in a fixed target set:
`FH z` for `h`-cells, `FK x` for `k`-cells and `FK' x` for `k'`-cells. Summed over all tables these
masses are at most `κ` times the traces, where `κ` bounds the landing fractions `|FH z| / |X|`,
`|FK x| / |Z|` and `|FK' x| / |Z|`. -/
theorem sum_queryWeight_landing_le (m₀ : M) (hgood : ∀ p, good p → SelfDisc (cellLabel (M := M)) p)
    (y : QuantumComp L (lazySpec X Z M cellLabel (CellVal X Z) good) Ω A)
    (ρ : Matrix (A × QReg.of (HwReg X Z M)) (A × QReg.of (HwReg X Z M)) ℂ) (hρ : ρ.PosSemidef)
    (j : ℕ) (FH : Z → Finset X) (FK FK' : X → Finset Z) (κ : ℝ≥0∞)
    (hκh : ∀ z, ((FH z).card : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ ≤ κ)
    (hκk : ∀ x, ((FK x).card : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤ κ)
    (hκk' : ∀ x, ((FK' x).card : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤ κ) :
    ∑ v : (c : Cell X Z) → CellVal X Z c, (runtime2 X Z m₀).queryWeight I
        (hiddenMass {z | v (.inl z) ∈ FH z} {x | v (.inr (.inl x)) ∈ FK x}
          {x | v (.inr (.inr x)) ∈ FK' x}) (realize v y) ρ j ≤
      κ * ∑ _v : (c : Cell X Z) → CellVal X Z c, ENNReal.ofReal ρ.trace.re := by
  refine sum_queryWeight_hiddenMass_le (D := CellVal X Z) I m₀ (fun r ↦ cellLabel r.2)
    (fun v ↦ realize v y) (fun _ ↦ ρ) (fun _ ↦ hρ) j (viewByOn_cells I m₀ hgood y ρ j)
    (fun v ↦ {z | v (.inl z) ∈ FH z}) (fun v ↦ {x | v (.inr (.inl x)) ∈ FK x})
    (fun v ↦ {x | v (.inr (.inr x)) ∈ FK' x})
    (fun z _ ↦ {.inl z}) (fun x _ ↦ {.inr (.inl x)}) (fun x _ ↦ {.inr (.inr x)})
    (fun _ _ s _ ↦ cellTarget FH FK FK' s) (fun _ _ s _ ↦ cellTarget FH FK FK' s)
    (fun _ _ s _ ↦ cellTarget FH FK FK' s)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun v z r hz hW ↦ ⟨.inl z, Finset.mem_singleton_self _,
      (notMem_cellLabel_iff_h r.2 z).2 hW, hz⟩)
    (fun v x r hx hW ↦ ⟨.inr (.inl x), Finset.mem_singleton_self _,
      (notMem_cellLabel_iff_k r.2 x).2 hW, hx⟩)
    (fun v x r hx hW ↦ ⟨.inr (.inr x), Finset.mem_singleton_self _,
      (notMem_cellLabel_iff_k' r.2 x).2 hW, hx⟩)
    κ (fun z _ _ ↦ ?_) (fun x _ _ ↦ ?_) (fun x _ _ ↦ ?_)
  · rw [Finset.sum_singleton]
    exact hκh z
  · rw [Finset.sum_singleton]
    exact hκk x
  · rw [Finset.sum_singleton]
    exact hκk' x

/-- **Landing on undisclosed cells, averaged over the uniform table.** The average, over the
uniform table `v`, of the landing mass of `sum_queryWeight_landing_le` at the `j`-th call is at most
`κ` times the trace of the initial state. -/
theorem avg_queryWeight_landing_le (m₀ : M)
    (hgood : ∀ p, good p → SelfDisc (cellLabel (M := M)) p)
    (y : QuantumComp L (lazySpec X Z M cellLabel (CellVal X Z) good) Ω A)
    (ρ : Matrix (A × QReg.of (HwReg X Z M)) (A × QReg.of (HwReg X Z M)) ℂ) (hρ : ρ.PosSemidef)
    (j : ℕ) (FH : Z → Finset X) (FK FK' : X → Finset Z) (κ : ℝ≥0∞)
    (hκh : ∀ z, ((FH z).card : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ ≤ κ)
    (hκk : ∀ x, ((FK x).card : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤ κ)
    (hκk' : ∀ x, ((FK' x).card : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤ κ) :
    (Fintype.card ((c : Cell X Z) → CellVal X Z c) : ℝ≥0∞)⁻¹ *
        ∑ v : (c : Cell X Z) → CellVal X Z c, (runtime2 X Z m₀).queryWeight I
          (hiddenMass {z | v (.inl z) ∈ FH z} {x | v (.inr (.inl x)) ∈ FK x}
            {x | v (.inr (.inr x)) ∈ FK' x}) (realize v y) ρ j ≤
      κ * ENNReal.ofReal ρ.trace.re := by
  have h := sum_queryWeight_landing_le I m₀ hgood y ρ hρ j FH FK FK' κ hκh hκk hκk'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  set N : ℝ≥0∞ := (Fintype.card ((c : Cell X Z) → CellVal X Z c) : ℝ≥0∞)
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hNt : N ≠ ⊤ := ENNReal.natCast_ne_top _
  calc N⁻¹ * _ ≤ N⁻¹ * (κ * (N * ENNReal.ofReal ρ.trace.re)) := by gcongr
    _ = (N⁻¹ * N) * (κ * ENNReal.ofReal ρ.trace.re) := by ring
    _ = κ * ENNReal.ofReal ρ.trace.re := by rw [ENNReal.inv_mul_cancel hN0 hNt, one_mul]

end lazy

end Quantum.Xmss.Hybrid

end
