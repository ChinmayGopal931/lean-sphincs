module

public import Proof.Quantum.Stopped.CoupleCost
public import Proof.Quantum.Stopped.CoupleFresh
public import Proof.Quantum.Sponge.Oracle.Hardwired.Classical

@[expose] public section

/-!
# Off-record coupling of the stopped scan on a compressed database

A coherent state of the hardwired runtime is a column `ψ : E × Database D Y → ℂ`: an arbitrary
workspace `E` (the adversary's registers, entangled at will) and VCVio's compressed database of
the random function, next to a classical table `W` of hardwired cells. The stopped scan of the
cell list `ds` reads, in order, with the runtime's own read `Quantum.Sponge.cellRead W d`, until a
read value is accepted by `hit` or `ds` is exhausted; branch `tr` of the scan is the product of
its reads along `tr` (`scanRead`, zero off the scan's shape).

`decView W ψ` is the decompressed view of `(W, ψ)`: the non-hardwired cells are decompressed, the
hardwired cells show their classical values. It is an isometry on states with empty hardwired
database cells (`nsq_decView`).

**Off-record coupling** (`decView_scanRead_grindR`). If no cell of `ds` is hardwired or recorded
in `ψ` (empty window), the real branch of the produced transcript `tr = grindR hit g ds` is, in
the decompressed view, `|Y|^(-k/2)` times the state `ψ` with `tr` hardwired over `W`
(`hwProgram tr W`), every rejected trial included; transcripts no table produces have zero
amplitude (`decView_scanRead_of_forall_ne`). Programming touches only visited cells
(`hwProgram_of_not_mem`), so known prior cells outside the window, hardwired or recorded in `ψ`,
are untouched; the compressed state itself is unchanged. The branch weight is the fresh law times
the weight of `ψ` (`nsq_scanRead_grindR`), and the branches exhaust the weight
(`sum_nsq_scanRead`). On hardwired total tables `hwProgram` is `program`
(`hwProgram_ofFun`).
-/

namespace leanSphincs.QuantumGame.Stopped.Couple

open Matrix Quantum
open Quantum.Sponge (cellRead diagonal_cell_eq_piKron cellRead_apply_ne_zero)
open scoped Kronecker

theorem iteT {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by
  simp [h]

theorem iteF {α : Sort*} {p : Prop} [Decidable p] (h : ¬p) {a b : α} :
    (if p then a else b) = b := by
  simp [h]

variable {E D Y : Type} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype Y]
  [DecidableEq Y]

/-! ## Partial compression -/

/-- Compress every cell outside `H`, leaving the cells of `H` as they are. -/
noncomputable def offCompress (H : Finset D) : Matrix (Database D Y) (Database D Y) ℂ :=
  piKron fun x ↦ if x ∈ H then 1 else cellCompress Y

theorem offCompress_empty : offCompress (Y := Y) (∅ : Finset D) = compressAll D Y := by
  simp [offCompress, compressAll]

theorem offCompress_mem_unitaryGroup [Nonempty Y] (H : Finset D) :
    offCompress (Y := Y) H ∈ unitaryGroup (Database D Y) ℂ :=
  piKron_mem_unitaryGroup fun x ↦ by
    by_cases hx : x ∈ H
    · rw [iteT hx]
      exact one_mem _
    · rw [iteF hx]
      exact cellCompress_mem_unitaryGroup Y

/-- A nonzero entry of `offCompress H` keeps the cells of `H`. -/
theorem offCompress_apply_ne_zero {H : Finset D} {Db Db' : Database D Y}
    (h : offCompress H Db Db' ≠ 0) {x : D} (hx : x ∈ H) : Db x = Db' x := by
  rw [offCompress, piKron_apply] at h
  have h' := Finset.prod_ne_zero_iff.mp h x (Finset.mem_univ x)
  rw [iteT hx] at h'
  by_contra hne
  exact h' (one_apply_ne hne)

theorem cellCompress_apply_none (a : Option Y) : cellCompress Y a none = cellUniform Y a := by
  cases a
  · rw [cellCompress_none_none, cellUniform_none]
  · rw [cellCompress_some_none, cellUniform_some]

/-- The hardwired cells of a classical partial table. -/
def hwDom (W : Database D Y) : Finset D := Finset.univ.filter fun x ↦ (W x).isSome

theorem not_mem_hwDom {W : Database D Y} {x : D} (h : W x = none) : x ∉ hwDom W := by
  simp [hwDom, h]

/-- Empty the cells of `S`. -/
def clearCells (S : Finset D) (Db : Database D Y) : Database D Y :=
  fun x ↦ if x ∈ S then none else Db x

/-! ## Operators on the workspace and the database -/

theorem lift_mulVec_apply (M : Matrix (Database D Y) (Database D Y) ℂ)
    (ψ : E × Database D Y → ℂ) (e : E) (Db : Database D Y) :
    (((1 : Matrix E E ℂ) ⊗ₖ M) *ᵥ ψ) (e, Db) = ∑ Db', M Db Db' * ψ (e, Db') := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
  · simp [kroneckerMap_apply]
  · intro e' _ he'
    simp [kroneckerMap_apply, one_apply_ne (Ne.symm he')]
  · simp

theorem lift_mul_mulVec (A B : Matrix (Database D Y) (Database D Y) ℂ)
    (ψ : E × Database D Y → ℂ) :
    ((1 : Matrix E E ℂ) ⊗ₖ A) *ᵥ (((1 : Matrix E E ℂ) ⊗ₖ B) *ᵥ ψ) =
      ((1 : Matrix E E ℂ) ⊗ₖ (A * B)) *ᵥ ψ := by
  rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul]

theorem lift_diagonal_mulVec (f : Database D Y → ℂ) (φ : E × Database D Y → ℂ) (e : E)
    (Db : Database D Y) :
    (((1 : Matrix E E ℂ) ⊗ₖ diagonal f) *ᵥ φ) (e, Db) = f Db * φ (e, Db) := by
  rw [lift_mulVec_apply]
  simp [diagonal_apply, ite_mul]

/-- **Empty cells factor out of the decompression.** If `ψ` is empty on `S`, decompressing the
cells of `S` gives the uniform superposition `|+⟩` on each of them. -/
theorem lift_offCompress_empty {H S : Finset D} (hHS : Disjoint H S) {ψ : E × Database D Y → ℂ}
    (hψ : ∀ e Db, ψ (e, Db) ≠ 0 → ∀ x ∈ S, Db x = none) (e : E) (Db : Database D Y) :
    (((1 : Matrix E E ℂ) ⊗ₖ offCompress H) *ᵥ ψ) (e, Db) =
      (∏ x ∈ S, cellUniform Y (Db x)) *
        (((1 : Matrix E E ℂ) ⊗ₖ offCompress (H ∪ S)) *ᵥ ψ) (e, clearCells S Db) := by
  rw [lift_mulVec_apply, lift_mulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Db' _ ↦ ?_
  by_cases h0 : ψ (e, Db') = 0
  · simp [h0]
  have hS := hψ e Db' h0
  rw [← mul_assoc]
  congr 1
  have hpt : ∀ x, (if x ∈ H then (1 : Matrix (Option Y) (Option Y) ℂ) else cellCompress Y)
      (Db x) (Db' x) = (if x ∈ S then cellUniform Y (Db x) else 1) *
        (if x ∈ H ∪ S then (1 : Matrix (Option Y) (Option Y) ℂ) else cellCompress Y)
          (clearCells S Db x) (Db' x) := by
    intro x
    by_cases hx : x ∈ S
    · have hxH : x ∉ H := Finset.disjoint_right.mp hHS hx
      rw [iteF hxH, iteT hx, iteT (Finset.mem_union_right H hx), hS x hx, clearCells,
        iteT hx, one_apply_eq, mul_one, cellCompress_apply_none]
    · have hu : x ∈ H ∪ S ↔ x ∈ H := by simp [hx]
      rw [iteF hx, one_mul, clearCells, iteF hx]
      by_cases hxH : x ∈ H
      · rw [iteT hxH, iteT (hu.2 hxH)]
      · rw [iteF hxH, iteF (fun h ↦ hxH (hu.1 h))]
  simp only [offCompress, piKron_apply]
  rw [Finset.prod_congr rfl fun x _ ↦ hpt x, Finset.prod_mul_distrib, Finset.prod_ite_mem,
    Finset.univ_inter]

/-! ## The runtime's reads along a transcript -/

/-- The runtime's reads of the cells of `tr` with their values, the first read rightmost. -/
noncomputable def readPath (W : Database D Y) :
    List (D × Y) → Matrix (Database D Y) (Database D Y) ℂ
  | [] => 1
  | p :: tr => readPath W tr * cellRead W p.1 (some p.2)

/-- **The stopped scan of `ds` against the runtime, branch `tr`**: the runtime reads the cells of
`ds` in order with outcomes the entries of `tr`, stopping at the first accepted value or at the
end of `ds`; a transcript off this shape is not a branch. -/
noncomputable def scanRead (hit : Y → Bool) (W : Database D Y) :
    List D → List (D × Y) → Matrix (Database D Y) (Database D Y) ℂ
  | [], [] => 1
  | d :: ds, p :: tr =>
    if p.1 = d then
      if hit p.2 = true then (if tr = [] then cellRead W d (some p.2) else 0)
      else scanRead hit W ds tr * cellRead W d (some p.2)
    else 0
  | _, _ => 0

theorem scanRead_of_shape {hit : Y → Bool} {W : Database D Y} {ds : List D}
    {tr : List (D × Y)} (h : ScanShape hit ds tr) : scanRead hit W ds tr = readPath W tr := by
  induction ds generalizing tr with
  | nil =>
    cases tr with
    | nil => rfl
    | cons _ _ => simp [ScanShape] at h
  | cons d ds ih =>
    cases tr with
    | nil => simp [ScanShape] at h
    | cons p tr =>
      obtain ⟨x, y⟩ := p
      obtain ⟨h1, h2⟩ := h
      dsimp only at h1 h2
      subst h1
      cases hh : hit y
      · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h2
        simp only [scanRead, hh, Bool.false_eq_true, ↓reduceIte, ih h2, readPath]
      · simp only [hh, ↓reduceIte] at h2
        subst h2
        simp [scanRead, hh, readPath]

theorem scanRead_of_not_shape {hit : Y → Bool} {W : Database D Y} {ds : List D}
    {tr : List (D × Y)} (h : ¬ScanShape hit ds tr) : scanRead hit W ds tr = 0 := by
  induction ds generalizing tr with
  | nil =>
    cases tr with
    | nil => exact absurd trivial h
    | cons _ _ => rfl
  | cons d ds ih =>
    cases tr with
    | nil => rfl
    | cons p tr =>
      obtain ⟨x, y⟩ := p
      simp only [ScanShape, not_and] at h
      by_cases h1 : x = d
      · subst h1
        have h2 := h rfl
        cases hh : hit y
        · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h2
          simp only [scanRead, hh, Bool.false_eq_true, ↓reduceIte, ih h2, Matrix.zero_mul]
        · simp only [hh, ↓reduceIte] at h2
          simp [scanRead, hh, h2]
      · simp [scanRead, h1]

/-- A nonzero entry of the reads along `tr` keeps every unvisited cell. -/
theorem readPath_apply_ne_zero {W : Database D Y} {tr : List (D × Y)} {Db Db' : Database D Y}
    (h : readPath W tr Db Db' ≠ 0) {x : D} (hx : x ∉ scanCells tr) : Db x = Db' x := by
  induction tr generalizing Db' with
  | nil =>
    by_contra hne
    exact h (one_apply_ne fun he ↦ hne (he ▸ rfl))
  | cons p tr ih =>
    rw [readPath, Matrix.mul_apply] at h
    obtain ⟨D₁, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hxp : x ≠ p.1 := fun he ↦ hx (mem_scanCells.2 ⟨p, List.mem_cons_self, he.symm⟩)
    have hxt : x ∉ scanCells tr := fun h' ↦ hx (by
      obtain ⟨q, hq, rfl⟩ := mem_scanCells.1 h'
      exact mem_scanCells.2 ⟨q, List.mem_cons_of_mem _ hq, rfl⟩)
    rw [ih (left_ne_zero_of_mul h₁) hxt]
    exact cellRead_apply_ne_zero (right_ne_zero_of_mul h₁) x hxp

variable [Nonempty Y]

/-- **A read in the partially decompressed basis is diagonal.** -/
theorem offCompress_mul_cellRead {H : Finset D} {W : Database D Y} {x : D} (hx : x ∉ H)
    (hW : W x = none) (o : Option Y) :
    offCompress H * cellRead W x o =
      diagonal (fun Db : Database D Y ↦ if Db x = o then (1 : ℂ) else 0) * offCompress H := by
  have hr : cellRead W x o = compressAt Y x *
      diagonal (fun Db : Database D Y ↦ if Db x = o then (1 : ℂ) else 0) * compressAt Y x := by
    simp [cellRead, hW]
  rw [hr, diagonal_cell_eq_piKron, offCompress, compressAt]
  simp only [piKron_mul]
  congr 1
  funext y
  by_cases hy : y = x
  · subst hy
    simp only [hx, ↓reduceIte, Pi.mulSingle_eq_same, Function.update_self]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cellCompress_mul_self, Matrix.one_mul]
  · simp [hy]

/-- The reads along `tr` in the partially decompressed basis: the projector on the databases
fitting `tr`. -/
theorem offCompress_mul_readPath {H : Finset D} {W : Database D Y} {tr : List (D × Y)}
    (hH : ∀ p ∈ tr, p.1 ∉ H) (hW : ∀ p ∈ tr, W p.1 = none) :
    offCompress H * readPath W tr =
      diagonal (fun Db : Database D Y ↦ if ∀ p ∈ tr, Db p.1 = some p.2 then (1 : ℂ) else 0) *
        offCompress H := by
  induction tr with
  | nil => simp [readPath]
  | cons p tr ih =>
    simp only [List.forall_mem_cons] at hH hW
    rw [readPath, ← Matrix.mul_assoc, ih hH.2 hW.2, Matrix.mul_assoc,
      offCompress_mul_cellRead hH.1 hW.1, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2
    funext Db
    by_cases h1 : ∀ q ∈ tr, Db q.1 = some q.2 <;> by_cases h2 : Db p.1 = some p.2 <;>
      simp_all

/-! ## The decompressed view of a hardwired state -/

/-- **The decompressed view of a hardwired state `(W, ψ)`**: the cells of `W` show their
hardwired values, the other cells are decompressed. -/
noncomputable def decView (W : Database D Y) (ψ : E × Database D Y → ℂ) :
    E × Database D Y → ℂ :=
  fun p ↦ if ∀ x ∈ hwDom W, p.2 x = W x then
    (((1 : Matrix E E ℂ) ⊗ₖ offCompress (hwDom W)) *ᵥ ψ) (p.1, clearCells (hwDom W) p.2)
  else 0

omit [Nonempty Y] in
/-- With nothing hardwired, the view is the full decompression. -/
theorem decView_empty (ψ : E × Database D Y → ℂ) :
    decView Database.empty ψ = ((1 : Matrix E E ℂ) ⊗ₖ compressAll D Y) *ᵥ ψ := by
  have hd : hwDom (Database.empty : Database D Y) = ∅ := by simp [hwDom]
  funext p
  have hc : clearCells (∅ : Finset D) p.2 = p.2 := by funext x; simp [clearCells]
  simp [decView, hd, hc, offCompress_empty]

/-- Hardwire the transcript over the prior hardwired cells. -/
def hwProgram (tr : List (D × Y)) (W : Database D Y) : Database D Y :=
  fun d ↦ (tr.lookup d).or (W d)

omit [Nonempty Y] in
/-- **Programming touches only visited cells.** -/
theorem hwProgram_of_not_mem {tr : List (D × Y)} (W : Database D Y) {d : D}
    (h : d ∉ scanCells tr) : hwProgram tr W d = W d := by
  simp [hwProgram, lookup_eq_none h]

omit [Nonempty Y] in
/-- Programming touches no cell outside the scanned window. -/
theorem hwProgram_grindR_of_not_mem (hit : Y → Bool) (g : D → Y) {ds : List D}
    (W : Database D Y) {d : D} (h : d ∉ ds) : hwProgram (grindR hit g ds) W d = W d :=
  hwProgram_of_not_mem W fun hd ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_scanCells.1 hd
    exact h ((scanShape_grindR hit g ds).mem hp)

omit [Nonempty Y] in
theorem hwProgram_of_fits {tr : List (D × Y)} {g : D → Y} (hg : ∀ p ∈ tr, g p.1 = p.2)
    (W : Database D Y) {p : D × Y} (hp : p ∈ tr) : hwProgram tr W p.1 = some p.2 := by
  rw [hwProgram, lookup_of_fits hg (mem_scanCells.2 ⟨p, hp, rfl⟩), hg p hp, Option.some_or]

omit [Nonempty Y] in
/-- On a hardwired total table, hardwiring a transcript is `program`. -/
theorem hwProgram_ofFun (tr : List (D × Y)) (f : D → Y) :
    hwProgram tr (Database.ofFun f) = Database.ofFun (program tr f) := by
  funext d
  simp only [hwProgram, Database.ofFun_apply, program]
  cases tr.lookup d <;> rfl

omit [Nonempty Y] in
theorem hwDom_hwProgram (tr : List (D × Y)) (W : Database D Y) :
    hwDom (hwProgram tr W) = hwDom W ∪ scanCells tr := by
  ext x
  have e1 : x ∈ hwDom (hwProgram tr W) ↔ ((tr.lookup x).or (W x)).isSome := by
    simp [hwDom, hwProgram]
  have e2 : x ∈ hwDom W ↔ (W x).isSome := by simp [hwDom]
  rw [Finset.mem_union, e1, e2, ← lookup_isSome_iff]
  cases tr.lookup x <;> cases W x <;> simp

/-- **The decompressed view of the reads along `tr`** on a state empty on the visited cells. -/
theorem decView_readPath (W : Database D Y) (tr : List (D × Y)) (ψ : E × Database D Y → ℂ)
    (hW : ∀ p ∈ tr, W p.1 = none)
    (hψ : ∀ e Db, ψ (e, Db) ≠ 0 → ∀ x ∈ scanCells tr, Db x = none) (e : E)
    (Db : Database D Y) :
    decView W (((1 : Matrix E E ℂ) ⊗ₖ readPath W tr) *ᵥ ψ) (e, Db) =
      if (∀ x ∈ hwDom W, Db x = W x) ∧ ∀ p ∈ tr, Db p.1 = some p.2 then
        cellAmp Y ^ (scanCells tr).card *
          (((1 : Matrix E E ℂ) ⊗ₖ offCompress (hwDom W ∪ scanCells tr)) *ᵥ ψ)
            (e, clearCells (hwDom W ∪ scanCells tr) Db)
      else 0 := by
  have hH : ∀ p ∈ tr, p.1 ∉ hwDom W := fun p hp ↦ not_mem_hwDom (hW p hp)
  have hdisj : Disjoint (hwDom W) (scanCells tr) := Finset.disjoint_right.2 fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_scanCells.1 hx
    exact hH p hp
  have hcl : ∀ p ∈ tr, clearCells (hwDom W) Db p.1 = Db p.1 := fun p hp ↦ by
    simp [clearCells, hH p hp]
  have hcc : clearCells (hwDom W ∪ scanCells tr) Db =
      clearCells (scanCells tr) (clearCells (hwDom W) Db) := by
    funext x
    by_cases h1 : x ∈ hwDom W <;> by_cases h2 : x ∈ scanCells tr <;> simp [clearCells, h1, h2]
  simp only [decView]
  rw [lift_mul_mulVec, offCompress_mul_readPath hH hW, ← lift_mul_mulVec, lift_diagonal_mulVec,
    lift_offCompress_empty hdisj hψ, hcc]
  by_cases h1 : ∀ x ∈ hwDom W, Db x = W x
  · by_cases h2 : ∀ p ∈ tr, Db p.1 = some p.2
    · have h2' : ∀ p ∈ tr, clearCells (hwDom W) Db p.1 = some p.2 := fun p hp ↦
        (hcl p hp).trans (h2 p hp)
      rw [iteT h1, iteT (show (∀ x ∈ hwDom W, Db x = W x) ∧ ∀ p ∈ tr, Db p.1 = some p.2 from
        ⟨h1, h2⟩), iteT h2', one_mul]
      congr 1
      rw [Finset.prod_congr rfl (g := fun _ ↦ cellAmp Y) fun x hx ↦ ?_, Finset.prod_const]
      obtain ⟨p, hp, rfl⟩ := mem_scanCells.1 hx
      rw [h2' p hp, cellUniform_some]
    · have h2' : ¬∀ p ∈ tr, clearCells (hwDom W) Db p.1 = some p.2 := fun h ↦
        h2 fun p hp ↦ (hcl p hp).symm.trans (h p hp)
      rw [iteT h1, iteF (show ¬((∀ x ∈ hwDom W, Db x = W x) ∧ ∀ p ∈ tr, Db p.1 = some p.2) from
        fun h ↦ h2 h.2), iteF h2', zero_mul]
  · rw [iteF h1, iteF (show ¬((∀ x ∈ hwDom W, Db x = W x) ∧ ∀ p ∈ tr, Db p.1 = some p.2) from
      fun h ↦ h1 h.1)]

omit [Nonempty Y] in
/-- **The decompressed view of the programmed state.** -/
theorem decView_hwProgram (W : Database D Y) {tr : List (D × Y)} {g : D → Y}
    (hg : ∀ p ∈ tr, g p.1 = p.2) (hW : ∀ p ∈ tr, W p.1 = none) (ψ : E × Database D Y → ℂ)
    (e : E) (Db : Database D Y) :
    decView (hwProgram tr W) ψ (e, Db) =
      if (∀ x ∈ hwDom W, Db x = W x) ∧ ∀ p ∈ tr, Db p.1 = some p.2 then
        (((1 : Matrix E E ℂ) ⊗ₖ offCompress (hwDom W ∪ scanCells tr)) *ᵥ ψ)
          (e, clearCells (hwDom W ∪ scanCells tr) Db)
      else 0 := by
  have hdisj : ∀ x ∈ hwDom W, x ∉ scanCells tr := fun x hx hs ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_scanCells.1 hs
    exact not_mem_hwDom (hW p hp) hx
  have hiff : (∀ x ∈ hwDom W ∪ scanCells tr, Db x = hwProgram tr W x) ↔
      (∀ x ∈ hwDom W, Db x = W x) ∧ ∀ p ∈ tr, Db p.1 = some p.2 := by
    constructor
    · intro h
      refine ⟨fun x hx ↦ ?_, fun p hp ↦ ?_⟩
      · rw [h x (Finset.mem_union_left _ hx), hwProgram_of_not_mem W (hdisj x hx)]
      · rw [h p.1 (Finset.mem_union_right _ (mem_scanCells.2 ⟨p, hp, rfl⟩)),
          hwProgram_of_fits hg W hp]
    · rintro ⟨h1, h2⟩ x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · rw [hwProgram_of_not_mem W (hdisj x hx), h1 x hx]
      · obtain ⟨p, hp, rfl⟩ := mem_scanCells.1 hx
        rw [h2 p hp, hwProgram_of_fits hg W hp]
  simp only [decView, hwDom_hwProgram]
  exact if_congr hiff rfl rfl

/-- **Off-record coupling of the stopped scan.** On a state whose window `ds` is neither
hardwired nor recorded, the real branch of the transcript `tr = grindR hit g ds` is, in the
decompressed view, `|Y|^(-k/2)` times the unchanged compressed state with `tr` hardwired over the
prior cells, every rejected trial included. -/
theorem decView_scanRead_grindR (hit : Y → Bool) (W : Database D Y) (g : D → Y) (ds : List D)
    (ψ : E × Database D Y → ℂ) (hW : ∀ d ∈ ds, W d = none)
    (hψ : ∀ e Db, ψ (e, Db) ≠ 0 → ∀ d ∈ ds, Db d = none) :
    decView W (((1 : Matrix E E ℂ) ⊗ₖ scanRead hit W ds (grindR hit g ds)) *ᵥ ψ) =
      cellAmp Y ^ (scanCells (grindR hit g ds)).card •
        decView (hwProgram (grindR hit g ds) W) ψ := by
  have hs := scanShape_grindR hit g ds
  have hW' : ∀ p ∈ grindR hit g ds, W p.1 = none := fun p hp ↦ hW _ (hs.mem hp)
  rw [scanRead_of_shape hs]
  funext ⟨e, Db⟩
  rw [Pi.smul_apply, decView_readPath W _ ψ hW' (fun e Db h x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_scanCells.1 hx
      exact hψ e Db h _ (hs.mem hp)),
    decView_hwProgram W (grindR_fits hit g ds) hW' ψ, smul_eq_mul, mul_ite, mul_zero]

/-- A transcript no table produces has zero amplitude. -/
theorem decView_scanRead_of_forall_ne (hit : Y → Bool) (W : Database D Y) (ds : List D)
    {tr : List (D × Y)} (ψ : E × Database D Y → ℂ) (hW : ∀ d ∈ ds, W d = none)
    (hψ : ∀ e Db, ψ (e, Db) ≠ 0 → ∀ d ∈ ds, Db d = none)
    (h : ∀ g : D → Y, grindR hit g ds ≠ tr) :
    decView W (((1 : Matrix E E ℂ) ⊗ₖ scanRead hit W ds tr) *ᵥ ψ) = 0 := by
  by_cases hs : ScanShape hit ds tr
  · rw [scanRead_of_shape hs]
    funext ⟨e, Db⟩
    rw [decView_readPath W tr ψ (fun p hp ↦ hW _ (hs.mem hp)) (fun e Db h x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_scanCells.1 hx
      exact hψ e Db h _ (hs.mem hp)), iteF, Pi.zero_apply]
    rintro ⟨-, h2⟩
    refine h (fun d ↦ (Db d).getD (Classical.arbitrary Y)) ((grindR_eq_iff _ _ _ _).2 ⟨hs, ?_⟩)
    intro p hp
    simp [h2 p hp]
  · rw [scanRead_of_not_shape hs]
    have h0 : ((1 : Matrix E E ℂ) ⊗ₖ (0 : Matrix (Database D Y) (Database D Y) ℂ)) = 0 := by
      ext
      simp [kroneckerMap_apply]
    funext p
    simp [decView, h0]

/-! ## Weights -/

omit [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y] [Nonempty Y] in
theorem nsq_smul {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : nsq (c • v) = ‖c‖ ^ 2 * nsq v := by
  simp [nsq, mul_pow, Finset.mul_sum]

theorem norm_cellAmp_pow_sq (k : ℕ) :
    ‖cellAmp Y ^ k‖ ^ 2 = ((Fintype.card Y : ℝ) ^ k)⁻¹ := by
  have h : ‖cellAmp Y‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    rw [cellAmp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, h, inv_pow]

/-- **The decompressed view is an isometry** on states with empty hardwired database cells. -/
theorem nsq_decView (W : Database D Y) (φ : E × Database D Y → ℂ)
    (hφ : ∀ e Db, φ (e, Db) ≠ 0 → ∀ x ∈ hwDom W, Db x = none) :
    nsq (decView W φ) = nsq φ := by
  have hΦ : ∀ e Db, (((1 : Matrix E E ℂ) ⊗ₖ offCompress (hwDom W)) *ᵥ φ) (e, Db) ≠ 0 →
      ∀ x ∈ hwDom W, Db x = none := by
    intro e Db h x hx
    rw [lift_mulVec_apply] at h
    obtain ⟨Db', -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [offCompress_apply_ne_zero (left_ne_zero_of_mul h') hx]
    exact hφ e Db' (right_ne_zero_of_mul h') x hx
  have hU : ((1 : Matrix E E ℂ) ⊗ₖ offCompress (hwDom W)) ∈
      unitaryGroup (E × Database D Y) ℂ :=
    kronecker_mem_unitary (one_mem _) (offCompress_mem_unitaryGroup (hwDom W))
  rw [← nsq_unitary_mulVec hU φ]
  simp only [nsq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hl : ∀ Db : Database D Y, ‖decView W φ (e, Db)‖ ^ 2 =
      if ∀ x ∈ hwDom W, Db x = W x then
        ‖(((1 : Matrix E E ℂ) ⊗ₖ offCompress (hwDom W)) *ᵥ φ) (e, clearCells (hwDom W) Db)‖ ^ 2
      else 0 := by
    intro Db
    by_cases h : ∀ x ∈ hwDom W, Db x = W x
    · simp only [decView]
      rw [iteT h, iteT h]
    · simp only [decView]
      rw [iteF h, iteF h, norm_zero, zero_pow two_ne_zero]
  have hR : ∑ Db : Database D Y,
      ‖(((1 : Matrix E E ℂ) ⊗ₖ offCompress (hwDom W)) *ᵥ φ) (e, Db)‖ ^ 2 =
      ∑ Db ∈ Finset.univ.filter (fun Db : Database D Y ↦ ∀ x ∈ hwDom W, Db x = none),
        ‖(((1 : Matrix E E ℂ) ⊗ₖ offCompress (hwDom W)) *ᵥ φ) (e, Db)‖ ^ 2 :=
    (Finset.sum_filter_of_ne fun Db _ h ↦ hΦ e Db fun h0 ↦ h (by rw [h0, norm_zero,
      zero_pow two_ne_zero])).symm
  rw [Finset.sum_congr rfl fun Db _ ↦ hl Db, ← Finset.sum_filter, hR]
  refine Finset.sum_nbij' (clearCells (hwDom W)) (fun Db x ↦ if x ∈ hwDom W then W x else Db x)
    ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro Db _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx
    simp [clearCells, hx]
  · intro Db _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx
    simp [hx]
  · intro Db hDb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hDb
    funext x
    by_cases hx : x ∈ hwDom W
    · simp [hx, hDb x hx]
    · simp [clearCells, hx]
  · intro Db hDb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hDb
    funext x
    by_cases hx : x ∈ hwDom W
    · simp [clearCells, hx, hDb x hx]
    · simp [clearCells, hx]

/-- **The branch weight is the fresh law**: the real branch of `tr = grindR hit g ds` has weight
`|Y|^(-k)` times the weight of the state. -/
theorem nsq_scanRead_grindR (hit : Y → Bool) (W : Database D Y) (g : D → Y) (ds : List D)
    (ψ : E × Database D Y → ℂ) (hW : ∀ d ∈ ds, W d = none)
    (hψ : ∀ e Db, ψ (e, Db) ≠ 0 → ∀ d ∈ ds, Db d = none)
    (hψW : ∀ e Db, ψ (e, Db) ≠ 0 → ∀ x ∈ hwDom W, Db x = none) :
    nsq (((1 : Matrix E E ℂ) ⊗ₖ scanRead hit W ds (grindR hit g ds)) *ᵥ ψ) =
      freshLaw hit ds (grindR hit g ds) * nsq ψ := by
  have hs := scanShape_grindR hit g ds
  have hφ : ∀ e Db, (((1 : Matrix E E ℂ) ⊗ₖ scanRead hit W ds (grindR hit g ds)) *ᵥ ψ) (e, Db)
      ≠ 0 → ∀ x ∈ hwDom W, Db x = none := by
    intro e Db h x hx
    rw [scanRead_of_shape hs, lift_mulVec_apply] at h
    obtain ⟨Db', -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hxs : x ∉ scanCells (grindR hit g ds) := fun hxs ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_scanCells.1 hxs
      simp [hwDom, hW _ (hs.mem hp)] at hx
    rw [readPath_apply_ne_zero (left_ne_zero_of_mul h') hxs]
    exact hψW e Db' (right_ne_zero_of_mul h') x hx
  have hψ' : ∀ e Db, ψ (e, Db) ≠ 0 → ∀ x ∈ hwDom (hwProgram (grindR hit g ds) W),
      Db x = none := by
    intro e Db h x hx
    rw [hwDom_hwProgram] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hψW e Db h x hx
    · obtain ⟨p, hp, rfl⟩ := mem_scanCells.1 hx
      exact hψ e Db h _ (hs.mem hp)
  rw [← nsq_decView W _ hφ, decView_scanRead_grindR hit W g ds ψ hW hψ, nsq_smul,
    nsq_decView _ ψ hψ', freshLaw_grindR, norm_cellAmp_pow_sq]

/-- **The branches exhaust the weight**: summed over the producible transcripts, the real
branches have the weight of the state, so no other outcome of the reads has weight. -/
theorem sum_nsq_scanRead (hit : Y → Bool) (W : Database D Y) (ds : List D)
    (ψ : E × Database D Y → ℂ) (hW : ∀ d ∈ ds, W d = none)
    (hψ : ∀ e Db, ψ (e, Db) ≠ 0 → ∀ d ∈ ds, Db d = none)
    (hψW : ∀ e Db, ψ (e, Db) ≠ 0 → ∀ x ∈ hwDom W, Db x = none) :
    ∑ tr ∈ Finset.univ.image (fun g : D → Y ↦ grindR hit g ds),
      nsq (((1 : Matrix E E ℂ) ⊗ₖ scanRead hit W ds tr) *ᵥ ψ) = nsq ψ := by
  rw [Finset.sum_congr rfl (g := fun tr ↦ freshLaw hit ds tr * nsq ψ) fun tr htr ↦ by
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 htr
      exact nsq_scanRead_grindR hit W g ds ψ hW hψ hψW,
    ← Finset.sum_mul, sum_freshLaw, one_mul]

end leanSphincs.QuantumGame.Stopped.Couple
