module

public import Proof.Quantum.Stopped.Couple
public import Proof.Quantum.Stopped.Persistence

@[expose] public section

open Matrix
open scoped Kronecker

namespace leanSphincs.QuantumGame.Stopped.Engine

open _root_.Quantum Couple

variable {D Y V E : Type} [DecidableEq D] (e : Engine D Y V)

/-- All previously visited cells are hardwired, no unqueried message has any
hardwired digest, and structural hardwires agree with the current table. -/
structure Saved (s : State D Y V) (W : Database D Y) : Prop where
  fits : ∀ d y, W d = some y → s.table d = y
  available : ∀ m, s.cache m = none → ∀ b, W (e.addr m b) = none
  remembers : ∀ m t, s.cache m = some t → ∀ p ∈ t.trials, W p.1 = some p.2

theorem saved_empty (f : D → Y) : e.Saved (start f) Database.empty := by
  constructor <;> simp [start]

variable {e} {s : State D Y V} {W : Database D Y} {m : Req}

theorem Saved.window (h : e.Saved s W) (hm : s.cache m = none) (b : Base) :
    ∀ d ∈ e.cells m b, W d = none := by
  intro d hd
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hd
  exact h.available m hm _

theorem Saved.cached (h : e.Saved s W) {t : Ticket D Y} (hm : s.cache m = some t)
    (b : Base) (g : D → Y) : e.Saved (e.step s m b g) W := by
  rw [e.step_cached _ _ _ _ hm]
  exact ⟨h.fits, h.available, h.remembers⟩

variable [Fintype D] [Fintype Y] [DecidableEq Y]

theorem Saved.commit (h : e.Saved s W) (hs : e.Separate) (hm : s.cache m = none)
    (b : Base) (g : D → Y) :
    e.Saved (e.commit s m (e.scan m b g)) (hwProgram (e.scan m b g).trials W) := by
  let tr := grindR e.hit g (e.cells m b)
  have prior (d : D) (y : Y) (hd : W d = some y) : d ∉ e.cells m b := fun he ↦ by
    rw [h.window hm b d he] at hd; contradiction
  constructor
  · intro d y hy
    change hwProgram tr W d = some y at hy
    change program tr s.table d = y
    simp only [hwProgram, program] at hy ⊢
    cases hx : tr.lookup d with
    | none => rw [hx, Option.none_or] at hy; exact h.fits _ _ hy
    | some z => rw [hx, Option.some_or] at hy; exact Option.some.inj hy
  · intro k hk c
    by_cases he : k = m
    · subst k; simp [Engine.commit, insert] at hk
    · simp only [Engine.commit, insert, Function.update_of_ne he] at hk
      refine (hwProgram_grindR_of_not_mem e.hit g (ds := e.cells m b) W ?_).trans
        (h.available k hk c)
      intro hd
      obtain ⟨_, _, heq⟩ := List.mem_map.1 hd
      exact he (hs _ _ _ _ heq.symm)
  · intro k t ht p hp
    by_cases he : k = m
    · subst k
      simp only [Engine.commit, insert, Function.update_self, Option.some.injEq] at ht
      subst t
      exact hwProgram_of_fits (grindR_fits e.hit g (e.cells m b)) W hp
    · simp only [Engine.commit, insert, Function.update_of_ne he] at ht
      have hw := h.remembers k t ht p hp
      exact (hwProgram_grindR_of_not_mem e.hit g W (prior _ _ hw)).trans hw

variable [Fintype E] [DecidableEq E] [Nonempty Y]

/-- One fresh request: the real branch and the newly programmed state coincide in the
public view, with the exact amplitude for the *whole* ticket. The successor invariant
is independent of whether the response is a signature or `none`. -/
theorem off_record (h : e.Saved s W) (hs : e.Separate) (hm : s.cache m = none)
    (b : Base) (g : D → Y) (ψ : E × Database D Y → ℂ)
    (hψ : ∀ a db, ψ (a, db) ≠ 0 → ∀ d ∈ e.cells m b, db d = none) :
    let t := e.scan m b g
    let W' := hwProgram t.trials W
    e.Saved (e.step s m b g) W' ∧
      decView W (((1 : Matrix E E ℂ) ⊗ₖ scanRead e.hit W (e.cells m b) t.trials) *ᵥ ψ) =
        cellAmp Y ^ (scanCells t.trials).card • decView W' ψ := by
  rw [e.step_new _ _ _ _ hm]
  exact ⟨h.commit hs hm b g,
    decView_scanRead_grindR e.hit W g (e.cells m b) ψ (h.window hm b) hψ⟩

end leanSphincs.QuantumGame.Stopped.Engine
