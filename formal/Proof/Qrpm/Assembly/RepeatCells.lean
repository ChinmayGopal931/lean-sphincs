module

public import Proof.Qrpm.Assembly.RepeatPage

@[expose] public section

/-!
# The cells of a page are fixed on the page

On `PageD π L`, every physical read cell of the page (`pageReg π L`) holds one fixed value
(`pageD_cells`), channel by channel.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open QuantumBridge

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (π : Equiv.Perm (X × Z))

/-- **Every cell of a page holds a fixed value on the page.** -/
theorem pageD_cells (L : List Call) :
    (∀ z ∈ (pageReg π L).1, ∃ v, PageD (S := S) (M := M) π L ⊆ {s | s.1.1 z = some v}) ∧
    (∀ x ∈ (pageReg π L).2.1, ∃ v, PageD (S := S) (M := M) π L ⊆ {s | s.1.2.1 x = some v}) ∧
    (∀ x ∈ (pageReg π L).2.2, ∃ v, PageD (S := S) (M := M) π L ⊆ {s | s.1.2.2 x = some v}) := by
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact ⟨c.2.2.2, fun s hs ↦ (hs c hc).2.2⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨c.2.1, fun s hs ↦ (hs c hc).1⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨c.2.2.1, fun s hs ↦ (hs c hc).2.1⟩

end leanSphincs.QuantumGame.Qrpm.Trial
