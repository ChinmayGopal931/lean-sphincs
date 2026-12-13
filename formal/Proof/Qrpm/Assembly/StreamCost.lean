module

public import Proof.Quantum.Curves.Static
public import Proof.Qrpm.Assembly.EventTerms
public import Proof.Qrpm.Assembly.EventVerify

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Event

open Spec leanSphincs.Quantum _root_.Quantum.Xmss.Hybrid Security.ForsPrice
  leanSphincs.Base.Domination
open scoped ENNReal

/-- Price the entire fresh-transition sum and the final verification together.
`c` is a stream-dependent squared read/program cost. No independence between it
and the price of the stream is used. -/
theorem stream_cost (p : Profile) {n q Nh K T : ℕ} (hn : n ≤ p.limit)
    (hq : q ≤ 2 ^ 65) (hK : Nh + K ≤ 2 ^ 48) (hT : T ≤ 2 ^ 68)
    (c : (Fin n → @View p.params) → ℝ≥0∞) :
    letI := p.params
    let l := Curves.Qrpm.budget p q
    uavg (fun s : Fin n → View ↦
      ((∑ j ∈ Finset.range (6*q), (6 * qrpmRate (Nh + (j + K + 1))
          (Expectation.disclosedOf s)) ^ (2⁻¹ : ℝ)) +
        verifierReads * qrpmRate T (Expectation.disclosedOf s) ^ (2⁻¹ : ℝ) +
        (c s) ^ (2⁻¹ : ℝ)) ^ 2) ≤ (l.fresh + l.verifier + uavg c ^ (2⁻¹ : ℝ)) ^ 2 := by
  let _ := p.params
  let cost := fun s : Fin n → View ↦ price (Expectation.disclosedOf s)
  have hc : uavg cost ≤ Curves.priceBound p := by
    simpa only [uavg, cost, Expectation.streamPrice, freshAvg, Finset.card_univ] using
      Curves.stream_le p hn
  have h : Nh + (6*q + K) ≤ 2 ^ 68 := by norm_num at hq hK ⊢; omega
  let A := ((6*q : ℕ) : ℝ≥0∞) * (6 * freshK) ^ (2⁻¹ : ℝ) + verifierReads * freshK ^ (2⁻¹ : ℝ)
  let B := ((6*q : ℕ) : ℝ≥0∞) * (6 : ℝ≥0∞) ^ (2⁻¹ : ℝ) + verifierReads
  refine le_trans ?_ ((uavg_event_le A B cost c).trans (pow_le_pow_left' (add_le_add ?_ le_rfl) 2))
  · exact uavg_mono fun s ↦ pow_le_pow_left'
      (add_le_add (freshAmp_le h hT verifierReads (Expectation.disclosedOf s)) le_rfl) 2
  · refine le_trans ?_ (add_le_add (Curves.Qrpm.fresh_le' p q Curves.Qrpm.freshK_le hc)
      (Curves.Qrpm.verifier_le p q (v := verifierReads) (by decide) Curves.Qrpm.freshK_le hc))
    apply le_of_eq
    unfold A B freshK
    push_cast
    ring

end leanSphincs.QuantumGame.Qrpm.Event
