-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/ChartDecoding.lean (recovery theorem: a proper chart from a legal mark and the complete native words)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/ChartDecoding.lean (dependency closure of the cell admission)
import SkewGluing.Decoder
import SkewGluing.FoldSupplied.Areas

/-!
# Proper charts from complete native boundary words

The marked decoder takes a full legal mark and its actual phases. It consumes the entire
closed words at every fixed slot, including the two ends. A one-cell outer is not a proper chart.
-/

namespace SkewAreaInduction

open SkewGluing MarkedInner

/-- Decode a specified parent from its complete native words in a supplied legal mark.
Return both strict occupied-area receipts on that same parent. -/
theorem proper_chart_of_native_words {ω : MarkedInner} (hω : ω.IsLegal) (hf : 2 ≤ ω.period)
    {s t : ℤ} (hph : ω.HasPhases s t) {F : Diagram} (hF : IsConnectedSkew F)
    {m : ℕ} (hm : 2 ≤ m) (hN : (span F : ℤ) = m * ω.period + ω.widthZ)
    (hnat : ∀ k : ℤ, 0 ≤ k → k ≤ (span F : ℤ) →
      (k % ω.period ∉ holesB ω.case s t → Xw F k = Xw ω.E (natPos ω.period m k)) ∧
      (k % ω.period ∉ holesA ω.case s t → Yw F k = Yw ω.E (natPos ω.period m k))) :
    ∃ χ : Chart, χ.ω = ω ∧ span χ.D = m ∧ χ.IsProperLegal ∧ χ.IsChartOf F ∧
      χ.D.card < F.card ∧ χ.ω.E.card < F.card := by
  have hm' : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm
  obtain ⟨A, hA, hspan, ⟨u, hu⟩, _, _, hsize, _⟩ :=
    MarkedInner.decoder hω hf hph hF hm' hN hnat
  obtain ⟨ho, hi, holt, hilt⟩ := hsize hm
  exact ⟨⟨A, ω⟩, rfl, hspan, ⟨hA, ho, hi, hω⟩, ⟨u, hu⟩, holt, hilt⟩

end SkewAreaInduction
