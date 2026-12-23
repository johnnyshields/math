/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleSplit
import SkewRestorationBash.CentralBandChart
import SkewRestorationBash.Exit.CellsExit

/-!
# The several-component exit from the four word families of the carried mark

The strict decoder (`rs:word-test`, `a22packed:decoder`) turns the complete closed words of the
unchanged mate into the actual chart once its words agree with the carried mark at every period:
the central words, the head words off the holes, the seam words and the true terminal window.  The
decoder does not read the interior topology.  So the several-component exit is exactly the
construction of a legal carried mark of the source's period and width, with its phases, and of
these four families for the specified mate.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- A legal mark of the source's period and width whose four word families hold for `H` over the
chart's outer span. -/
def MultipleBandWordsAt (H : Diagram) (χ : Chart) : Prop :=
  ∃ ω : MarkedInner, ω.IsLegal ∧ ω.period = χ.ω.period ∧ ω.width = χ.ω.width ∧
    ∃ s t : ℤ, ω.HasPhases s t ∧ CellsCentralWords H χ ω ∧ CellsHeadWords H χ ω s t ∧
      CellsSeamWords H χ ω s t ∧ CellsTerminalWords H χ ω s t

/-- The chart of the specified mate from the four word families of a carried mark. -/
theorem multiple_exit_of_band_words {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n + 1) (hW : MultipleBandWordsAt H χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨ω, hωl, hper, hwid, s, t, hph, hcen, hheads, hseams, hterm⟩ := hW
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hF : IsConnectedSkew F := isConnectedSkew_of_isSourceMinimal hχ
  have hq0 : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).period_toNat] at hnat
    exact hnat
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq0
  have hspanF : (span F : ℤ) = span χ.D * χ.ω.period + χ.ω.widthZ := by
    rw [ht0, span_translate]
    exact MarkedInner.span_compose_Z hω0 hD
  have hspanH : span F = span H := span_eq_of_cellSchur_eq hF hH hs
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ)
    rw [hwid]
  have hN : (span H : ℤ) = span χ.D * ω.period + ω.widthZ := by
    rw [hper, hwZ, ← hspanH]; exact hspanF
  obtain ⟨ψ, -, -, hproper', hchart, -⟩ :=
    prescribed_fiber_of_original_band_words hJ hχ hs hn hH hωl hq' hph
      (m := span χ.D) (two_le_span_of_two_le_card hD hD2) hN hcen hheads hseams hterm
  exact ⟨ψ, hproper', hchart⟩

/-- The several-component exit from the four word families, for every source-interior with
several components. -/
theorem topologyChartExitAt_multipleNoncell_of_band_words {n : ℕ} (hJ : JointPackage n)
    (hW : ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → F.card = n + 1 →
      hasInteriorTopology χ.D .multipleNoncell → MultipleBandWordsAt H χ) :
    TopologyChartExitAt (n + 1) .multipleNoncell := by
  intro F H χ hχ hH hs hn hk
  exact multiple_exit_of_band_words hJ hχ hH hs hn (hW F H χ hχ hH hs hn hk)

end SkewRestorationBash
