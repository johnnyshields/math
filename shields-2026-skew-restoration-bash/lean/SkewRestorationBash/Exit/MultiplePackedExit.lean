/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePackedWords

/-!
# The packed several-component exit from the common frame

`a22frame:common-windows` supplies one mark `ω†` with the true first and last windows of the mate
native and every high component a chart through it.  With the central words and the terminal
window, the four word families follow, and the strict decoder gives the chart (`a22packed:decoder`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

/-- The common frame of the packed exit: a legal mark of the source's period and width, native true
end windows for the mate, every high component a chart through the mark, and the central and
terminal words. -/
def PackedFrameAt (H : Diagram) (χ : Chart) : Prop :=
  ∃ (ω : MarkedInner) (s t : ℤ), ω.IsLegalNonempty ∧ ω.period = χ.ω.period ∧
    ω.width = χ.ω.width ∧ ω.IsPhases s t ∧
    (∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y) ∧
    CellsHeadWordsAt H ω s t 0 ∧
    ((0 ∉ holesB ω.case s t → Xw H ((span χ.D : ℤ) * ω.period) = Xw ω.E ω.period) ∧
      (0 ∉ holesA ω.case s t → Yw H ((span χ.D : ℤ) * ω.period) = Yw ω.E ω.period)) ∧
    CellsCentralWords H χ ω ∧ CellsTerminalWords H χ ω s t

/-- The chart of the mate from the common frame, for one packed setting. -/
theorem packed_exit_of_frame_at {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n + 1) (hpk : MultiplePacked χ.D) (hfr : PackedFrameAt H χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨ω, s, t, hLN, hper, hwid, hph, hch, hfirst, hlast, hcen, hterm⟩ := hfr
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hFc : IsConnectedSkew F := isConnectedSkew_of_isSourceMinimal hχ
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hq0 : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).period_toNat] at hnat
    exact hnat
  have hspanF : (span F : ℤ) = span χ.D * χ.ω.period + χ.ω.widthZ := by
    rw [ht0, span_translate]
    exact MarkedInner.span_compose_Z hω0 hD
  have hspanH : span F = span H := span_eq_of_cellSchur_eq hFc hH hs
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω0.period_pos.le
  have hspan : span H = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have : (span H : ℤ) = ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by
      push_cast
      rw [← hspanH, hspanF, hpZ]
      rfl
    exact_mod_cast this
  have hpacked : span χ.D = (edgeComponents (interior χ.D)).card + 1 +
      ∑ C ∈ edgeComponents (interior χ.D), span C := hpk
  obtain ⟨hheads, hseams⟩ := packed_head_seam_words (χ := χ) hω0 hq0 hD hD2 hH hwhole hspan
    hpacked hLN hper hwid hph hch hfirst hlast
  refine multiple_exit_of_band_words hJ hχ hH hs hn ⟨ω, hLN.1, hper, hwid, s, t, ?_, hcen,
    hheads, hseams, hterm⟩
  exact Or.inr ⟨hLN.2, hph⟩

/-- The packed several-component exit from its common frame. -/
theorem multipleExit_packed_of_frame {n : ℕ} (hJ : JointPackage n)
    (hF : ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → F.card = n + 1 →
      hasInteriorTopology χ.D .multipleNoncell → MultiplePacked χ.D → PackedFrameAt H χ) :
    MultipleExitOn (n + 1) MultiplePacked := by
  intro F H χ hχ _ hH hs hn hk hpk
  exact packed_exit_of_frame_at hJ hχ hH hs hn hpk (hF F H χ hχ hH hs hn hk hpk)

end SkewRestorationBash
