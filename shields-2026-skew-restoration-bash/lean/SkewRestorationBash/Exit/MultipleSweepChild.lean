/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleSweep

/-!
# The packed exit as a sweep: the step only where a child ends

`multiple_packed_exit_of_sweep` asks its step at every gap `j`.  The gap words of
`gap_words_of_positions` are only needed where a high child ends (`GapWordsAt` is conditional on
it), and the position sets at `j` are needed for the words at `j` alone.  This version gives the
step the child-end premise, so a producer of position sets may use it: it is where the numerator
window of the ending child supplies the sets (`gapPositions_of_numerator`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

/-- A high child of the interior of `H` ends at the grid `j`. -/
def ChildEnds (χ : Chart) (H : Diagram) (j : ℕ) : Prop :=
  ∃ Y ∈ edgeComponents (interior H), χ.ω.period.toNat ≤ span Y ∧ ∃ a t' : ℕ,
      (minContent Y - minContent H).toNat = a * χ.ω.period.toNat ∧
      span Y = t' * χ.ω.period.toNat + χ.ω.width ∧ j = a + t'

/-- **The packed exit as a sweep, with the step asked only at a gap where a child ends.**  The
step supplies the position sets at grid `j` from the gap words before `j`, and only when a high
child ends there (`ChildEnds`); no position sets are asked at a gap with no child ending. -/
theorem multiple_packed_exit_of_sweep_child {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hk : hasInteriorTopology χ.D .multipleNoncell)
    (hpk : MultiplePacked χ.D) (hnl : ¬ LineInner χ.ω) (hwpos : 0 < χ.ω.width)
    (hstep : ∀ ω : MarkedInner, (ω = χ.ω ∨ ω = χ.ω.rotate) → ∀ j : ℕ, 1 ≤ j → j + 1 < span χ.D →
      ChildEnds χ H j → (∀ j' : ℕ, 1 ≤ j' → j' < j → GapWordsAt χ ω H j') →
        GapPositions ω χ.D H j) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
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
  have hpz := Int.toNat_of_nonneg hω0.period_pos.le
  have hspanF : (span F : ℤ) = span χ.D * χ.ω.period + χ.ω.widthZ := by
    rw [ht0, span_translate]
    exact MarkedInner.span_compose_Z hω0 hD
  have hspanH : span F = span H := span_eq_of_cellSchur_eq hFc hH hs
  have hspan : span H = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have : (span H : ℤ) = ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by
      push_cast
      rw [← hspanH, hspanF, hpz]
      rfl
    exact_mod_cast this
  have hpacked : span χ.D = (edgeComponents (interior χ.D)).card + 1 +
      ∑ C ∈ edgeComponents (interior χ.D), span C := hpk
  obtain ⟨-, Z0, hZ0, hZ0c⟩ := hk
  have hZ02 : 2 ≤ span Z0 :=
    two_le_span_of_two_le_card (isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hZ0)
      hZ0c
  obtain ⟨Y0, hY0, hh0, hsch0⟩ := exists_high_child hω0 hD hD2 hH hwhole hZ0
  have hfr : PackedFrameAt H χ := by
    refine packedFrame_of_central hJ hχ hn hH hs hnl hwpos hZ0 hZ02 ?_
    intro ω s t hLN hper hwid hωm hph hch
    refine packed_central_words (χ := χ) hω0 hq0 hD hD2 hH hwhole hspan hpacked hLN hper hwid hph
      hch hY0 hh0 ?_
    have key : ∀ j : ℕ, 1 ≤ j → j < span χ.D → GapWordsAt χ ω H j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj1 hjM hgp r hr0 hr1
        exact gap_words_of_positions hω0 hq0 hD hD2 hH hwhole hspan hpacked hLN hper hwid hph hch
          hY0 hh0 hωm j hj1 hjM hgp
          (fun hlt => hstep ω hωm j hj1 hlt hgp (fun j' hj1' hj'j => ih j' hj'j hj1' (by omega)))
          r hr0 hr1
    intro j hj1 hjM hgp r hr0 hr1
    exact key j hj1 hjM hgp r hr0 hr1
  exact packed_exit_of_frame_at hJ hχ hH hs hn hpk hfr

end SkewRestorationBash
