/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCentralWords

/-!
# The packed several-component exit, from the private gap words

Everything in the packed exit is derived except the words of the mate in the private interval
after each high child: the common mark, the first period, the top, the heads and seams and the
central words inside children.  The private gap words are the single remaining input
(`rs:packed-intervals`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

theorem multiple_packed_exit_of_gaps {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hk : hasInteriorTopology χ.D .multipleNoncell)
    (hpk : MultiplePacked χ.D) (hnl : ¬ LineInner χ.ω) (hwpos : 0 < χ.ω.width)
    (hgap : ∀ ω : MarkedInner, (ω = χ.ω ∨ ω = χ.ω.rotate) →
      (∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y) →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D →
      (∃ Y ∈ edgeComponents (interior H), χ.ω.period.toNat ≤ span Y ∧ ∃ a t' : ℕ,
        (minContent Y - minContent H).toNat = a * χ.ω.period.toNat ∧
        span Y = t' * χ.ω.period.toNat + χ.ω.width ∧ j = a + t') →
      ∀ r : ℤ, ω.widthZ < r → r < ω.period →
        Xw H ((j : ℤ) * ω.period + r) = Xw ω.E r ∧ Yw H ((j : ℤ) * ω.period + r) = Yw ω.E r) :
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
    exact packed_central_words (χ := χ) hω0 hq0 hD hD2 hH hwhole hspan hpacked hLN hper hwid hph hch
      hY0 hh0 (hgap ω hωm hch)
  exact packed_exit_of_frame_at hJ hχ hH hs hn hpk hfr

end SkewRestorationBash
