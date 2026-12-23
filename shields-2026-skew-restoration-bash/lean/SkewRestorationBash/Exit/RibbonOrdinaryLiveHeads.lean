/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryOneTailBalancedCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpBalancedBands
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWordsAssemble

/-!
# All live heads of a direction share one shape

At every pin that is live in both readings, the words of the mate over the first `w + 1` positions
are those of a connected overlap `U` of span `w`.  Any two such pins calibrate the same first and
last windows, so their overlaps have the same words: the live heads of one direction are one shape
across all windows.  The statement is given for one tail and for two tails with a spanning zero
board; for a chart with a north step and no asymmetric pair it returns the cap flags of the mate.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

/-- **Two calibrations of the same mate have the same words.**  The first and last windows of the
mate determine the words of every overlap that calibrates them. -/
theorem calibrated_words_unique {H U U' : Diagram} {M p w : ℕ} {x y x' y' : ℤ}
    (h : OrdinaryCapCalibratedWords H U M p w x y)
    (h' : OrdinaryCapCalibratedWords H U' M p w x' y') (hx' : 0 < x') (hx'w : x' ≤ w)
    (hy' : 0 ≤ y') (hy'w : y' < w) :
    ∀ k : ℤ, 0 ≤ k → k ≤ w → Xw U k = Xw U' k ∧ Yw U k = Yw U' k := by
  let a : Fin (w + 1) := ⟨x'.toNat, by omega⟩
  let b : Fin (w + 1) := ⟨(w - y').toNat, by omega⟩
  have ha : (a.val : ℤ) = x' := by simp only [a]; omega
  have hb : (w : ℤ) - b.val = y' := by simp only [b]; omega
  have hc1 : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H k = Xw U' k - (if k = (a.val : ℤ) then 1 else 0) ∧ Yw H k = Yw U' k := by
    intro k hk0 hkw; rw [ha]; exact h'.1 k hk0 hkw
  have hc2 : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H ((M : ℤ) * p + k) = Xw U' k ∧
        Yw H ((M : ℤ) * p + k) = Yw U' k - (if k = (w : ℤ) - b.val then 1 else 0) := by
    intro k hk0 hkw; rw [hb]; exact h'.2 k hk0 hkw
  exact (calibration_unique h hc1 hc2).1

/-- **All live heads share one shape, one tail.**  At two pins that are live in both readings the
words of the mate over the first `w + 1` positions coincide. -/
theorem live_heads_share_shape {H : Diagram} {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j j' : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hj' : 0 < j') (hjM' : j' < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = true) (hlf' : ordinarySourceLiveBit χ.D j' = true) :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw H ((j' * χ.ω.period.toNat + k : ℕ) : ℤ) ∧
        Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw H ((j' * χ.ω.period.toNat + k : ℕ) : ℤ) := by
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  obtain ⟨-, hw0, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hα : noTailTopEval χ.ω.width (X - C (ttAlpha χ.ω.W χ.ω.width)) =
      noTailPanelMonic (cellProfile χ.ω.W).2 := ttAlpha_spec hWc hw0 rfl
  obtain ⟨U, hU, hUw, -, x, y, hx0, hxw, hy0, hyw, hcal, hwj⟩ :=
    balanced_calibration_pin hχ hW hHH hI hH hs hph hshort hNF hNH (ttAlpha χ.ω.W χ.ω.width) hα
      hj hjM hlf ((hna j hj hjM).symm.trans hlf)
  obtain ⟨U', hU', hUw', -, x', y', hx0', hxw', hy0', hyw', hcal', hwj'⟩ :=
    balanced_calibration_pin hχ hW hHH hI hH hs hph hshort hNF hNH (ttAlpha χ.ω.W χ.ω.width) hα
      hj' hjM' hlf' ((hna j' hj' hjM').symm.trans hlf')
  intro k hk
  have hkw : (k : ℤ) ≤ χ.ω.width := by exact_mod_cast hk
  have e := calibrated_words_unique hcal hcal' hx0' hxw' hy0' hyw' (k : ℤ) (by positivity) hkw
  rw [(hwj k hk).1, (hwj k hk).2, (hwj' k hk).1, (hwj' k hk).2, e.1, e.2]
  exact ⟨rfl, rfl⟩

/-- **All live heads share one shape, two tails with a spanning zero board.** -/
theorem tts_live_heads_share_shape {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j j' : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hj' : 0 < j') (hjM' : j' < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = true) (hlf' : ordinarySourceLiveBit χ.D j' = true) :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw H ((j' * χ.ω.period.toNat + k : ℕ) : ℤ) ∧
        Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw H ((j' * χ.ω.period.toNat + k : ℕ) : ℤ) := by
  obtain ⟨U, x, y, hU, hUw, hx0, hxw, hy0, hyw, hcal, hbit⟩ :=
    tts_balanced_pin_words_bit hχ hW hHH hI hH hs hph hTT hNF hNH hna hj hjM hlf
  intro k hk
  rw [((hbit j hj hjM k hk).1 hlf).1, ((hbit j hj hjM k hk).1 hlf).2,
    ((hbit j' hj' hjM' k hk).1 hlf').1, ((hbit j' hj' hjM' k hk).1 hlf').2]
  exact ⟨rfl, rfl⟩

/-- **A chart with a live site and no asymmetric pair returns the cap flags of the mate, one tail.**
Every reflected pair has equal bits, and some pair is live, hence live in both readings: the pin
is a both-live pin and `mate_both_live_flags` gives, in both readings, the proper columns and all
but one of the full rows of the true cap, the connected shapes `U₀`, `U₁` of span `w`, and their
whole `s_W`. -/
theorem live_cap_of_chart_balanced {H : Diagram} {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    (hlive : ∃ j, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D j = true)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ∃ (m₀ m₁ : ℕ) (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1)),
      m₁ = m₀ ∧
      (((OneTailActualCap.ofCut H χ.ω.width hd₀).cols.map Fin.valEmbedding = colSet U₀ ∧
        ∃ s ∈ insert χ.ω.width (rowSet U₀),
          s ∉ (OneTailActualCap.ofCut H χ.ω.width hd₀).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut H χ.ω.width hd₀).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet U₀)).erase s) ∧
      ((OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols.map Fin.valEmbedding = colSet U₁ ∧
        ∃ s ∈ insert χ.ω.width (rowSet U₁),
          s ∉ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet U₁)).erase s)) ∧
      ∃ (hU₀ : U₀.Connected) (hU₁ : U₁.Connected),
        IsConnectedSkew (betaRealize U₀ hU₀) ∧ IsConnectedSkew (betaRealize U₁ hU₁) ∧
        span (betaRealize U₀ hU₀) = χ.ω.width ∧ span (betaRealize U₁ hU₁) = χ.ω.width ∧
        cellSchur (betaRealize U₀ hU₀) = cellSchur χ.ω.W ∧
        cellSchur (betaRealize U₁ hU₁) = cellSchur χ.ω.W := by
  obtain ⟨j, hj, hjM, hlf⟩ := hlive
  obtain ⟨m₀, m₁, U₀, U₁, hm, hcaps, ⟨hU₀, hU₁, c₀, c₁, sp₀, sp₁, sc₀, sc₁, -, -⟩, -⟩ :=
    mate_both_live_flags hχ hW hHH hI hH hs hph hshort hNF hNH α hα hj hjM hlf
      ((hna j hj hjM).symm.trans hlf) hd₀ hd₁
  exact ⟨m₀, m₁, U₀, U₁, hm, hcaps, hU₀, hU₁, c₀, c₁, sp₀, sp₁, sc₀, sc₁⟩

/-- **The hypothesis `s < w` from the tails.**  With a lower tail and no upper tail the phases are
`(s, 0)` with `s < w`: the lower tail is the statement `s < widthZ`, and the absence of an upper
tail is `t = 0`.  The statement of `lem:ordinary-live-cap` carries no phase hypothesis; its two
one-tail hypotheses are exactly these. -/
theorem phases_of_one_lower_tail {χ : Chart} {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hl : χ.ω.HasLowerTail) (hu : ¬ χ.ω.HasUpperTail) :
    χ.ω.IsPhases s 0 ∧ s < χ.ω.widthZ := by
  have hs : s < χ.ω.widthZ := (MarkedInner.hasLowerTail_iff hph).mp hl
  have ht : ¬ 0 < t := fun h => hu ((MarkedInner.hasUpperTail_iff hph).mpr h)
  have ht0 : t = 0 := le_antisymm (not_lt.mp ht) hph.2.2.1
  subst ht0
  exact ⟨hph, hs⟩

end SkewRestorationBash
