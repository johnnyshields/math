/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpBalancedCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroPinWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWordsAssemble

/-!
# The interior pin words of the balanced spanning two-tail sector

At every interior pin both readings of the source carry the same bit.  At a pin that is live in
both readings the words of the mate are those of the calibrated overlap, since every such pin
calibrates the same first and last windows; at a pin that is zero in both readings they are the
words of the first window in the rows and of the last window in the columns, which are those of the
overlap with the slot pair deleted.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- **The pin words of the balanced spanning two-tail sector.** -/
theorem tts_balanced_pin_words {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true) :
    ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y := by
  intro U₀ x₀ y₀ hU₀ hU₀w hcal₀
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  obtain ⟨-, hw0, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hα : noTailTopEval χ.ω.width (X - C (ttAlpha χ.ω.W χ.ω.width)) =
      noTailPanelMonic (cellProfile χ.ω.W).2 := ttAlpha_spec hWc hw0 rfl
  have hlt₀ : ordinarySourceLiveBit (rotate χ.D) j₀ = true := (hna j₀ hj₀ hj₀M).symm.trans hlf
  -- the canonical calibration, at the live pin `j₀`
  obtain ⟨Uc, hUc, hUcw, -, x, y, hx0, hxw, hy0, hyw, hcalc, -⟩ :=
    tts_balanced_calibration hχ hW hHH hI hH hs hph hTT hNF hNH (ttAlpha χ.ω.W χ.ω.width) hα
      hj₀ hj₀M hlf hlt₀
  let a : Fin (χ.ω.width + 1) := ⟨x.toNat, by omega⟩
  let b : Fin (χ.ω.width + 1) := ⟨(χ.ω.width - y).toNat, by omega⟩
  have ha : (a.val : ℤ) = x := by simp only [a]; omega
  have hb : (χ.ω.width : ℤ) - b.val = y := by simp only [b]; omega
  have hc1 : ∀ k : ℤ, 0 ≤ k → k ≤ χ.ω.width →
      Xw H k = Xw Uc k - (if k = (a.val : ℤ) then 1 else 0) ∧ Yw H k = Yw Uc k := by
    intro k hk0 hkw; rw [ha]; exact hcalc.1 k hk0 hkw
  have hc2 : ∀ k : ℤ, 0 ≤ k → k ≤ χ.ω.width →
      Xw H ((span χ.D : ℕ) * (χ.ω.period.toNat : ℤ) + k) = Xw Uc k ∧
        Yw H ((span χ.D : ℕ) * (χ.ω.period.toNat : ℤ) + k) =
          Yw Uc k - (if k = (χ.ω.width : ℤ) - b.val then 1 else 0) := by
    intro k hk0 hkw; rw [hb]; exact hcalc.2 k hk0 hkw
  obtain ⟨hXY₀, -, -⟩ := calibration_unique hcal₀ hc1 hc2
  intro j hj hjM c hc0 hcw
  lift j to ℕ using hj.le
  lift c to ℕ using hc0
  have hj' : 0 < j := by exact_mod_cast hj
  have hjM' : j < span χ.D := by exact_mod_cast hjM
  have hcw' : c ≤ χ.ω.width := by exact_mod_cast hcw
  cases hbj : ordinarySourceLiveBit χ.D j
  · -- zero in both readings
    obtain ⟨hr, hc⟩ := tts_zero_zero_pin_words hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M
      hlf hj' hjM' hbj (c : ℤ) (by positivity) hcw
    right
    exact ⟨hr.trans (hcal₀.1 c (by positivity) hcw).1,
      hc.trans (hcal₀.2 c (by positivity) hcw).2⟩
  · -- live in both readings
    have hltj : ordinarySourceLiveBit (rotate χ.D) j = true :=
      (hna j hj' hjM').symm.trans hbj
    obtain ⟨Uj, hUj, hUjw, -, xj, yj, -, -, -, -, hcalj, hwj⟩ :=
      tts_balanced_calibration hχ hW hHH hI hH hs hph hTT hNF hNH (ttAlpha χ.ω.W χ.ω.width) hα
        hj' hjM' hbj hltj
    obtain ⟨hXYj, -, -⟩ := calibration_unique hcalj hc1 hc2
    left
    have e := hwj c hcw'
    have e₁ := hXYj (c : ℤ) (by positivity) hcw
    have e₂ := hXY₀ (c : ℤ) (by positivity) hcw
    push_cast at e
    rw [e.1, e.2, e₁.1, e₁.2, e₂.1, e₂.2]
    exact ⟨rfl, rfl⟩

end SkewRestorationBash
