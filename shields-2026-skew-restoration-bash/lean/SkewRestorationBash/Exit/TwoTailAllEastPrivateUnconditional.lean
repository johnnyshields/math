/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastChart
import SkewRestorationBash.Exit.TwoTailPinBandsOfWords
import SkewRestorationBash.Exit.TwoTailSpSpanningPrivate

/-!
# The all-east two-tail chart with a spanning zero board, with no private-stationarity premise

The calibrated overlap of `tts_allEast_calibration` carries the zero pin words at every interior
pin, so both readings of the mate have the bands of the zero candidate board of the overlap.  The
private stationarity is then `tts_spanning_private_of_bands` with no pole term.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The calibrated overlap of the all-east mate, with the zero pin words.**  Every interior pin
of the mate carries the words of the overlap with the slot pair deleted. -/
theorem tts_allEast_calibration_zero {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hz1 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) :
    ∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = χ.ω.width ∧
      0 < x ∧ x ≤ χ.ω.width ∧ 0 ≤ y ∧ y < χ.ω.width ∧
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y ∧
      ∀ j : ℕ, 0 < j → j < span χ.D → ∀ c : ℕ, c ≤ χ.ω.width →
        Xw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
            Xw U (c : ℤ) - (if (c : ℤ) = x then 1 else 0) ∧
          Yw H ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
            Yw U (c : ℤ) - (if (c : ℤ) = y then 1 else 0) := by
  classical
  obtain ⟨SX, SY, V, sx, tx, hV, hVs, hsx0, hsxw, htx0, htxw, hsxn, htxn, hVw, hH1, hH2, hH3⟩ :=
    tts_allEast_word_package hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1
  have hcalV : OrdinaryCapCalibratedWords H V (span χ.D) χ.ω.period.toNat χ.ω.width
      (sx : ℤ) (tx : ℤ) := by
    constructor
    · intro k hk0 hkw
      lift k to ℕ using hk0
      have hk : k ≤ χ.ω.width := by exact_mod_cast hkw
      obtain ⟨a1, a2⟩ := hH1 k hk
      obtain ⟨b1, b2⟩ := hVw k hk
      rw [a1, b1, a2, b2]
      refine ⟨?_, rfl⟩
      have := ite_or_sub_single ((k : ℤ) ∈ SX) k sx (fun h => by subst h; exact hsxn)
      simp only [Nat.cast_inj]
      exact this.symm
    · intro k hk0 hkw
      lift k to ℕ using hk0
      have hk : k ≤ χ.ω.width := by exact_mod_cast hkw
      obtain ⟨a1, a2⟩ := hH2 k hk
      obtain ⟨b1, b2⟩ := hVw k hk
      have e : ((span χ.D : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) + (k : ℤ) =
          ((span χ.D * χ.ω.period.toNat + k : ℕ) : ℤ) := by push_cast; ring
      rw [e, a1, a2, b1, b2]
      refine ⟨rfl, ?_⟩
      have := ite_or_sub_single ((k : ℤ) ∈ SY) k tx (fun h => by subst h; exact htxn)
      simp only [Nat.cast_inj]
      exact this.symm
  refine ⟨V, (sx : ℤ), (tx : ℤ), hV, hVs, by exact_mod_cast hsx0, by exact_mod_cast hsxw.le,
    by positivity, by exact_mod_cast htxw, hcalV, ?_⟩
  intro j hj hjM c hc
  obtain ⟨a1, a2⟩ := hH3 j hj hjM c hc
  obtain ⟨b1, b2⟩ := hVw c hc
  rw [a1, a2, b1, b2]
  refine ⟨?_, ?_⟩
  · have := ite_or_sub_single ((c : ℤ) ∈ SX) c sx (fun h => by subst h; exact hsxn)
    simp only [Nat.cast_inj]
    exact this.symm
  · have := ite_or_sub_single ((c : ℤ) ∈ SY) c tx (fun h => by subst h; exact htxn)
    simp only [Nat.cast_inj]
    exact this.symm

/-- **Private stationarity of the all-east mate with a spanning zero board.**  At every interior pin
both readings of the mate carry the zero candidate board of the calibrated overlap, so the bands
have no pole term and the exclusion at the active span is the cap log-gradient exclusion. -/
theorem tts_allEast_private_unconditional {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hz1 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) :
    OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width := by
  obtain ⟨U, x, y, hU, hUw, hx0, hxw, hy0, hyw, hcal, hzero⟩ :=
    tts_allEast_calibration_zero hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1
  have hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j := fun j hj hjM => by
    rw [hz0 j hj hjM, hz1 j hj hjM]
  obtain ⟨a, t', V, Z, Vo, Zo, hgF, hgR, ha, ht', hxU, hyU, hV, hZr, hZc, hVo, hZo, hVt, hZt, hVt',
      hZt', hbands⟩ :=
    tts_pin_bands_of_words hχ hW hI hH hs hNF hNH hna hU hUw hx0 hxw hy0 hyw hcal
      (fun j hj hjM c hc => ⟨fun h => absurd (hz0 j hj hjM) (by simp [h]),
        fun _ => hzero j hj hjM c hc⟩)
  refine tts_spanning_private_of_bands hχ hW hHH hI hH hs hph hNF hNH V Z Vo Zo hgF hgR hU hUw
    hcal ha ht' hxU hyU hV hZr hZc hVo hZo hZt 0 (fun _ => 0) ?_
  intro k hk hkM
  obtain ⟨b1, b2⟩ := (hbands k hk hkM).2 (hz0 k hk hkM)
  simp only [smul_zero, sub_zero]
  exact ⟨b1, b2⟩

/-- **The chart of the all-east mate with a spanning zero board.** -/
theorem tts_allEast_chart_unconditional {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hz1 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) :=
  tts_allEast_chart_of_private hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1
    (tts_allEast_private_unconditional hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1)

end SkewRestorationBash
