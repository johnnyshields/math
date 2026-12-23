/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveU
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpExportsS0
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailStationary

/-!
# The live windows of both readings carry the words of the calibrated overlap

With the calibrated overlap `U` (the first window of `H` is `U` with the row slot `x` deleted, the
last window is `U` with the column slot `y` deleted) and the calibration whole clause
`cellSchur W = cellSchur U`, every live window of the forward reading carries the words of a
translate of `U`, and every live window of the turned reading those of a translate of `rotate U`.
The first window of `rotate H` is the half-turn of the last window of `H`.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- The first window of the half-turn is the half-turn of the last window: the calibrated words of
the turned reading, with the row slot `w - y`. -/
theorem tts_turned_first_window_words {H U : Diagram} (hH : IsConnectedSkew H)
    (hU : IsConnectedSkew U) {M p w : ℕ} (hspanH : (span H : ℤ) = (M : ℤ) * p + w)
    (hUw : span U = w) {y : ℤ}
    (hlast : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H ((M : ℤ) * p + k) = Xw U k ∧ Yw H ((M : ℤ) * p + k) = Yw U k - (if k = y then 1 else 0)) :
    ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw (rotate H) k = Xw (rotate U) k - (if k = (w : ℤ) - y then 1 else 0) ∧
        Yw (rotate H) k = Yw (rotate U) k := by
  intro k hk0 hkw
  have hkH : k ≤ (span H : ℤ) := by
    have : (0 : ℤ) ≤ (M : ℤ) * p := by positivity
    omega
  have hkU : k ≤ (span U : ℤ) := by rw [hUw]; exact hkw
  have h1 := hlast ((w : ℤ) - k) (by omega) (by omega)
  have eX1 := Xw_rotate_eq hH hk0 hkH
  have eY1 := Yw_rotate_eq hH hk0 hkH
  have eX2 := Xw_rotate_eq hU hk0 hkU
  have eY2 := Yw_rotate_eq hU hk0 hkU
  have e1 : (span H : ℤ) - k = (M : ℤ) * p + ((w : ℤ) - k) := by omega
  have e2 : (span U : ℤ) - k = (w : ℤ) - k := by rw [hUw]
  refine ⟨?_, ?_⟩
  · rw [eX1, eX2, e1, e2, h1.2]
    have : ((w : ℤ) - k = y) ↔ (k = (w : ℤ) - y) := by omega
    simp only [this]
  · rw [eY1, eY2, e1, e2, h1.1]

open Classical in
/-- **Live windows of both readings.**  The calibration whole clause is an explicit hypothesis
`hWU`. -/
theorem tts_live_words_both_readings {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (hWU : cellSchur χ.ω.W = cellSchur U) {x y : ℤ}
    (hcal : OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) :
    ∀ k, 0 < k → k < span χ.D →
      (ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k = true →
        ∃ u : ℤ × ℤ, ∀ c : ℕ, c ≤ χ.ω.width →
          Xw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw (translate u U) c ∧
          Yw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw (translate u U) c) ∧
      (ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k = true →
        ∃ u : ℤ × ℤ, ∀ c : ℕ, c ≤ χ.ω.width →
          Xw (rotate H) ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw (translate u (rotate U)) c ∧
          Yw (rotate H) ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw (translate u (rotate U)) c) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc := hω.nonemptyMark.2.1
  have hw0 : 0 < χ.ω.width := by
    have h : (0 : ℤ) < (χ.ω.width : ℤ) := by
      have := hω.width_pos
      change 0 < χ.ω.widthZ
      omega
    exact_mod_cast h
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0', hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hM0 : 0 < span χ.D := by omega
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 hM0
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 hM0
  obtain ⟨S₀, hS₀, hS0img, hexp⟩ := tts_pin_exports_all_pins_S0 hχ hW hHH hI hH hEq hph hTT hNF hNH
    hSrc hj hjM hAs α hα hd₀ hd₁
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hWw : span χ.ω.W = χ.ω.width := rfl
  have hUr : IsConnectedSkew (rotate U) := isConnectedSkew_rotate hU
  have hα₁ : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile U).2 :=
    hα.trans (ordinary_no_tail_monic_of_connected_whole_eq hWc hU (hWw.trans hUw.symm) hWU)
  have hWUr : cellSchur χ.ω.W = cellSchur (rotate U) := by rw [cellSchur_rotate]; exact hWU
  have hα₂ : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate U)).2 :=
    hα.trans (ordinary_no_tail_monic_of_connected_whole_eq hWc hUr
      (hWw.trans (span_rotate.trans hUw).symm) hWUr)
  have hMp : 0 < span χ.D * χ.ω.period.toNat := Nat.mul_pos hM0 (by omega)
  have ha : 0 + (χ.ω.width + 1) ≤ N + 1 := by omega
  have hspanH : (span H : ℤ) = (span χ.D : ℤ) * χ.ω.period.toNat + χ.ω.width := by
    rw [hNH]; exact_mod_cast hN
  intro k hk hkM
  obtain ⟨hex₁, hex₂⟩ := hexp k hk hkM
  have hcalT := tts_turned_first_window_words hH hU hspanH hUw (y := y) (by
    intro k' h0 h1
    have := hcal.2 k' h0 h1
    exact this)
  have hbit : ∀ (σ : Bool),
      ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k = true ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    intro σ
    have hαt : α = ttAlpha χ.ω.W χ.ω.width := root_unique hw0 hα (ttAlpha_spec hWc hw0 rfl)
    unfold ttCornerBit
    rw [hαt]
    simp
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · exact tts_live_words_of_export (oneTailOriginalRead H hH hNH false) hH hd₀ ha hU hUw x α hα₁
      (fun k' h0 h1 => hcal.1 k' h0 h1) hWc hWw hWU S₀ hS0img (hex₁ ((hbit false).mp hb))
  · exact tts_live_words_of_export (oneTailOriginalRead H hH hNH true) (isConnectedSkew_rotate hH)
      hd₁ ha hUr (span_rotate.trans hUw) ((χ.ω.width : ℤ) - y) α hα₂ hcalT hWc hWw hWUr S₀ hS0img
      (hex₂ ((hbit true).mp hb))

end SkewRestorationBash
