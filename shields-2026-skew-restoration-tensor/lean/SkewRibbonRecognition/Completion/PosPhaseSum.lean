-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosPhaseSum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosPhaseSum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosPhaseSum.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosReader

/-!
# The phases of a self-reflecting positive finer satisfy `s + t = v`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": from the half-turn symmetry of `E`, the closed words satisfy
`Y_E(y) = X_E(N - y)`, so the upper-window identity `a(r) - a(v) = [s < v] + [0 < t]` becomes
`2 (X_E(v) - Y_E(v)) = [s < v] + [0 < t]`; hence `s = v, t = 0`, or `s < v`, `t > 0`, and then the
slot `X_E(v - t) = 0`, `X_E(r + v - t) = 1` is the slot `s`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Sum

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

theorem pos_s_add_t {u : ℤ × ℤ} (ht : μ.E = translate u (rotate μ.E)) : s + t = μ.width := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, hY1, hX2, hY2⟩ := ordinary_slots hl hc hph hW
  have hend := ordinary_end_steps hl hc hph hW
  have hY : ∀ y : ℤ, 0 ≤ y → y < μ.period + μ.width → (Yw μ.E y = 1 ↔ Xw μ.E (μ.period + μ.width - y) = 1) := by
    intro y h0 h1
    have := mem_betaY_iff_span_sub hE ht y
    rw [mem_betaY_iff_Yw hE, hsp, mem_betaX_iff_Xw hE, hsp] at this
    constructor
    · intro h; exact (this.1 ⟨h0, by omega, h⟩).2.2
    · intro h; exact (this.2 ⟨by omega, by omega, h⟩).2.2
  have hbitX := fun k (h0 : 0 ≤ k) (h1 : k ≤ μ.period + μ.width) =>
    Xw_bit hE h0 (by rw [hsp]; omega : k ≤ (span μ.E : ℤ))
  have hbitY := fun k (h0 : 0 ≤ k) (h1 : k ≤ μ.period + μ.width) =>
    Yw_bit hE h0 (by rw [hsp]; omega : k ≤ (span μ.E : ℤ))
  have hYX : ∀ y : ℤ, 0 ≤ y → y < μ.period + μ.width →
      Yw μ.E y = Xw μ.E (μ.period + μ.width - y) := by
    intro y h0 h1
    have := hY y h0 h1
    rcases hbitY y h0 h1.le with a | a <;> rcases hbitX (μ.period + μ.width - y) (by omega)
      (by omega) with b | b <;> omega
  have hXY : ∀ k : ℤ, 1 ≤ k → k ≤ μ.period + μ.width →
      Xw μ.E k = Yw μ.E (μ.period + μ.width - k) := by
    intro k h0 h1
    have := hYX (μ.period + μ.width - k) (by omega) (by omega)
    rw [show μ.period + μ.width - (μ.period + μ.width - k) = k by ring] at this
    exact this.symm
  have e1 : Yw μ.E μ.period = Xw μ.E μ.width := by
    rw [hYX _ (by omega) (by omega)]; congr 1; ring
  have e2 : Xw μ.E μ.period = Yw μ.E μ.width := by
    rw [hXY _ (by omega) (by omega)]; congr 1; ring
  rw [e1, e2] at hend
  have hbv := hbitX μ.width (by omega) (by omega)
  have hbw := hbitY μ.width (by omega) (by omega)
  by_cases hsv' : s < μ.width
  · -- `s < v` forces `t > 0`
    have h1 : (if s < μ.width then (1 : ℤ) else 0) = 1 := if_pos hsv'
    have htpos : 0 < t := by
      by_contra hn
      have : (if 0 < t then (1 : ℤ) else 0) = 0 := if_neg hn
      rcases hbv with a | a <;> rcases hbw with b | b <;> omega
    have h2 : (if 0 < t then (1 : ℤ) else 0) = 1 := if_pos htpos
    have hx0 : Xw μ.E (μ.width - t) = 0 := by
      rw [hXY _ (by omega) (by omega),
        show μ.period + μ.width - (μ.width - t) = μ.period + t by ring, hY2]
    have hx1 : Xw μ.E (μ.period + (μ.width - t)) = 1 := by
      rw [hXY _ (by omega) (by omega),
        show μ.period + μ.width - (μ.period + (μ.width - t)) = t by ring, hY1]
    by_contra hne
    have := (ordinary_period hl hc hph hW (x := μ.width - t) (by omega) (by omega)).1
      (by omega)
    rw [hx0, hx1] at this
    exact absurd this (by decide)
  · have hsv2 : s = μ.width := by omega
    have h1 : (if s < μ.width then (1 : ℤ) else 0) = 0 := if_neg hsv'
    have : t = 0 := by
      by_contra hn
      have h2 : (if 0 < t then (1 : ℤ) else 0) = 1 := if_pos (by omega)
      rcases hbv with a | a <;> rcases hbw with b | b <;> omega
    omega

end Sum

end SkewRibbonRecognition
