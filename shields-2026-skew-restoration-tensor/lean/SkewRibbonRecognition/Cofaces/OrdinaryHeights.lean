-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryHeights.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdinaryPoint
import SkewRibbonRecognition.Cofaces.OrdinaryBlocks

/-!
# Heights of the ordinary finer in the mark band

Formalizes the height relation used in `shields-2026-skew-ribbon-recognition.tex`,
`ph:ordinary-zero` ("every one-row, one-column deletion is weakly feasible"): the diagonal
heights of an ordinary finer `J` satisfy
`h_J(k) = h_J(r + k) - 1 + [s ≤ k] + [t ≤ k]` for `0 ≤ k < v`,
so `h_J(k) ≥ 2` once `k` is at or above both phases.

* `ordinary_word_step`: `Y_J - X_J` at `r + x` is its value at `x`, less one at each phase.
* `ordinary_hwd_shift`: the telescoped relation between the heights at `k` and `r + k`.
* `ordinary_hwd_ge_two`: `2 ≤ h_J(k)` for `max s t ≤ k < v`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)
include hl hc hph hW

/-- The step of the word `Y_J - X_J` from `x` to `r + x` in the mark band `0 ≤ x < v`: it drops by
one at `x = s` and by one at `x = t`. -/
theorem ordinary_word_step {x : ℤ} (h0 : 0 ≤ x) (h1 : x < μ.width) :
    Yw μ.E (μ.period + x) - Xw μ.E (μ.period + x) =
      (Yw μ.E x - Xw μ.E x) - (if x = s then 1 else 0) - (if x = t then 1 else 0) := by
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, hY1, hX2, hY2⟩ := ordinary_slots hl hc hph hW
  obtain ⟨eXr, eYr, -, -⟩ := ordinary_ends hl hc hph hW
  rcases h0.eq_or_lt with rfl | hx
  · rw [add_zero, Xw_zero, Yw_zero, eXr]
    rw [ite_eq_right (by omega)]
    by_cases ht : t = 0
    · subst ht; rw [ite_eq_left rfl]; rw [add_zero] at hY2; omega
    · rw [ite_eq_right (Ne.symm ht)]; have := eYr (by omega); omega
  · obtain ⟨hp1, hp2⟩ := ordinary_period hl hc hph hW (x := x) (by omega) (by omega)
    by_cases hxs : x = s
    · subst hxs
      rw [ite_eq_left rfl]
      by_cases hxt : x = t
      · subst hxt; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right hxt]; have := hp2 hxt; omega
    · rw [ite_eq_right hxs]
      by_cases hxt : x = t
      · subst hxt; rw [ite_eq_left rfl]; have := hp1 hxs; omega
      · rw [ite_eq_right hxt]; have := hp1 hxs; have := hp2 hxt; omega

/-- **The heights at `k` and `r + k`** differ by the phases passed:
`h_J(r + k) = h_J(k) + h_J(r - 1) - [s ≤ k] - [t ≤ k]` for `-1 ≤ k < v`. -/
theorem ordinary_hwd_shift {k : ℤ} (h0 : -1 ≤ k) (h1 : k < μ.width) :
    hwd μ.E (μ.period + k) = hwd μ.E k + hwd μ.E (μ.period - 1) -
      (if s ≤ k then 1 else 0) - (if t ≤ k then 1 else 0) := by
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  induction k, h0 using Int.leInduction with
  | base =>
    rw [hwd_neg_one, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [show μ.period + -1 = μ.period - 1 by ring]; ring
  | succ k hk ih =>
    have ih := ih (by omega)
    have ws := ordinary_word_step hl hc hph hW (x := k + 1) (by omega) (by omega)
    rw [← add_assoc] at ws
    rw [← add_assoc, hwd_succ _ (by omega), ih, ws]
    have e2 : hwd μ.E (k + 1) = hwd μ.E k + (Yw μ.E (k + 1) - Xw μ.E (k + 1)) := by
      rcases (show k = -1 ∨ 0 ≤ k by omega) with rfl | hk0
      · simp [hwd, Yw_zero, Xw_zero]
      · exact hwd_succ _ hk0
    rw [e2]
    have a1 : (if s ≤ k + 1 then (1 : ℤ) else 0) = (if s ≤ k then 1 else 0) +
        (if k + 1 = s then 1 else 0) := by
      by_cases h : s ≤ k
      · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
      · by_cases h' : k + 1 = s
        · rw [ite_eq_right h, ite_eq_left (by omega), ite_eq_left h']; rfl
        · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right h']; rfl
    have a2 : (if t ≤ k + 1 then (1 : ℤ) else 0) = (if t ≤ k then 1 else 0) +
        (if k + 1 = t then 1 else 0) := by
      by_cases h : t ≤ k
      · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
      · by_cases h' : k + 1 = t
        · rw [ite_eq_right h, ite_eq_left (by omega), ite_eq_left h']; rfl
        · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right h']; rfl
    rw [a1, a2]; ring

/-- **`h_J(k) ≥ 2` at or above both phases**, for `k < v`. -/
theorem ordinary_hwd_ge_two {k : ℤ} (hs : s ≤ k) (ht : t ≤ k) (h1 : k < μ.width) :
    2 ≤ hwd μ.E k := by
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hr, hsp⟩ := period_span hl
  have hE := hl.1.1
  have hsh := ordinary_hwd_shift hl hc hph hW (k := k) (by omega) h1
  obtain ⟨-, hr1, -⟩ := mixed_heights hl
  have hpos := hwd_pos hE (k := μ.period + k) (by omega) (by omega)
  rw [ite_eq_left hs, ite_eq_left ht, hr1] at hsh
  omega

end SkewRibbonRecognition.Comparison
