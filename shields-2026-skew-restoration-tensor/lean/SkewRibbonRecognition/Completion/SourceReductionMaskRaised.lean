-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskRaised.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskRaised.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskRaised.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightPot

/-!
# The weight of a raised entry

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "A restored entry has available cost `M + p - p'`; its pivot weight does not exceed that
cost."  With the doubled potentials of `pot` and `Q = M r + v - w`, `0 ≤ w ≤ v < r`, the entry
`h_{Q + x - y}` of the raised matrix `K_Q` has pivot weight at most `max (0, 2 M + pot x - pot y)`
(`raised_entry_zdeg`).  The maximum is needed: the available cost `2 M + pot x - pot y` itself is
negative for some pairs whose entry `h_{Q + x - y}` is a nonzero letter of weight zero, so the entry
weight does **not** stay below the cost there (`raised_cost_neg_example`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing

theorem raised_entry_zdeg {r v w : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) (hw0 : 0 ≤ w)
    (hwv : w ≤ v) (M : ℕ) (x y : ℤ) :
    ZDeg (pivW r v) (max 0 (2 * (M : ℤ) + pot r v x - pot r v y))
      (hh (r * M + v - w + x - y)) := by
  by_cases hneg : r * (M : ℤ) + v - w + x - y < 0
  · rw [hh_of_neg hneg]; exact ZDeg.zero _
  by_cases hz : r * (M : ℤ) + v - w + x - y = 0
  · rw [hz, hh_zero]
    refine ZDeg.mono (le_max_left _ _) (ZDeg.of_wdeg (k := 0) ?_)
    rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1
  obtain ⟨n, hn⟩ : ∃ n : ℕ+, (n : ℤ) = r * M + v - w + x - y :=
    ⟨⟨(r * M + v - w + x - y).toNat, by omega⟩, by simp; omega⟩
  rw [← hn, hh_pnat]
  intro d hd
  classical
  have hd' : d = Finsupp.single n 1 := by
    have : d ∈ (MvPolynomial.monomial (Finsupp.single n 1) (1 : ℚ)).support := hd
    rw [MvPolynomial.support_monomial] at this
    split_ifs at this with h
    · simp at this
    · simpa using this
  subst hd'
  have hwt : Finsupp.weight (pivW r v) (Finsupp.single n 1) = pivW r v n := by
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  rw [hwt]
  by_cases hp : (n : ℤ) % r = v ∧ v < (n : ℤ)
  · have hdiv : pivW r v n = 2 * ((n : ℤ) / r).toNat := by unfold pivW; rw [if_pos hp]
    have hx := Int.emod_add_mul_ediv x r
    have hy := Int.emod_add_mul_ediv y r
    have hn1 := Int.emod_add_mul_ediv (n : ℤ) r
    have hx0 := Int.emod_nonneg x hr.ne'
    have hx1 := Int.emod_lt_of_pos x hr
    have hy0 := Int.emod_nonneg y hr.ne'
    have hy1 := Int.emod_lt_of_pos y hr
    have hnq : 0 ≤ (n : ℤ) / r := Int.ediv_nonneg (by omega) hr.le
    have hcast : (((n : ℤ) / r).toNat : ℤ) = (n : ℤ) / r := Int.toNat_of_nonneg hnq
    unfold pot
    generalize x / r = qx at *
    generalize y / r = qy at *
    generalize x % r = rx at *
    generalize y % r = ry at *
    generalize (n : ℤ) / r = j at *
    obtain ⟨h1, h2⟩ := hp
    have hk : r * (j - M - qx + qy) = rx - ry - w := by nlinarith
    have hk0 : -1 ≤ j - M - qx + qy := by
      by_contra hh'
      push Not at hh'
      have : r * (j - M - qx + qy) ≤ -2 * r := by nlinarith
      omega
    have hk1 : j - M - qx + qy ≤ 0 := by
      by_contra hh'
      push Not at hh'
      have : r ≤ r * (j - M - qx + qy) := by nlinarith
      omega
    have hlt : (2 * (j.toNat) : ℤ) = 2 * j := by omega
    have : (pivW r v n : ℤ) = 2 * j := by rw [hdiv, hcast] at *; omega
    rw [this]
    refine le_trans ?_ (le_max_right _ _)
    rcases (show j - M - qx + qy = -1 ∨ j - M - qx + qy = 0 by omega) with h | h
    · split_ifs <;> omega
    · have : rx - ry - w = 0 := by rw [← hk, h]; ring
      split_ifs <;> omega
  · have : pivW r v n = 0 := by unfold pivW; rw [if_neg hp]
    rw [this]; simp

theorem pot_nonneg {r v : ℤ} (hr : 0 < r) {x : ℤ} (hx : 0 ≤ x) : 0 ≤ pot r v x := by
  unfold pot
  have : 0 ≤ x / r := Int.ediv_nonneg hx hr.le
  split_ifs <;> omega

theorem pot_top {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) (M : ℕ) :
    pot r v (r * M + v) = 2 * M := by
  unfold pot
  obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := r * (M : ℤ) + v) (b := r) (r := v) (q := M) hr).2
    ⟨by ring, hv0, hv⟩
  rw [e1, e2, if_pos le_rfl]; ring

/-- **Native labels never have negative available cost.**  For labels of the native lists and ports
(`0 ≤ x, y ≤ r M + v`), the raised entry has weight at most the available cost itself, so the bound
of the paper holds without the maximum. -/
theorem raised_entry_zdeg_native {r v w : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) (hw0 : 0 ≤ w)
    (hwv : w ≤ v) (M : ℕ) {x y : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hy : y ≤ r * M + v) :
    ZDeg (pivW r v) (2 * (M : ℤ) + pot r v x - pot r v y) (hh (r * M + v - w + x - y)) := by
  have h1 := pot_nonneg (v := v) hr hx0
  have h2 := pot_mono (v := v) hr hy
  rw [pot_top hr hv0 hv] at h2
  have := raised_entry_zdeg hr hv0 hv hw0 hwv M x y
  rwa [max_eq_right (by omega)] at this

/-- The available cost of a raised entry can be negative while the entry is a nonzero letter. -/
theorem raised_cost_neg_example :
    (2 * ((1 : ℕ) : ℤ) + pot 3 2 2 - pot 3 2 6 < 0) ∧ (3 * ((1 : ℕ) : ℤ) + 2 - 0 + 2 - 6 = 1) := by
  refine ⟨by unfold pot; decide, by norm_num⟩

end SkewRibbonRecognition
