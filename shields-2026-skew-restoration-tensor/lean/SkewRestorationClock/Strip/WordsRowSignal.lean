/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsRowSignal.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsGrid

/-!
# The signals of a diagram with an empty proper board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

A connected diagram whose profile has no selected row or column (a single row of cells) has the
zero padded inverse, so `U_B = 1` and `V_B = H` (`diagU_eq_one_of_empty`,
`diagSignal_X_eq_of_empty`).  For `rowInnerFour ∘ (5)` and its half-turn the profile is empty
(`rowFour_profile_zero`, `rowFour_rot_profile_zero`), so every coefficient of the `X` signal is a
letter `h_k`: nonzero (`coeff_diagSignal_X_ne_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix
  SkewRestorationClock.Windows

/-- A diagram with an empty profile has `U_B = 1`. -/
theorem diagU_eq_one_of_empty {B : Diagram} (h : (cellProfile B).1 = 0) : diagU B = 1 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse (cellProfile B).2
  haveI : IsEmpty (Fin (cellProfile B).1) := by rw [h]; exact Fin.isEmpty'
  have hC : Finset.univ.image (Prof.properCol (cellProfile B).2) = ∅ := by
    rw [Finset.univ_eq_empty]; rfl
  have h0 : Prof.properPaddedInverse (cellProfile B).2 = 0 := by
    ext c i
    exact hL.row_eq_zero c (by rw [hC]; simp) i
  unfold diagU
  rw [h0]
  unfold unitU
  rw [Matrix.zero_mulVec]
  have h00 : ofVec (Prof.span (cellProfile B).2)
      (0 : Fin (Prof.span (cellProfile B).2 + 1) → LambdaField)
      = 0 := by
    ext k; simp [ofVec]
  rw [h00, sub_zero]

/-- For an empty profile `V_B = H`. -/
theorem diagSignal_X_eq_of_empty {B : Diagram} (h : (cellProfile B).1 = 0) :
    diagSignal B .X = jtSeries := by
  unfold diagSignal
  rw [diagU_eq_one_of_empty h, mul_one]

/-- Every coefficient of `H` is nonzero over `LambdaField`. -/
theorem coeff_jtSeries_ne_zero (k : ℕ) : coeff k jtSeries ≠ 0 := by
  unfold jtSeries
  rw [coeff_mk]
  have hinj := IsFractionRing.injective Lambda LambdaField
  intro h
  have : hPos k = 0 := hinj (h.trans (map_zero _).symm)
  unfold hPos at this
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceDIte] at this
    exact MvPolynomial.X_ne_zero _ this
  · simp only [hk, ↓reduceDIte] at this
    exact one_ne_zero this

theorem coeff_diagSignal_X_ne_zero {B : Diagram} (h : (cellProfile B).1 = 0) (k : ℕ) :
    coeff k (diagSignal B .X) ≠ 0 := by
  rw [diagSignal_X_eq_of_empty h]
  exact coeff_jtSeries_ne_zero k

/-- **A diagram whose words have no column flag has an empty profile.** -/
theorem profile_zero_of_words {B : Diagram} (hB : IsConnectedSkew B)
    (hY : ∀ k, 1 ≤ k → k ≤ span B → wordY B k = 0) : (cellProfile B).1 = 0 := by
  have hv := hB.exists_translate_cells
  set P := (cellProfile B).2 with hP
  have hsp := span_cells_of_translate hv
  have hempty : profCols P = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    have h1 := cols_pos P hy
    have h2 := cols_lt_span P hy
    have h3 := (mem_profCols_iff_word P (by omega)).1 hy
    rw [(word_cells_of_translate hv (by omega)).2] at h3
    rw [hY y (by omega) (by omega)] at h3
    exact absurd h3 (by norm_num)
  have := profCols_card P
  rw [hempty] at this
  simpa using this.symm

theorem rowInnerFour_legal : rowInnerFour.IsLegal := by decide +kernel

theorem rowFour_profile_zero :
    (cellProfile (rowInnerFour.compose (skewOf [5] []))).1 = 0 := by
  have hC := rowInnerFour_legal.isConnectedSkew_compose (D := skewOf [5] []) (by decide +kernel)
  exact profile_zero_of_words hC (by
    have : span (rowInnerFour.compose (skewOf [5] [])) = 16 := by decide +kernel
    rw [this]; decide +kernel)

theorem rowFour_rot_profile_zero :
    (cellProfile (rowInnerFour.rotate.compose (rotate (skewOf [5] [])))).1 = 0 := by
  have hC := (MarkedInner.isLegal_rotate rowInnerFour_legal).isConnectedSkew_compose
    (D := rotate (skewOf [5] [])) (isConnectedSkew_rotate (by decide +kernel))
  exact profile_zero_of_words hC (by
    have : span (rowInnerFour.rotate.compose (rotate (skewOf [5] []))) = 16 := by decide +kernel
    rw [this]; decide +kernel)

end SkewRestorationClock.Strip
