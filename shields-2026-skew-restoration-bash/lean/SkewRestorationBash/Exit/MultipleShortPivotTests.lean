/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.UpperRecognition
import SkewRestorationBash.Exit.MultipleShortPivot

/-!
# The physical tests of the blind window (`rs:short-pivot`)

On the central portion of the blind band, translated to a finite index set `J`, the first-order
response of the actual creation column to the spectator at `d ∈ J` is `Q G e_d` and that of its raw
residual is `(I + 𝖧_J Q) G e_d`, where `Q` is the native central inverse (an embedded negative
inverse with true cuts) and `G` the actual cap multiplier, invertible on the central block.  This
module carries the three consequences that the paper draws, as statements about those formulas:

* an absent column has zero output, so every native central column is present;
* an actual retained row has zero residual, and at a row that is not native `(I + 𝖧_J Q)` has entry
  one on the diagonal, so every actual central row is native;
* a local row in the open head `[tp, S - 1]` has residual one along its own spectator, so there is
  none.

The derivative formulas themselves are the hypotheses (`hform`).
-/

open scoped Matrix

namespace SkewRestorationBash

section Tests

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]

/-- Row `x` of `Q G` vanishes only if row `x` of `Q` does, for an invertible `G`. -/
theorem row_zero_of_mul_isUnit (Q G : Matrix J J K) (hG : IsUnit G) (x : J)
    (h : ∀ d, (Q * G) x d = 0) : ∀ j, Q x j = 0 := by
  obtain ⟨U, rfl⟩ := hG
  intro j
  have h1 : (Q * (U : Matrix J J K) * (↑U⁻¹ : Matrix J J K)) x j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun d _ => by rw [h d, zero_mul]
  rwa [Matrix.mul_assoc, U.mul_inv, Matrix.mul_one] at h1

/-- **Native central columns are present.**  If a native column `x` (a nonzero row of the native
central inverse `Q`) were absent from the actual flags, its output would vanish for every spectator,
so row `x` of `Q G` would vanish; since `G` is invertible, so would row `x` of `Q`. -/
theorem native_column_present (Q G : Matrix J J K) (hG : IsUnit G) (resp : J → J → K)
    (hform : ∀ d x, resp d x = (Q * G) x d) (x : J) (hnative : ∃ j, Q x j ≠ 0)
    (habsent : ∀ d, resp d x = 0) : False := by
  obtain ⟨j, hj⟩ := hnative
  exact hj (row_zero_of_mul_isUnit Q G hG x (fun d => (hform d x).symm.trans (habsent d)) j)

/-- **Actual central rows are native.**  A retained row `r` has zero residual for every spectator.
If `r` is not a native row, column `r` of `Q` vanishes, so `(I + 𝖧 Q)_{rr} = 1`, hence row `r` of
`(I + 𝖧 Q) G` is nonzero. -/
theorem actual_row_native (HJ Q G : Matrix J J K) (hG : IsUnit G) (resp : J → J → K)
    (hform : ∀ d x, resp d x = ((1 + HJ * Q) * G) x d) (r : J)
    (hnonnative : ∀ k, Q k r = 0) (hretained : ∀ d, resp d r = 0) : False := by
  have hrow := row_zero_of_mul_isUnit (1 + HJ * Q) G hG r
    (fun d => (hform d r).symm.trans (hretained d)) r
  have : (1 + HJ * Q) r r = 1 := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    simp [hnonnative]
  rw [this] at hrow
  exact one_ne_zero hrow

/-- **No row in the open head.**  A local row `r` in the open head has residual one along its own
spectator, so it cannot be retained. -/
theorem open_head_row_absent (resp : J → J → K) (r : J) (hown : resp r r = 1)
    (hretained : ∀ d, resp d r = 0) : False := by
  have := hretained r
  exact one_ne_zero (hown.symm.trans this)

/-- A native column (a retained output column of the embedded inverse) has a nonzero row. -/
theorem embedded_row_ne_zero {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    [LinearOrder J] (rows : I ↪ J) (cols : C ↪ J) (H : Matrix J J K) (hH : H.IsLowerTriangular)
    (B : Matrix C I K) (hBA : B * H.submatrix rows cols = 1) {c : J}
    (hc : c ∈ Set.range cols) : ∃ j, embeddedNegativeInverse rows cols B c j ≠ 0 := by
  obtain ⟨v, -, -, hnz⟩ := (embedded_output_witness_iff rows cols H hH B hBA c).mpr hc
  by_contra hne
  push Not at hne
  apply hnz
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun j _ => by simp; left; convert hne j

/-- A non-native row index is a zero column of the embedded inverse. -/
theorem embedded_col_zero_of_not_row {I C : Type*} [Fintype I] [Fintype C]
    (rows : I ↪ J) (cols : C ↪ J) (B : Matrix C I K) {r : J} (hr : r ∉ Set.range rows) (k : J) :
    embeddedNegativeInverse rows cols B k r = 0 := by
  show -(((1 : Matrix J J K).submatrix cols id)ᵀ * B * (1 : Matrix J J K).submatrix rows id) k r = 0
  simp only [Matrix.neg_apply, neg_eq_zero, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (Matrix.submatrix (1 : Matrix J J K) (rows ·) id) i r = 0 := by
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [if_neg]
    intro h
    exact hr ⟨i, h⟩
  rw [this, mul_zero]

end Tests

end SkewRestorationBash
