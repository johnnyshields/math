/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.PrivateBands
import SkewRestorationClock.Strip.Band

/-!
# The row restrictions of `lem:strip` for the trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`,
second paragraph) as consumed by `Grid.StripBounds` in «Calibration on the pitch grid»
(`lem:private-return`): "Every nongrid row of `P` below `mp` agrees with the corresponding strip
row and sees no input beyond its band.  The same row bound holds for `𝒦`."

The trial `T = A ∘_ω E` has the board `L` of its proper padded inverse, `P = diagP T` and
`𝒦 = kOp L U U'` with `U = diagU T`.  `stripRowP_of_strip` is the row bound for `P`
(`Strip.row_entry_band`); `stripRowK_of_strip` the row bound for `𝒦`, for any second input `U'`
with nonzero constant term: `𝒦 = P M_{1/W}` and `M_{1/W}` is lower triangular.  The column bound
for `𝒦` is not here.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

variable {ω : MarkedInner} {p : ℕ}

/-- **Rows of `P` of the trial see no input beyond their band.** -/
theorem stripRowP_of_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {M N : ℕ}
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (k j : ℕ) (hk : k < M * p) (hnp : ¬ p ∣ k) (hj : (k / p + 1) * p ≤ j) :
    Operators.ext (diagP (ω.compose A)) k j = 0 := by
  have hC := hω.isConnectedSkew_compose hA
  have hspan := span_cellProfile hC
  unfold Operators.ext
  by_cases h : k < Prof.span (cellProfile (ω.compose A)).2 + 1 ∧
      j < Prof.span (cellProfile (ω.compose A)).2 + 1
  · simp only [h, and_self, ↓reduceDIte]
    have := row_entry_band hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip hk hnp hj
      (by rw [← hspan]; omega)
    unfold entryP at this
    simpa [h] using this
  · simp only [h, ↓reduceDIte]

/-- **Rows of `𝒦` of the trial see no input beyond their band.** -/
theorem stripRowK_of_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {M N : ℕ}
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    {U' : LambdaField⟦X⟧} (hU' : constantCoeff U' ≠ 0)
    (k j : ℕ) (hk : k < M * p) (hnp : ¬ p ∣ k) (hj : (k / p + 1) * p ≤ j) :
    Operators.ext (kOp (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) (diagU (ω.compose A))
      U') k j = 0 := by
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (diagU (ω.compose A)) ≠ 0 := by
    rw [constantCoeff_diagU]; exact one_ne_zero
  have e := projOpOf_mul_inv_wOf (m := Prof.span (cellProfile (ω.compose A)).2)
    (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) hH hU hU'
  rw [← e, ext_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hxj : x < j
  · rw [ext_mulMat]
    simp [not_le.2 hxj]
  · rw [show ext (projOpOf (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) jtSeries
        (diagU (ω.compose A))) k x = 0 from
      stripRowP_of_strip hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip k x hk hnp (by omega),
      zero_mul]

/-- **`StripBounds` of the trial from the row bounds of `lem:strip` and the named column bound.**
`hcol` is the column bound for `𝒦` (a column of phase other than `w` whose reflected row lies
below `M p` has no output in an earlier band), not yet derived. -/
theorem stripBounds_of_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {M N : ℕ}
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    {U' : LambdaField⟦X⟧} (hU' : constantCoeff U' ≠ 0)
    (hcol : ∀ k j : ℕ, Prof.span (cellProfile (ω.compose A)).2 - j < M * p →
      j % p ≠ ω.width → k < j / p * p →
      Operators.ext (kOp (Prof.properPaddedInverse (cellProfile (ω.compose A)).2)
        (diagU (ω.compose A)) U') k j = 0) :
    StripBounds (diagP (ω.compose A))
      (kOp (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) (diagU (ω.compose A)) U')
      p ω.width M where
  rowP k j hk hnp hj := stripRowP_of_strip hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip k j hk hnp hj
  rowK k j hk hnp hj := stripRowK_of_strip hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip hU' k j hk hnp hj
  colK k j h1 h2 h3 := hcol k j h1 h2 h3

end SkewRestorationClock.Grid
