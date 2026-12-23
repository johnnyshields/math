/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyColumn.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CopyBlock
import SkewRestorationClock.Domino.CeilSym

/-!
# The column `y` of a component through the lower gauges

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`, `eq:extreme-ratio`): "`R_V(n) = χ C_V(γ + n, y)` `(0 ≤ n ≤ U)`", with `R_V = U_{A_V}/u_V`.

For a component `[g, y]` of the `t = 0` inverse `L₀` of a strip (`CompData`), the two outside cuts
force the lower triangular gauges of `constM (indOp S S₁ S₂) = A L₀ B` to act on the column `y`
only through the diagonal entry `B y y` of the right gauge:

* `gauge_column`: `(A L B)_{x y} = (∑_{x' ∈ [g, x]} A_{x x'} L_{x' y}) B_{y y}` for `x ∈ [g, y]`.
* `colSeries`: the column `y` of the component as a polynomial in `X`, `∑ L₀(g + m, y) X^m`.
* `extreme_ratio`: for `0 ≤ n ≤ y - g`,
  `constM (indOp S S₁ S₂) (g + n, y) = gaugeC · coeff_n (û⁻¹ · colSeries)`, and with
  `colSeries = χ⁻¹ U_A` (`compInv_borderU`) this is `χ C_V(g + n, y) = gaugeC · coeff_n (U_A / û)`.
  The scalar `gaugeC = û(0) / (û₁(0) û₂(0))` is the diagonal entry of the right gauge.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset PowerSeries

section Generic

variable {K : Type*} [Field K] {n : ℕ} {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
  {g y : Fin n}

/-- For `x' ≤ y` the product of a row of `L` with the column `y` of a lower triangular `B`. -/
theorem CompData.LB_col (h : CompData M L C I g y) {B : Matrix (Fin n) (Fin n) K}
    (hB : IsLower B) {x' : Fin n} (hx' : x' ≤ y) : (L * B) x' y = L x' y * B y y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hlt | hlt
    · rw [hB k y hlt, mul_zero]
    · rw [h.cutR x' k hx' hlt, zero_mul]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- **The column `y` through two lower triangular gauges.** -/
theorem CompData.gauge_column (h : CompData M L C I g y) {A B : Matrix (Fin n) (Fin n) K}
    (hA : IsLower A) (hB : IsLower B) {x : Fin n} (hx : x ∈ Icc g y) :
    (A * L * B) x y = (∑ x' ∈ Icc g x, A x x' * L x' y) * B y y := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_mul]
  have hxy := (Finset.mem_Icc.mp hx).2
  have hgy := h.hgy
  have h1 : ∑ x', A x x' * (L * B) x' y = ∑ x' ∈ Icc g x, A x x' * (L * B) x' y := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro x' _ hx'
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx'
    rcases hx' with hlt | hlt
    · rw [h.LB_col hB (le_of_lt (lt_of_lt_of_le hlt hgy)), h.cutL x' y hlt hgy]
      ring
    · rw [hA x x' hlt, zero_mul]
  rw [h1]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  rw [h.LB_col hB (le_trans (Finset.mem_Icc.mp hx').2 hxy)]
  ring

end Generic

section Strip

variable {p : ℕ}

/-- The column `y` of a component starting at `g` as a polynomial: the coefficient of `X^m` is
`L (g + m) y`. -/
noncomputable def colSeries {K : Type*} [Field K] (L : Matrix (Fin p) (Fin p) K) (g y : Fin p) :
    K⟦X⟧ :=
  PowerSeries.mk fun m =>
    if hm : (g : ℕ) + m ≤ (y : ℕ) then L ⟨g + m, by have := y.2; omega⟩ y else 0

theorem coeff_colSeries {K : Type*} [Field K] (L : Matrix (Fin p) (Fin p) K) (g y : Fin p) {m : ℕ}
    (hm : (g : ℕ) + m ≤ (y : ℕ)) :
    coeff m (colSeries L g y) = L ⟨g + m, by have := y.2; omega⟩ y := by
  simp only [colSeries, coeff_mk, dif_pos hm]

/-- The diagonal entry of the right gauge of `constM (indOp S S₁ S₂)` at `y`:
`û(0) / (û₁(0) û₂(0))`. -/
noncomputable def gaugeC (S S₁ S₂ : AnyStrip LambdaField p jtSeries) (y : Fin p) : LambdaField :=
  (toep p (jtSeries * S.û) * toep p (normW S₁ S₂)⁻¹) y y

theorem gaugeC_ne (hp : 0 < p) (S S₁ S₂ : AnyStrip LambdaField p jtSeries) (y : Fin p) :
    gaugeC S S₁ S₂ y ≠ 0 := by
  have := gauge_diag_ne hp S S₁ S₂ y y
  exact right_ne_zero_of_mul this

/-- The convolution of the left gauge with the column. -/
theorem sum_gauge_column {K : Type*} [Field K] (L : Matrix (Fin p) (Fin p) K) (u : K⟦X⟧)
    (g y : Fin p) {n : ℕ} (hn : (g : ℕ) + n ≤ (y : ℕ)) :
    ∑ x' ∈ Icc g (⟨g + n, by have := y.2; omega⟩ : Fin p), toep p u ⟨g + n, by have := y.2; omega⟩ x' * L x' y =
      coeff n (u * colSeries L g y) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  refine Finset.sum_bij (fun k hk => (⟨g + (n - k), by have := y.2; have := Finset.mem_range.mp hk; omega⟩ : Fin p)) ?_ ?_ ?_ ?_
  · intro k hk
    have := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  · intro k hk k' hk' hkk
    have := Finset.mem_range.mp hk
    have := Finset.mem_range.mp hk'
    have := congrArg Fin.val hkk
    simp only at this
    omega
  · intro x' hx'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx'
    have h1' := Fin.le_def.mp h1
    have h2' := Fin.le_def.mp h2
    simp only at h2'
    refine ⟨(g : ℕ) + n - x', Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    simp only
    omega
  · intro k hk
    have hkn := Finset.mem_range.mp hk
    simp only
    rw [coeff_colSeries L g y (by omega)]
    unfold toep
    rw [constM_phaseMat, if_pos (by simp only [Fin.le_def]; omega)]
    simp only
    congr 3
    omega

/-- **`eq:extreme-ratio`**: the column `y` of the component of a strip through the two lower
gauges.  For `0 ≤ n ≤ y - g`, `constM (indOp S S₁ S₂) (g + n, y)` is the right gauge constant
times the coefficient of `X^n` in `û⁻¹ · colSeries`. -/
theorem extreme_ratio {S S₁ S₂ : AnyStrip LambdaField p jtSeries} {C I : Finset (Fin p)}
    {g y : Fin p} (h : CompData (toep p jtSeries) (constM S.L) C I g y) {n : ℕ}
    (hn : (g : ℕ) + n ≤ (y : ℕ)) :
    constM (indOp S S₁ S₂) ⟨g + n, by have := y.2; omega⟩ y =
      gaugeC S S₁ S₂ y * coeff n ((S.û)⁻¹ * colSeries (constM S.L) g y) := by
  have hx : (⟨g + n, by have := y.2; omega⟩ : Fin p) ∈ Icc g y :=
    Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr hn⟩
  rw [constM_indOp, h.gauge_column (isLower_toep _)
    (isLower_mul (isLower_toep _) (isLower_toep _)) hx, sum_gauge_column _ _ g y hn, mul_comm]
  rfl

end Strip

end SkewRestorationClock.Domino
