/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsInclude.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadBlocks

/-!
# The converse of `lem:include`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:include`, second sentence): "Conversely it suffices for inclusion
that `B - A - e f` be strictly lower triangular."

The proof of the paper: undo both multipliers; the bare difference is the creation column times the
internal first row plus a strictly lower error.  A missing proper initial row leaves a zero input
column of the internal inverse, including its first entry, contrary to the initial upper witness.  A
positive internal column missing from the initial list has zero initial creation coefficient there,
contrary to the internal upper witness.

The upper witnesses are the named hypotheses `UpperWitnessRow` (every selected row `r` has an
entry `L[c, r] ≠ 0` with `c ≤ r`, the entry against the first column of its component) and
`UpperWitnessCol` (every selected column `c` has an entry `L[c, i] ≠ 0` with `c ≤ i`, the entry
against the last row of its component).  `converse_core` is the converse for the bare inverses,
`converse_include` for the heads `B = M_{1/U} L_B M_V`, `A = M_{1/U} L_A M_V`.  The witnesses
themselves (nonzero cofactors by strict internal height) are the extreme entries of
`Ribbon.extreme_value` for the first column/last row; the general pair (column, last row) and (first
column, row) is not proved here.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

variable {K : Type*} [Field K] {w : ℕ}

/-- Every selected row has a nonzero entry on or above the diagonal. -/
def UpperWitnessRow (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (I : Finset (Fin (w + 1))) : Prop :=
  ∀ r ∈ I, ∃ c, c ≤ r ∧ L c r ≠ 0

/-- Every selected column has a nonzero entry on or above the diagonal. -/
def UpperWitnessCol (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (C : Finset (Fin (w + 1))) : Prop :=
  ∀ c ∈ C, ∃ i, c ≤ i ∧ L c i ≠ 0

/-- **The converse for the bare inverses.** -/
theorem converse_core {M LA LB : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {CA IA CB IB : Finset (Fin (w + 1))} (hA : IsPaddedInverse M LA CA IA)
    (hB : IsPaddedInverse M LB CB IB) (h0 : (0 : Fin (w + 1)) ∉ CA)
    (hE : ∀ c i, c ≤ i →
      (LB - LA - Matrix.vecMulVec (borderU M LA 0) (LB 0)) c i = 0)
    (wA : UpperWitnessRow LA IA) (wB : UpperWitnessCol LB CB) :
    IA ⊆ IB ∧ CB ⊆ insert 0 CA := by
  constructor
  · intro r hr
    by_contra hrB
    obtain ⟨c, hcr, hne⟩ := wA r hr
    have := hE c r hcr
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at this
    rw [hB.col_eq_zero c r hrB, hB.col_eq_zero 0 r hrB] at this
    apply hne
    linear_combination -this
  · intro c hc
    by_contra hcn
    rw [Finset.mem_insert, not_or] at hcn
    obtain ⟨i, hci, hne⟩ := wB c hc
    have := hE c i hci
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at this
    rw [hA.row_eq_zero c hcn.2 i, borderU_eq_zero 0 hA.row_eq_zero hcn.2 hcn.1] at this
    apply hne
    linear_combination this

theorem mulMat_lower' (g : K⟦X⟧) {x y : Fin (w + 1)} (h : x < y) : mulMat w g x y = 0 := by
  simp [mulMat_apply, not_le.mpr h]

theorem strictLower_mul_left (T X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hT : ∀ x y, x < y → T x y = 0) (hX : ∀ x y, x ≤ y → X x y = 0) :
    ∀ x y, x ≤ y → (T * X) x y = 0 := by
  intro x y hxy
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ≤ x
  · rw [hX k y (hk.trans hxy), mul_zero]
  · rw [hT x k (not_le.mp hk), zero_mul]

theorem strictLower_mul_right (X T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hT : ∀ x y, x < y → T x y = 0) (hX : ∀ x y, x ≤ y → X x y = 0) :
    ∀ x y, x ≤ y → (X * T) x y = 0 := by
  intro x y hxy
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k < y
  · rw [hT k y hk, mul_zero]
  · rw [hX x k (hxy.trans (not_lt.mp hk)), zero_mul]

/-- The first row of the head is the first row of `L` times `M_V` when `U(0) = 1`. -/
theorem first_row_projOpOf_eq (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (H U : K⟦X⟧)
    (hU : constantCoeff U = 1) : projOpOf L H U 0 = L 0 ᵥ* mulMat w (H * U) := by
  ext j
  unfold projOpOf
  rw [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
  · simp [mulMat_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, hU]
  · intro l _ hl
    rw [mulMat_lower' _ (Fin.pos_iff_ne_zero.mpr hl), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The converse of `lem:include` for the heads** `B = M_{1/U} L_B M_V`, `A = M_{1/U} L_A M_V`,
`U = 1 - L_A H`, `H(0) = 1`: if `B - A - e f` is strictly lower triangular, `f = e_0^T B`, the
internal selection includes the initial rows and its columns lie in the initial list with `0`
restored (under the two upper witnesses). -/
theorem converse_include {H : K⟦X⟧} (hH0 : constantCoeff H = 1)
    {LA LB : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {CA IA CB IB : Finset (Fin (w + 1))}
    (hA : IsPaddedInverse (mulMat w H) LA CA IA) (hB : IsPaddedInverse (mulMat w H) LB CB IB)
    (h0 : (0 : Fin (w + 1)) ∉ CA) (wA : UpperWitnessRow LA IA) (wB : UpperWitnessCol LB CB)
    (hlow : ∀ x y, x ≤ y →
      (projOpOf LB H (unitU w LA H) - projOpOf LA H (unitU w LA H) -
        Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (projOpOf LB H (unitU w LA H) 0)) x y = 0) :
    IA ⊆ IB ∧ CB ⊆ insert 0 CA := by
  set U := unitU w LA H with hUdef
  have hU0 : constantCoeff U = 1 := constantCoeff_unitU LA H (hA.row_eq_zero 0 h0)
  have hV0 : constantCoeff (H * U) = 1 := by rw [map_mul, hH0, hU0, one_mul]
  have hUne : constantCoeff U ≠ 0 := by rw [hU0]; exact one_ne_zero
  have hVne : constantCoeff (H * U) ≠ 0 := by rw [hV0]; exact one_ne_zero
  set E := LB - LA - Matrix.vecMulVec (coeffVec w U) (LB 0) with hE
  have heq : projOpOf LB H U - projOpOf LA H U -
      Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (projOpOf LB H U 0) =
        mulMat w U⁻¹ * E * mulMat w (H * U) := by
    rw [first_row_projOpOf_eq LB H U hU0, hE]
    unfold projOpOf
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, mulMat_mulVec, PowerSeries.inv_mul_cancel _ hUne]
  have hE' : E = mulMat w U * (mulMat w U⁻¹ * E * mulMat w (H * U)) * mulMat w (H * U)⁻¹ := by
    have h1 : mulMat w U * mulMat w U⁻¹ = 1 := mulMat_mul_inv hUne
    have h2 : mulMat w (H * U) * mulMat w (H * U)⁻¹ = 1 := mulMat_mul_inv hVne
    calc E = (mulMat w U * mulMat w U⁻¹) * E * (mulMat w (H * U) * mulMat w (H * U)⁻¹) := by
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hX : ∀ x y, x ≤ y → (mulMat w U⁻¹ * E * mulMat w (H * U)) x y = 0 := by
    intro x y h; rw [← heq]; exact hlow x y h
  have h1 := strictLower_mul_left (mulMat w U) _ (fun x y h => mulMat_lower' _ h) hX
  have h2 := strictLower_mul_right _ (mulMat w (H * U)⁻¹) (fun x y h => mulMat_lower' _ h) h1
  have hlowE : ∀ c i, c ≤ i → E c i = 0 := by
    intro c i h
    have := h2 c i h
    rw [← hE'] at this
    exact this
  have hbu : borderU (mulMat w H) LA 0 = coeffVec w U := borderU_eq_unitU LA
  exact converse_core hA hB h0 (fun c i h => by rw [hbu]; exact hlowE c i h) wA wB

end SkewRestorationClock.Operators
