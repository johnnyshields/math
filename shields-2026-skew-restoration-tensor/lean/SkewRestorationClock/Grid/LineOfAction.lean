/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LineOfAction.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.HeadFlags

/-!
# The line condition from the action on `R_0` and the positive output rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column» (`lem:free-action`
and the sentence "A free head with native positive output rows and native action on `R_0` is native by `eq:flags`").

`eq_smul_E0_of_action_rows`: a matrix that kills `R_0 = ker ρ_W` and has zero positive output rows (rows `1, …, w`) is
a multiple of `E_0 = e_0 ρ_W` (for `W_0 ≠ 0`).  `nativeLineData_of_chart_cuts_rows`: the line condition (L5) of
`nativeLineData_of_chart_cuts` splits into the action of the head on `R_0` (the output of `lem:free-action`) and the
native positive output rows of the head, each stated for the explicit end boards.

`action_of_head_sums`: the cancellation at the end of `lem:free-action`: from the head sum identity
`P_H v + B v = (A' + B') v` and `(A' + B') - (A + B) ∈ K E_0`, the action `P_H v = A v` on `R_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Compensation PowerSeries Matrix

/-- **A matrix killing `R_0` with zero positive output rows is a multiple of `E_0`.** -/
theorem eq_smul_E0_of_action_rows {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    {X : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hact : ∀ x, rhoRow w W ⬝ᵥ x = 0 → X *ᵥ x = 0)
    (hrows : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, X i j = 0) :
    ∃ e : K, X = e • E0 w W := by
  set c : K := coeff 0 W with hc
  have hc0 : c ≠ 0 := by rwa [hc, coeff_zero_eq_constantCoeff_apply]
  have hρlast : rhoRow w W (Fin.last w) = c := by simp [rhoRow, hc]
  refine ⟨X 0 (Fin.last w) / c, ?_⟩
  ext i j
  by_cases hi : i = 0
  · subst hi
    -- the test vector `c e_j - ρ_j e_last` lies in `ker ρ`
    set x : Fin (w + 1) → K := fun k => (if k = j then c else 0) - (if k = Fin.last w then rhoRow w W j else 0)
      with hx
    have hxρ : rhoRow w W ⬝ᵥ x = 0 := by
      simp only [hx, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hρlast]; ring
    have h0 := congrFun (hact x hxρ) 0
    simp only [Matrix.mulVec, dotProduct, hx, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply] at h0
    simp only [Matrix.smul_apply, E0, Matrix.vecMulVec_apply, smul_eq_mul]
    have he0 : (e0 w : Fin (w + 1) → K) 0 = 1 := by simp [e0]
    rw [he0, one_mul]
    field_simp
    linear_combination h0
  · simp only [Matrix.smul_apply, E0, Matrix.vecMulVec_apply, smul_eq_mul]
    have he0 : (e0 w : Fin (w + 1) → K) i = 0 := by simp [e0, hi]
    rw [he0, zero_mul, mul_zero]
    exact hrows i hi j

/-- **The line condition from the action on `R_0` and the positive output rows**, for the end boards of a mate. -/
theorem nativeLineData_of_chart_cuts_rows {r p w M j : ℕ} (P : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    (hspan : M * p + w = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p w M = slotHead cs s t R C 1 0)
    (hact : ∀ L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
      ∀ x, rhoRow w (jtSeries *
            unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries *
            unitU w (antiT (Operators.blk (Prof.properPaddedInverse P) (M * p) (M * p) (w + 1)))
              jtSeries) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
          (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries
          (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) *ᵥ x)
    (hrows : ∀ L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
      ∀ i : Fin (w + 1), i ≠ 0 → ∀ k,
        projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
          (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) i k =
        projOpOf L₀ jtSeries
          (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) i k) :
    ∃ (W U : LambdaField⟦X⟧) (I T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      constantCoeff W ≠ 0 ∧ constantCoeff U ≠ 0 ∧ constantCoeff (jtSeries * U) ≠ 0 ∧
      NativeLineData (p := p) P j W U I T (slotHead cs s t R C 0 0) (slotHead cs s t R C 1 1) := by
  have hw0 : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  have hwM : M * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hA := isPaddedInverse_blk hL hw0 (Cell.isCut_zero _) (by simpa using hcut1)
  have hB := isPaddedInverse_blk hL hwM hcut2
    (by rw [show M * p + (w + 1) = Prof.span P + 1 by omega]; exact Cell.isCut_top _)
  have hJ := hB.antiT
  rw [antiT_mulMat] at hJ
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ jtSeries (hA.row_eq_zero 0 (zero_notMem_winSel_cols P hw0))]
    exact one_ne_zero
  have hU' : constantCoeff (unitU w
      (antiT (Operators.blk (Prof.properPaddedInverse P) (M * p) (M * p) (w + 1))) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ jtSeries (hJ.row_eq_zero 0 (headLists_last_flags P hwM hspan hpos).2.2)]
    exact one_ne_zero
  have hW : constantCoeff (jtSeries *
      unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries *
      unitU w (antiT (Operators.blk (Prof.properPaddedInverse P) (M * p) (M * p) (w + 1)))
        jtSeries) ≠ 0 := by
    rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  refine nativeLineData_of_chart_cuts P hbase hspan hpos hcut1 hcut2 hI hT ?_
  intro L₀ L₁ h₀ h₁
  obtain ⟨e, he⟩ := eq_smul_E0_of_action_rows hW
    (X := projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) -
      projOpOf L₀ jtSeries (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries))
    (fun x hx => by rw [Matrix.sub_mulVec, hact L₀ h₀ x hx, sub_self])
    (fun i hi k => by rw [Matrix.sub_apply, hrows L₀ h₀ i hi k, sub_self])
  exact ⟨e, he⟩

/-- **The cancellation at the end of `lem:free-action`.**  The head sum identity on the normal
`P_H v + B v = S v` (`S = A' + B'`, the two source ends; `B` the opposite child), the two frames
`S - (A + B) = α E_0` and `v ∈ R_0` give `P_H v = A v`. -/
theorem action_of_head_sums {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}
    {PH A B S : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {α : K}
    (hframes : S - (A + B) = α • E0 w W) {v : Fin (w + 1) → K} (hv : rhoRow w W ⬝ᵥ v = 0)
    (hsum : PH *ᵥ v + B *ᵥ v = S *ᵥ v) : PH *ᵥ v = A *ᵥ v := by
  have h1 : (S - (A + B)) *ᵥ v = 0 := by
    rw [hframes, Matrix.smul_mulVec, E0_mulVec_of_mem hv, smul_zero]
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, sub_eq_zero] at h1
  have : PH *ᵥ v + B *ᵥ v = A *ᵥ v + B *ᵥ v := hsum.trans h1
  exact add_right_cancel this

/-- **Conversely**, a multiple of `E_0` kills `R_0` and has zero positive output rows: the split into action and
rows loses nothing. -/
theorem action_rows_of_smul_E0 {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {e : K}
    {X : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (h : X = e • E0 w W) :
    (∀ x, rhoRow w W ⬝ᵥ x = 0 → X *ᵥ x = 0) ∧ ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, X i j = 0 := by
  subst h
  refine ⟨fun x hx => ?_, fun i hi j => ?_⟩
  · rw [Matrix.smul_mulVec, E0_mulVec_of_mem hx, smul_zero]
  · have he0 : (e0 w : Fin (w + 1) → K) i = 0 := by simp [e0, hi]
    simp only [Matrix.smul_apply, E0, Matrix.vecMulVec_apply, smul_eq_mul, he0, zero_mul, mul_zero]

end SkewRestorationClock.Grid
