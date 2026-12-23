/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/HeadDevRows.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.LineOfAction
import SkewRestorationClock.Compensation.Comp2HeadDev
import SkewRestorationClock.Operators.HeadsCuts

/-!
# The native positive output rows of a head from the row-deleted deviation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»: "A free head with
native positive output rows and native action on `R_0` is native by `eq:flags`", with `prop:admission`
(«Two free first heads»: `B_j = A + e f_j + X_j`, `e_0^t X_j = 0`).

`rows_of_headDev`: if the row-deleted deviation `X_j = headDev L p w j` of the proper board `L` vanishes, the
head block of the projection has the same rows `1, …, w` as the initial block, hence (by `lem:include` for the
neutral choice) the same rows as the native projection with the gauge of the initial head.
`hrows_of_headDev`: this is the hypothesis `hrows` of `nativeLineData_of_chart_cuts_rows`, for every padded `L₀`
with the flags of the first neutral list.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Compensation PowerSeries Matrix

/-- The initial half of `nesting_of_between`. -/
theorem initial_nesting_of_between {w : ℕ} {IA CA : Finset (Fin (w + 1))}
    {I X : Finset ℕ × Finset ℕ} {T : Finset ℕ × Finset ℕ}
    (hI : I = (IA.image Fin.val, insert 0 (CA.image Fin.val))) (hX : BetweenCaps I T X) :
    IA ⊆ Finset.univ.filter (fun r : Fin (w + 1) => (r : ℕ) ∈ X.1) ∧
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ X.2) ⊆ insert 0 CA := by
  obtain ⟨h1, -, -, h4⟩ := hX
  subst hI
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1 (Finset.mem_image_of_mem Fin.val hi)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have := h4 hc
    simp only [Finset.mem_insert, Finset.mem_image] at this ⊢
    rcases this with h0 | ⟨c', hc', hcc⟩
    · left; exact Fin.ext (by simpa using h0)
    · right; rwa [← Fin.val_injective hcc]

/-- **Zero deviation gives the rows `1, …, w` of the head block equal to those of the initial block**, both
written with the gauge of the initial head. -/
theorem rows_of_headDev {n : ℕ} (P : Profile n) {p w j : ℕ}
    (hw0 : 0 + (w + 1) ≤ Prof.span P + 1) (hwj : j * p + (w + 1) ≤ Prof.span P + 1)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (c1 : IsCut (Prof.properPaddedInverse P) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse P) (j * p + (w + 1)))
    (hdev : Cell.headDev (Prof.properPaddedInverse P) p w j = 0) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ k,
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) i k =
      projOpOf (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) i k := by
  intro i hi k
  set L := Prof.properPaddedInverse P with hL
  have hU0 : constantCoeff (unitU (Prof.span P) L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU L jtSeries
      ((Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0 (Prof.properPadded_zero_notMem P))]
    exact one_ne_zero
  have hag := unitU_blk_agree (H := jtSeries) L (w := w) (by omega) (by simpa using hcut1)
  have e1 := blk_projOpOf_local L jtSeries (unitU (Prof.span P) L jtSeries) hwj c1 c2 _ hag hU0
  have e0 := blk_projOpOf_local L jtSeries (unitU (Prof.span P) L jtSeries) hw0 (Cell.isCut_zero _)
    (by simpa using hcut1) _ hag hU0
  have hd := (Cell.headDev_eq_zero_iff L p w j).mp hdev
  have hrow := congrFun (congrFun hd i) k
  simp only [projOp] at hrow
  rw [e1, e0] at hrow
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at hrow
  have he : (coeffVec w (1 : LambdaField⟦X⟧)) i = 0 := by
    simp [coeffVec, coeff_one, Fin.val_eq_zero_iff, hi]
  rw [he, zero_mul] at hrow
  exact sub_eq_zero.mp hrow

/-- **`hrows` of `nativeLineData_of_chart_cuts_rows` from the zero deviation.**  For every padded `L₀` with the
flags of the first neutral list of the slot, the rows `1, …, w` of the head block's projection (initial gauge)
equal those of `P_{L₀}`: the deviation `X_j` vanishes and `L₀` has the initial cap of `LA` (`lem:include`,
`neutral_between`). -/
theorem hrows_of_headDev {r p w j : ℕ} (P : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    (hlt : w < Prof.span P) (hwj : j * p + (w + 1) ≤ Prof.span P + 1)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (c1 : IsCut (Prof.properPaddedInverse P) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse P) (j * p + (w + 1)))
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1)
    (hdev : Cell.headDev (Prof.properPaddedInverse P) p w j = 0)
    (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat w jtSeries) L₀
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1)) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ k,
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) i k =
      projOpOf L₀ jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) i k := by
  have hw0 : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  have hA := isPaddedInverse_blk (Prof.isPaddedInverse_properPaddedInverse P) hw0 (Cell.isCut_zero _)
    (by simpa using hcut1)
  have hz := headLists_zero_flags P (p := p) hw0 hlt
  rw [hI] at hz
  obtain ⟨hb0, -⟩ := neutral_between hbase
  obtain ⟨n1, n2⟩ := initial_nesting_of_between hz hb0
  have hcap := initialCap_of_include hA h₀ n1 n2 (zero_notMem_winSel_cols P hw0)
  intro i hi k
  rw [rows_of_headDev P hw0 hwj hcut1 c1 c2 hdev i hi k]
  exact (hcap i k hi).symm

end SkewRestorationClock.Grid
