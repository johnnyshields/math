/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadWindowProduct

/-!
# The proper determinant over an arbitrary set of square cuts

When only some of the grid boundaries are square cuts (the others lie inside a full high cell),
the proper determinant is still the product of the window determinants between consecutive
genuine cuts.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField letterOf)

/-- The `t`-th element of a finite set of cuts, held at its maximum from the end on. -/
noncomputable def cutEnum (P : Finset ℕ) (hP : P.Nonempty) (t : ℕ) : ℕ :=
  if h : t < P.card then P.orderEmbOfFin rfl ⟨t, h⟩ else P.max' hP

theorem cutEnum_monotone (P : Finset ℕ) (hP : P.Nonempty) : Monotone (cutEnum P hP) := by
  apply monotone_nat_of_le_succ
  intro t
  unfold cutEnum
  by_cases h1 : t + 1 < P.card
  · have h0 : t < P.card := by omega
    rw [dif_pos h0, dif_pos h1]
    exact (P.orderEmbOfFin rfl).monotone (by simp [Fin.le_def])
  · by_cases h0 : t < P.card
    · rw [dif_pos h0, dif_neg h1]
      exact Finset.le_max' _ _ (P.orderEmbOfFin_mem rfl _)
    · rw [dif_neg h0, dif_neg h1]

theorem cutEnum_mem (P : Finset ℕ) (hP : P.Nonempty) (t : ℕ) : cutEnum P hP t ∈ P := by
  unfold cutEnum
  split_ifs
  · exact P.orderEmbOfFin_mem rfl _
  · exact P.max'_mem hP

theorem cutEnum_zero (P : Finset ℕ) (hP : P.Nonempty) (h0 : 0 ∈ P) : cutEnum P hP 0 = 0 := by
  have hc : 0 < P.card := Finset.card_pos.mpr hP
  unfold cutEnum
  rw [dif_pos hc]
  have hmin : P.orderEmbOfFin rfl ⟨0, hc⟩ = P.min' hP := Finset.orderEmbOfFin_zero rfl hc
  rw [hmin]
  exact Nat.eq_zero_of_le_zero (Finset.min'_le _ _ h0)

theorem cutEnum_last (P : Finset ℕ) (hP : P.Nonempty) : cutEnum P hP (P.card - 1) = P.max' hP := by
  have hc : 0 < P.card := Finset.card_pos.mpr hP
  unfold cutEnum
  rw [dif_pos (by omega)]
  have := Finset.orderEmbOfFin_last (s := P) rfl hc
  convert this using 2

/-- The proper determinant is the product of the window determinants between consecutive members
of any set of genuine square cuts containing `0` and a bound above every row. -/
theorem det_proper_windows_of_cutSet {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (S : Finset ℕ) (hS : S.Nonempty) (h0 : 0 ∈ S)
    (hcut : ∀ L ∈ S, ∀ i, (wholeProperRows P hT i).val < L ↔ (wholeProperCols P hT i).val < L)
    (hmax : ∀ i, (wholeProperRows P hT i).val < S.max' hS) :
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows P hT) (wholeProperCols P hT)).det =
      ∏ t ∈ Finset.range (S.card - 1), properWindowDet P hT (cutEnum S hS t) (cutEnum S hS (t + 1)) := by
  refine det_physical_square_windows _ _ (cutEnum S hS) (cutEnum_monotone S hS)
    (fun t i => hcut _ (cutEnum_mem S hS t) i) (S.card - 1) (cutEnum_zero S hS h0) ?_
  intro i
  rw [cutEnum_last]
  exact hmax i

end SkewRestorationBash
