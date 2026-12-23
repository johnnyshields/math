/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCentralWindow

/-!
# The proper determinant of the mate as heads times central boards

With all grid cuts, the proper determinant is the product of the `M + 1` head windows and the
`M` central windows, and each central window is the determinant of a central reading board.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField letterOf)

/-- The determinant of the window `[a, b)` of the proper physical square of a profile. -/
noncomputable def properWindowDet {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b : ℕ) : CohField :=
  blockDet (Matrix.of fun i j : Fin r =>
      letterOf physicalLetters (((wholeProperRows P hT i).val : ℤ) -
        ((wholeProperCols P hT j).val : ℤ)))
    (fun i => a ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < b)

theorem prod_range_even_odd {K : Type*} [CommMonoid K] (f : ℕ → K) (M : ℕ) :
    ∏ t ∈ Finset.range (2 * M + 1), f t =
      (∏ k ∈ Finset.range M, f (2 * k + 1)) * ∏ k ∈ Finset.range (M + 1), f (2 * k) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ (fun k => f (2 * k + 1)),
      Finset.prod_range_succ (fun k => f (2 * k)) (M + 1)]
    rw [show 2 * M + 1 + 1 = 2 * (M + 1) by ring]
    ac_rfl

/-- The proper determinant of the mate is the product of its `M + 1` head windows and its `M`
central windows. -/
theorem det_proper_heads_central {H : Diagram} {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (cH : OrdinaryRibbonGridCuts H M p w₀) :
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows (cellProfile H).2 hT)
        (wholeProperCols (cellProfile H).2 hT)).det =
      (∏ k ∈ Finset.range M, properWindowDet (cellProfile H).2 hT (headCutSeq p w₀ (2 * k + 1))
          (headCutSeq p w₀ (2 * k + 1 + 1))) *
        ∏ k ∈ Finset.range (M + 1), properWindowDet (cellProfile H).2 hT (headCutSeq p w₀ (2 * k))
          (headCutSeq p w₀ (2 * k + 1)) := by
  rw [det_proper_windows_of_gridCuts hT hN hw cH]
  exact prod_range_even_odd (fun t => properWindowDet (cellProfile H).2 hT (headCutSeq p w₀ t)
    (headCutSeq p w₀ (t + 1))) M

/-- Each central window of the mate is the determinant of a central reading board. -/
theorem properWindowDet_central {H : Diagram} {n M p w₀ d k : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (cH : OrdinaryRibbonGridCuts H M p w₀) (hp : w₀ + 1 + (d + 1) = p)
    {hA : k * p + (w₀ + 1) + (d + 1) ≤ n + 1} (B : CentralReadingBoard hT hA) :
    properWindowDet (cellProfile H).2 hT (headCutSeq p w₀ (2 * k + 1))
      (headCutSeq p w₀ (2 * k + 1 + 1)) = B.board.det := by
  have h1 : headCutSeq p w₀ (2 * k + 1) = k * p + (w₀ + 1) := by
    rw [headCutSeq_odd]; ring
  have h2 : headCutSeq p w₀ (2 * k + 1 + 1) = k * p + (w₀ + 1) + (d + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, headCutSeq_even]
    have : (k + 1) * p = k * p + p := by ring
    omega
  have hcw := window_balanced_of_cuts (a := headCutSeq p w₀ (2 * k + 1))
    (b := headCutSeq p w₀ (2 * k + 1 + 1))
    (row := fun i => (wholeProperRows (cellProfile H).2 hT i).val)
    (col := fun i => (wholeProperCols (cellProfile H).2 hT i).val)
    (fun i => properFlags_headCut hT hN hw cH _ i) (fun i => properFlags_headCut hT hN hw cH _ i)
  rw [h1, h2] at hcw
  unfold properWindowDet
  rw [h1, h2]
  exact central_window_det_eq_board B hcw

/-- With every central board of determinant `c`, the proper determinant is the head windows times
`c ^ M`. -/
theorem det_proper_heads_pow {H : Diagram} {n M p w₀ d : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (cH : OrdinaryRibbonGridCuts H M p w₀) (hp : w₀ + 1 + (d + 1) = p) (c : CohField)
    (hB : ∀ k, k < M → ∃ (hA : k * p + (w₀ + 1) + (d + 1) ≤ n + 1)
      (B : CentralReadingBoard hT hA), B.board.det = c) :
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows (cellProfile H).2 hT)
        (wholeProperCols (cellProfile H).2 hT)).det =
      c ^ M * ∏ k ∈ Finset.range (M + 1), properWindowDet (cellProfile H).2 hT
        (headCutSeq p w₀ (2 * k)) (headCutSeq p w₀ (2 * k + 1)) := by
  rw [det_proper_heads_central hT hN hw cH]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => c) (fun k hk => by
    obtain ⟨hA, B, hB'⟩ := hB k (Finset.mem_range.mp hk)
    rw [properWindowDet_central hT hN hw cH hp B, hB']), Finset.prod_const, Finset.card_range]

end SkewRestorationBash
