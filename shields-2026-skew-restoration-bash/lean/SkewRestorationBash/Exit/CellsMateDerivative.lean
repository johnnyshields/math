/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsMateVanishing
import SkewRestorationBash.Exit.CellsGridLabel

/-!
# The single-derivative block of the mate's whole inverse

Differentiating the mate's embedded negative inverse in the raw `h_{s' p + a}` and reading the
block of the head board at grid `s'` gives the product of the diagonal block at that grid, the
restricted shift pattern, and the inverse's entries into the first block.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The single-derivative block of the mate: at the head board of grid `s'`, the derivative of the
embedded negative inverse in `h_{s'p+a}` only sees the diagonal block at `s'` and the first block. -/
theorem cells_mate_single_derivative {H : Diagram} {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (cH : OrdinaryRibbonGridCuts H M p w₀) (s' a : ℕ) (hu : 0 < s' * p + a)
    (x y : Fin (n + 1)) (hx : gridLabel p w₀ x.val = 2 * s') :
    let P := embeddedNegativeInverse (wholeProperRows (cellProfile H).2 hT)
      (wholeProperCols (cellProfile H).2 hT) (wholeProperInverse (cellProfile H).2)
    matrixDerivative (rawLetterDerivation (s' * p + a)) P x y =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) => gridLabel p w₀ z.val = 2 * s'),
        ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) => gridLabel p w₀ w.val = 0),
          P x z * matrixDerivative (rawLetterDerivation (s' * p + a)) (physicalRawMatrix (n + 1)) z w *
            P w y := by
  intro P
  have hp : 0 < p := by omega
  obtain ⟨h1, h2⟩ := whole_proper_inverse_laws (cellProfile H).2 hT
  have hder := embedded_negative_inverse_derivative (rawLetterDerivation (s' * p + a))
    (wholeProperRows (cellProfile H).2 hT) (wholeProperCols (cellProfile H).2 hT)
    (physicalRawMatrix (n + 1)) (wholeProperInverse (cellProfile H).2) h1 h2
  have hP := cells_mate_inverse_vanishes hT hN hw cH
  rw [hder]
  exact block_sandwich_single (fun z : Fin (n + 1) => gridLabel p w₀ z.val) P _ (2 * s')
    (fun x z hlt => hP x z hlt)
    (fun z w hne => by
      have hl := physical_derivative_label hp w₀ (N := n + 1) s' a hu z w hne
      exact ⟨by omega, fun hz => by omega⟩) x y hx

/-- The initial coframe of the mate: the creation coefficients `g_k`, `k ≤ w₀`, of the whole
embedded solve involve only the first block of the inverse.  With `P` the mate's embedded negative
inverse, `g_k = [k = 0] + Σ_{z in block 0} P_{k z} h_z`, so on the first block the column
`g = e₀ + P h` is read from `P` restricted to block `0`, as in the paper's
`G = M_g`. -/
theorem cells_mate_coframe_block0 {H : Diagram} {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (cH : OrdinaryRibbonGridCuts H M p w₀) (k : ℕ) (hk : k ≤ w₀) (hkn : k < n + 1) :
    wholeCreationCoefficients (cellProfile H).2 hT k =
      (if k = 0 then 1 else 0) +
        ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) => gridLabel p w₀ z.val = 0),
          embeddedNegativeInverse (wholeProperRows (cellProfile H).2 hT)
            (wholeProperCols (cellProfile H).2 hT) (wholeProperInverse (cellProfile H).2)
            ⟨k, hkn⟩ z * physicalRawMatrix (n + 1) z 0 := by
  have hp : 0 < p := by omega
  have hP := cells_mate_inverse_vanishes hT hN hw cH
  have hgl : gridLabel p w₀ k = 0 := by
    unfold gridLabel
    have h1 : k / p = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : k % p = k := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    simp [not_le.mpr (show k < w₀ + 1 by omega)]
  unfold wholeCreationCoefficients columnCoefficients creationColumn
  rw [dif_pos hkn]
  rw [Pi.add_apply]
  congr 1
  · by_cases h : k = 0
    · simp [Pi.single_apply, h]
    · have : (⟨k, hkn⟩ : Fin (n + 1)) ≠ 0 := fun hh => h (congrArg Fin.val hh)
      simp [Pi.single_apply, this, h]
  · rw [Matrix.mulVec, dotProduct, Finset.sum_filter_of_ne]
    · refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · intro z _ hne
      by_contra hz
      have hlt : gridLabel p w₀ (⟨k, hkn⟩ : Fin (n + 1)).val < gridLabel p w₀ z.val := by
        simp only [hgl]; omega
      exact hne (by rw [hP _ z hlt, zero_mul])

end SkewRestorationBash
