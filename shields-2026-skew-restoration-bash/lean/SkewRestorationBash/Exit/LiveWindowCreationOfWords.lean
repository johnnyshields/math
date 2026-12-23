/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SourceLiveWindowCreation

/-!
# A live window carrying the words of a connected mark, and its candidate zero board

For any diagram `D`, a window at `t₁ ≥ 1` of length `w + 1` between two square cuts that carries the
words of a connected mark `Wm` of span `w`, and whose initial window carries those words with the
row slot `s'` deleted, is the normalized inverse of a live board with slots `(s', 0)`.  The deleted
entry is nonzero, and the candidate zero board (the minor) differs from the live window by the
rank-one matrix of `zero_minus_live_e0`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

theorem live_window_creation_of_words {D Wm : Diagram} (hD : IsConnectedSkew D)
    (hWm : IsConnectedSkew Wm) {n w t₁ s' : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1 : 1 ≤ t₁)
    (ht₁ : t₁ + (w + 1) ≤ n + 1) (hl : HasPhysicalSquareCutBefore D t₁)
    (hr : HasPhysicalSquareCutBefore D (t₁ + (w + 1))) (hspan : span Wm = w)
    (hwords : ∀ k : ℕ, k ≤ w → Xw D ((t₁ + k : ℕ) : ℤ) = Xw Wm (k : ℤ) ∧
      Yw D ((t₁ + k : ℕ) : ℤ) = Yw Wm (k : ℤ))
    (hs'X : Xw Wm (s' : ℤ) = 1) (hsw : s' ≤ w)
    (hX0 : ∀ x : ℕ, x < w + 1 → Xw D (x : ℤ) =
      Xw D ((t₁ + x : ℕ) : ℤ) - (if x = s' then 1 else 0))
    (hY0 : ∀ x : ℕ, x < w + 1 → Yw D (x : ℤ) = Yw D ((t₁ + x : ℕ) : ℤ)) :
    ∃ (hg : wholeCreationCoefficients (cellProfile D).2 hTop 0 = 1)
      (S : Finset (Fin (cellProfile D).1))
      (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot : ↥S),
      (r t).val = s' ∧ (c bot).val = 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
      (emptyRibbonPhysicalQ D hTop).submatrix (strideWindow ht₁) (strideWindow ht₁) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        (emptyRibbonPhysicalQ D hTop).submatrix (strideWindow ht₁) (strideWindow ht₁) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        ((1 : CohField) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun m => wholeCreationCoefficients (cellProfile D).2 hTop m)
            (w + 1))) := by
  obtain ⟨hg, S, r, c, V, iAB, iBA, hR, hC, hQ, -, -⟩ :=
    link_window_data' D hTop (t := t₁) (d := w + 1) ht₁ hl hr
  have rowIff : ∀ x : Fin (w + 1), strideWindow ht₁ x ∈
      Set.range (wholeProperRows (cellProfile D).2 hTop) ↔ Xw D ((t₁ + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_row_mem_iff_Xw D hD hTop (p := t₁ + x.val) (by omega)
      (by have := x.isLt; omega) (by have := x.isLt; omega)
  have colIff : ∀ x : Fin (w + 1), strideWindow ht₁ x ∈
      Set.range (wholeProperCols (cellProfile D).2 hTop) ↔ Yw D ((t₁ + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_col_mem_iff_Yw D hD hTop (p := t₁ + x.val) (by omega)
      (by have := x.isLt; omega) (by have := x.isLt; omega)
  have hXa : Xw D ((t₁ + s' : ℕ) : ℤ) = 1 := by
    rw [(hwords s' (by omega)).1]; exact hs'X
  have hYb : Yw D ((t₁ + 0 : ℕ) : ℤ) = 1 := by
    rw [(hwords 0 (by omega)).2]; simp [Yw_zero]
  obtain ⟨t, ht⟩ := (hR ⟨s', by omega⟩).mpr ((rowIff ⟨s', by omega⟩).mpr hXa)
  obtain ⟨bot, hbot⟩ := (hC ⟨0, by omega⟩).mpr ((colIff ⟨0, by omega⟩).mpr hYb)
  have htv : (r t).val = s' := by rw [ht]
  have hbv : (c bot).val = 0 := by rw [hbot]
  have hne : V bot t ≠ 0 :=
    live_corner_ne_zero_of_mark hD hWm hTop h1 ht₁ r c V iAB hR hC hwords hspan t bot htv hbv
      hs'X hsw
  have hcreate := window_creation_column D hD hTop (t₁ := t₁) (w := w) h1 ht₁ r c V iAB hR hC
    t bot htv hbv hne hX0 hY0
  have huh : (fun b => ∑ j, if c j = b then V j t / V bot t else 0) =
      fun x : Fin (w + 1) => (1 : CohField) * wholeCreationCoefficients (cellProfile D).2 hTop x.val :=
    hcreate.symm.trans (funext fun x => (one_mul _).symm)
  refine ⟨hg, S, r, c, V, t, bot, htv, hbv, hne, iAB, iBA, hQ, ?_⟩
  rw [hQ]
  exact zero_minus_live_e0 (fun m => wholeCreationCoefficients (cellProfile D).2 hTop m) hg r c V
    bot t hne 1 huh

end SkewRestorationBash
