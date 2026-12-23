/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailColumnReplace
import SkewRestorationBash.Exit.OneTailEmbeddedEntry
import SkewRestorationBash.Exit.RibbonLiveWindowNative

/-!
# The gauge column of the initial window is the creation column of its board

The first window of a whole reading is a prefix, so the whole's creation column restricted to it
has value one at position zero, is supported on the window's column flags and position zero, and
is killed by the raw on every row flag of the window.  By uniqueness it is the creation column of
the window board.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {n r : ℕ}

/-- The raw submatrix of a prefix window agrees with the whole raw on a prefix vector. -/
theorem window_mulVec_eq_whole {w : ℕ} (hw : w + 1 ≤ n + 1) (gfull : Fin (n + 1) → CohField)
    (a : Fin (w + 1)) :
    (physicalRawMatrix (w + 1) *ᵥ fun x : Fin (w + 1) => gfull (Fin.castLE hw x)) a =
      (physicalRawMatrix (n + 1) *ᵥ gfull) (Fin.castLE hw a) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_over_flags (⟨Fin.castLE hw, Fin.castLE_injective hw⟩ : Fin (w + 1) ↪ Fin (n + 1))
    (fun b => physicalRawMatrix (n + 1) (Fin.castLE hw a) b * gfull b)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [physical_raw_matrix_apply]
    rfl
  · intro b hb
    have hb' : ¬ b.val < w + 1 := fun h => hb ⟨⟨b.val, h⟩, Fin.ext rfl⟩
    have hneg : ((Fin.castLE hw a).val : ℤ) - (b.val : ℤ) < 0 := by
      have := a.isLt
      simp only [Fin.coe_castLE]
      omega
    rw [physical_raw_matrix_apply, SkewCoframeRigidity.Coframe.letterOf_of_neg _ hneg, zero_mul]

/-- **The gauge column of the initial window is the creation column of its board.** -/
theorem pin0_creation_column (P : Profile r) (hN : P.xi 0 = ((n + 1 : ℕ) : ℤ)) {w : ℕ}
    (ht : 0 + (w + 1) ≤ n + 1) (s1 : Finset (Fin r)) (r1 c1 : ↥s1 ↪ Fin (w + 1))
    (V1 : Matrix ↥s1 ↥s1 CohField)
    (hVA : V1 * (physicalRawMatrix (w + 1)).submatrix r1 c1 = 1)
    (hC : ∀ x, x ∈ Set.range c1 ↔ strideWindow ht x ∈ Set.range (wholeProperCols P hN))
    (hrv : ∀ i : ↥s1, 0 + (r1 i).val = (wholeProperRows P hN i.val).val) :
    Shields.toeplitzLower (wholeCreationCoefficients P hN) (w + 1) *ᵥ Pi.single 0 1 =
      fun a => (Pi.single 0 1 : Fin (w + 1) → CohField) a +
        (embeddedNegativeInverse r1 c1 V1 *ᵥ
          (physicalRawMatrix (w + 1) *ᵥ (Pi.single 0 1 : Fin (w + 1) → CohField))) a := by
  classical
  have hw : w + 1 ≤ n + 1 := by omega
  let rows := wholeProperRows P hN
  let cols := wholeProperCols P hN
  let Bm := wholeProperInverse P
  let Wh := embeddedNegativeInverse rows cols Bm
  let Hf := physicalRawMatrix (n + 1)
  let gfull : Fin (n + 1) → CohField := creationColumn Wh Hf (Pi.single 0 1)
  have hg : wholeCreationCoefficients P hN = columnCoefficients gfull := rfl
  let y : Fin (w + 1) → CohField := fun x => gfull (Fin.castLE hw x)
  have hy : ∀ x : Fin (w + 1), wholeCreationCoefficients P hN x.val = y x := by
    intro x
    rw [hg]
    simp only [columnCoefficients, dif_pos (show x.val < n + 1 by omega), y]
    rfl
  have hL : Shields.toeplitzLower (wholeCreationCoefficients P hN) (w + 1) *ᵥ Pi.single 0 1 = y := by
    rw [toeplitz_lower_mulVec_first]
    funext x
    exact hy x
  rw [hL]
  have hz : ∀ j, c1 j ≠ 0 := by
    intro j hj
    have hmem : c1 j ∈ Set.range c1 := ⟨j, rfl⟩
    rw [hC] at hmem
    rw [hj] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine whole_proper_cols_ne_zero P hN i (Fin.ext ?_)
    have := congrArg Fin.val hi
    rw [this]
    simp [strideWindow]
  have hAB1 := whole_proper_inverse_laws P hN
  have hret := creation_column_on_retained_rows rows cols Hf Bm (Pi.single 0 1) hAB1.1
  refine creation_column_unique (physicalRawMatrix (w + 1)) r1 c1 0 hz V1 hVA y ?_ ?_ ?_
  · have h0 := embedded_creation_coefficient_zero rows cols Bm (whole_proper_cols_ne_zero P hN)
    have := hy 0
    simp only [Fin.val_zero] at this
    rw [← this]
    exact h0
  · intro a ha haz
    have hnot : Fin.castLE hw a ∉ Set.range cols := by
      intro hm
      apply ha
      rw [hC]
      have : strideWindow ht a = Fin.castLE hw a := Fin.ext (by simp [strideWindow])
      rw [this]; exact hm
    have hne : a.val ≠ 0 := fun h => haz (Fin.ext h)
    change gfull (Fin.castLE hw a) = 0
    simp only [gfull, creationColumn, Pi.add_apply]
    have e0 : (Pi.single 0 1 : Fin (n + 1) → CohField) (Fin.castLE hw a) = 0 := by
      simp [Pi.single_apply, Fin.ext_iff, hne]
    rw [e0, zero_add]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [show Wh (Fin.castLE hw a) b = 0 from
      embeddedNegativeInverse_apply_of_notMem_cols rows cols Bm hnot b, zero_mul]
  · intro i
    rw [show (physicalRawMatrix (w + 1) *ᵥ y) (r1 i) =
        (Hf *ᵥ gfull) (Fin.castLE hw (r1 i)) from window_mulVec_eq_whole hw gfull (r1 i)]
    have hpos : Fin.castLE hw (r1 i) = rows i.val := Fin.ext (by
      have := hrv i
      simpa using this)
    rw [hpos]
    exact congrFun hret i.val

end SkewRestorationBash
