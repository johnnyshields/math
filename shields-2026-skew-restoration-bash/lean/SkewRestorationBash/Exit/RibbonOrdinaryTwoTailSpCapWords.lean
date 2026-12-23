/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCapBoard
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords

/-!
# The flags of the cap board are its closed words

The cap board of an original read keeps the positive row and column steps of the first window:
position zero is never a flag of the proper board, and a positive position is one exactly when
the closed word has a step there.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The cap board has the positive closed words of the first window as its flags. -/
theorem tts_cap_board_words {H : Diagram} (hH : IsConnectedSkew H) {N M p w : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (hM : 0 < M) (cH : OrdinaryRibbonGridCuts H M p w) :
    ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hT 0 = 1)
      (C : OrdinaryGapBoard (physicalRawMatrix (w + 1))),
      (∀ x : Fin (w + 1), (x ∈ C.rows ↔ 1 ≤ x.val ∧ Xw H x.val = 1) ∧
        (x ∈ C.cols ↔ 1 ≤ x.val ∧ Yw H x.val = 1)) ∧
      (∃ h0 : 0 + (w + 1) ≤ N + 1,
        (emptyRibbonPhysicalQ H hT).submatrix (strideWindow h0) (strideWindow h0) =
          normalizedInverse (toeplitzGaugeUnit (w + 1) hg) C.physicalInverse) ∧
      (toeplitzGaugeUnit (w + 1) hg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
          Pi.single 0 1 =
        creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) := by
  obtain ⟨hg, C, h0, hfl, hQ, hcr⟩ := tts_cap_board hT hN hw hM cH
  refine ⟨hg, C, fun x => ?_, ⟨h0, hQ⟩, hcr⟩
  have hx := x.isLt
  by_cases h : x.val = 0
  · have hx0 : strideWindow h0 x = 0 := Fin.ext (by simp [strideWindow, h])
    constructor
    · rw [(hfl x).1, hx0]
      constructor
      · rintro ⟨i, hi⟩
        exact absurd hi (whole_proper_rows_ne_zero _ hT i)
      · intro h1; omega
    · rw [(hfl x).2, hx0]
      constructor
      · rintro ⟨i, hi⟩
        exact absurd hi (whole_proper_cols_ne_zero _ hT i)
      · intro h1; omega
  · have h1 : 1 ≤ x.val := by omega
    have hn : x.val < N + 1 := by
      have : 1 * p ≤ M * p := Nat.mul_le_mul_right p hM
      omega
    have hs : strideWindow h0 x = ⟨x.val, hn⟩ := Fin.ext (by simp [strideWindow])
    constructor
    · rw [(hfl x).1, hs, proper_row_mem_iff_Xw H hH hT h1 (by omega) hn]
      exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
    · rw [(hfl x).2, hs, proper_col_mem_iff_Yw H hH hT h1 (by omega) hn]
      exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩

end SkewRestorationBash
