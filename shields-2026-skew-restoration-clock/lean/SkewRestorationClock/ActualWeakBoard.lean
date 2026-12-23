/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryZeroGap
import SkewRestorationClock.UpperRecognition

/-!
# Reindexing an actual weak board

The two independent inclusions preserve their full flag sets and their
embedded negative inverse. No assumptions are made about the form of the
ambient raw matrix.
-/

open scoped Matrix

namespace SkewRestorationClock

noncomputable section

private def flagFinsetEquiv {I ι : Type*} [Fintype I] (e : I ↪ ι) :
    I ≃ ↥(Finset.univ.map e) :=
  Equiv.ofBijective (fun i => ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) (by
    refine ⟨?_, ?_⟩
    · intro i j h
      exact e.injective (congrArg Subtype.val h)
    · intro j
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp j.property
      exact ⟨i, Subtype.ext hi⟩)

private theorem flag_finset_equiv_value {I ι : Type*} [Fintype I] (e : I ↪ ι)
    (i : ↥(Finset.univ.map e)) : e ((flagFinsetEquiv e).symm i) = i.val :=
  congrArg Subtype.val ((flagFinsetEquiv e).apply_symm_apply i)

/-- Reindex the complete retained square of the actual ambient matrix into
its row and column finsets. Both inverse laws remain on that same square. -/
def gapBoardOfFlags {I J K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field K] {d : ℕ}
    (H : Matrix (Fin d) (Fin d) K) (rows : I ↪ Fin d) (cols : J ↪ Fin d) (B : Matrix J I K)
    (hAB : H.submatrix rows cols * B = 1) (hBA : B * H.submatrix rows cols = 1) :
    OrdinaryGapBoard H := by
  let r := Finset.univ.map rows
  let c := Finset.univ.map cols
  let eR : I ≃ ↥r := flagFinsetEquiv rows
  let eC : J ≃ ↥c := flagFinsetEquiv cols
  let A := H.submatrix rows cols
  have hA : H.submatrix (Subtype.val : ↥r → Fin d) (Subtype.val : ↥c → Fin d) =
      A.submatrix eR.symm eC.symm := by
    apply Matrix.ext
    intro i j
    change H i.val j.val = H (rows (eR.symm i)) (cols (eC.symm j))
    rw [flag_finset_equiv_value rows i, flag_finset_equiv_value cols j]
  refine
    { rows := r
      cols := c
      inverse := B.submatrix eC.symm eR.symm
      raw_mul_inverse := ?_
      inverse_mul_raw := ?_ }
  · change H.submatrix (Subtype.val : ↥r → Fin d) (Subtype.val : ↥c → Fin d) *
      B.submatrix eC.symm eR.symm = 1
    have h : A * B = 1 := hAB
    rw [hA, Matrix.submatrix_mul_equiv A B eR.symm eC.symm eR.symm, h,
      Matrix.submatrix_one_equiv]
  · change B.submatrix eC.symm eR.symm *
      H.submatrix (Subtype.val : ↥r → Fin d) (Subtype.val : ↥c → Fin d) = 1
    have h : B * A = 1 := hBA
    rw [hA, Matrix.submatrix_mul_equiv B A eC.symm eR.symm eC.symm, h,
      Matrix.submatrix_one_equiv]

/-- The reindexed weak board preserves the complete original ambient inverse. -/
theorem gap_board_of_flags_inverse {I J K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field K] {d : ℕ}
    (H : Matrix (Fin d) (Fin d) K) (rows : I ↪ Fin d) (cols : J ↪ Fin d) (B : Matrix J I K)
    (hAB : H.submatrix rows cols * B = 1) (hBA : B * H.submatrix rows cols = 1) :
    (gapBoardOfFlags H rows cols B hAB hBA).physicalInverse =
      embeddedNegativeInverse rows cols B := by
  let W := gapBoardOfFlags H rows cols B hAB hBA
  change W.physicalInverse = embeddedNegativeInverse rows cols B
  apply embedded_inverse_eq_of_flag_ranges (Function.Embedding.subtype (· ∈ W.rows))
    (Function.Embedding.subtype (· ∈ W.cols)) rows cols H W.inverse B W.inverse_mul_raw hAB
  · ext z
    calc
      _ ↔ z ∈ W.rows := ⟨fun ⟨j, hj⟩ => hj ▸ j.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
      _ ↔ _ := by
        change z ∈ Finset.univ.map rows ↔ z ∈ Set.range rows
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
  · ext z
    calc
      _ ↔ z ∈ W.cols := ⟨fun ⟨j, hj⟩ => hj ▸ j.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
      _ ↔ _ := by
        change z ∈ Finset.univ.map cols ↔ z ∈ Set.range cols
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]

end

end SkewRestorationClock
