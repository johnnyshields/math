/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CornerBoardPoly
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMinorBoard
import SkewRestorationBash.Exit.RibbonOrdinaryAsymEmbedRange

/-!
# The minor of a live board with zero corner is a polynomial matrix in the top raw

The minor of a live board that deletes the slot at column `0` has no column at `0`, so its
normalized inverse is regular at the pole.  The minor's two index types are identified by an
equivalence of the equal-cardinality subtypes, and the embedded inverse does not change.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

theorem minor_normalized_poly_corner {ω : MarkedInner} {N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hlt : ω.width < N + 1)
    (hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    {s : Type} [Fintype s] [DecidableEq s] (r c : s ↪ Fin (ω.width + 1))
    (V : Matrix s s CohField)
    (iAB : (physicalRawMatrix (ω.width + 1)).submatrix r c * V = 1)
    (iBA : V * (physicalRawMatrix (ω.width + 1)).submatrix r c = 1)
    (t bot : s) (hne : V bot t ≠ 0)
    (hz : ∀ (top : {i // i ≠ t}) (bt : {k // k ≠ bot}),
      (rowsWithout r t) top = Fin.last ω.width → (colsWithout c bot) bt = 0 →
        minorInverse V t bot bt top = 0) :
    ∃ Zp : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width)[X],
      normalizedInverse (toeplitzGaugeUnit (ω.width + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot)
            (minorInverse V t bot)) =
        Zp.map (noTailTopEval ω.width) := by
  classical
  let e : {k // k ≠ bot} ≃ {i // i ≠ t} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl])
  let r2 : {i // i ≠ t} ↪ Fin (ω.width + 1) := rowsWithout r t
  let c2 : {i // i ≠ t} ↪ Fin (ω.width + 1) := e.symm.toEmbedding.trans (colsWithout c bot)
  let V2 : Matrix {i // i ≠ t} {i // i ≠ t} CohField := (minorInverse V t bot).submatrix e.symm id
  have hmin := (inverse_minor_eq_schur ((physicalRawMatrix (ω.width + 1)).submatrix r c) V iAB iBA
    t bot hne).1
  have hA2 : (physicalRawMatrix (ω.width + 1)).submatrix r2 c2 * V2 = 1 := by
    have h := Matrix.submatrix_mul_equiv
      ((physicalRawMatrix (ω.width + 1)).submatrix r2 (colsWithout c bot))
      (minorInverse V t bot) id e.symm id
    have h2 : (physicalRawMatrix (ω.width + 1)).submatrix r2 c2 =
        ((physicalRawMatrix (ω.width + 1)).submatrix r2 (colsWithout c bot)).submatrix id e.symm :=
      rfl
    rw [h2]
    refine h.trans ?_
    change (minorOf ((physicalRawMatrix (ω.width + 1)).submatrix r c) t bot *
      minorInverse V t bot).submatrix id id = 1
    rw [hmin]; rfl
  have hA2' : V2 * (physicalRawMatrix (ω.width + 1)).submatrix r2 c2 = 1 :=
    mul_eq_one_comm.mp hA2
  have hrange_r : Set.range (rowsWithout r t) = Set.range r2 := rfl
  have hrange_c : Set.range (colsWithout c bot) = Set.range c2 := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨e k, by simp [c2]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
  have hemb : embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot)
      (minorInverse V t bot) = embeddedNegativeInverse r2 c2 V2 :=
    embedded_eq_of_range (physicalRawMatrix (ω.width + 1)) (rowsWithout r t) (colsWithout c bot)
      (minorInverse V t bot) r2 c2 V2 hrange_r hrange_c
      (by exact hmin) hA2'
  have hz2 : ∀ top bot', r2 top = Fin.last ω.width → c2 bot' = 0 → V2 bot' top = 0 := by
    intro top bot' htop hbot'
    exact hz top (e.symm bot') htop hbot'
  obtain ⟨Zp, hZp⟩ := normalized_board_poly_of_corner_zero (ω := ω) hw hlt hTop hg hcap r2 c2 V2
    hA2 hz2
  rw [hemb]
  exact ⟨Zp, hZp⟩

end SkewRestorationBash
