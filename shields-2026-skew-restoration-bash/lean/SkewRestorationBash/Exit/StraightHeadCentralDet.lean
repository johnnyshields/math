/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBoardDet
import SkewRestorationBash.Exit.StraightHeadCentralRank
import SkewRestorationBash.Exit.StraightHeadUnitMonomial

/-!
# The paired central determinants are conserved

For the pure-cell source `F`, a coequal `H`, and the actual central reading boards of `H` and of
its rotation at two central intervals, the product of the two board determinants is the same at
both intervals (`a27central:identities`, before the reflection identification and the native
boards at cell-central grids).  The proof applies the first-order trace identity of
`original_central_linear_trace`, Jacobi's formula for the board determinants
(`OrdinaryGapBoard.det_logderiv`), lifts to polynomials in the positive raws, and compares the
unique least-weight monomials.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField CohRing)
open SkewCoframeRigidity.FixedCap (letterDeriv letterDeriv_mul)

variable {n : ℕ}

/-- The polynomial determinant of a gap board. -/
noncomputable def OrdinaryGapBoard.polyDet (B : OrdinaryGapBoard (physicalRawMatrix n)) : CohRing :=
  (polyBoard (fun a => (B.rowEmb a).val) (fun b => (B.colEmb b).val)).det

theorem OrdinaryGapBoard.physEval_polyDet (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    physEval B.polyDet = B.det :=
  (physical_board_det_eq B.rowEmb B.colEmb).symm

theorem OrdinaryGapBoard.rowEmb_strictMono (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    StrictMono (fun a => (B.rowEmb a).val) := by
  intro a b hab
  exact B.rowIso.strictMono hab

theorem OrdinaryGapBoard.colEmb_strictMono (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    StrictMono (fun a => (B.colEmb a).val) := by
  intro a b hab
  exact B.colIso.strictMono hab

/-- The least-weight monomial structure of a board determinant, for a board whose sorted matching
is feasible. -/
theorem OrdinaryGapBoard.hasUnitMin (B : OrdinaryGapBoard (physicalRawMatrix n))
    (hfeas : ∀ i, (B.colEmb i).val ≤ (B.rowEmb i).val) :
    HasUnitMin B.polyDet (permMon (fun a => (B.rowEmb a).val) (fun b => (B.colEmb b).val) 1) :=
  det_polyBoard_hasUnitMin _ _ B.rowEmb_strictMono B.colEmb_strictMono hfeas

theorem OrdinaryGapBoard.polyDet_ne_zero (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    B.polyDet ≠ 0 := by
  intro h
  have := B.isUnit_det
  rw [← B.physEval_polyDet, h, map_zero] at this
  exact not_isUnit_zero this

/-- The sorted matching of an actual board is feasible: its determinant is nonzero. -/
theorem OrdinaryGapBoard.feasible (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    ∀ i, (B.colEmb i).val ≤ (B.rowEmb i).val :=
  sorted_feasible_of_det_ne_zero _ _ B.rowEmb_strictMono B.colEmb_strictMono B.polyDet_ne_zero

/-- The shift by `t` is the stride shift. -/
theorem physicalShift_eq_strideShift (m t : ℕ) :
    physicalShift m t = ordinaryStrideShift CohField m t := by
  ext i j
  rw [physical_shift_apply]
  rfl

/-- The logarithmic derivative of a product of two board determinants. -/
theorem OrdinaryGapBoard.letterDeriv_det_mul (B B' : OrdinaryGapBoard (physicalRawMatrix n))
    {t : ℕ} (ht : 0 < t) :
    letterDeriv t (B.det * B'.det) =
      -((B.det * B'.det) * (Matrix.trace (B.physicalInverse * physicalShift n t) +
        Matrix.trace (B'.physicalInverse * physicalShift n t))) := by
  rw [letterDeriv_mul]
  have h1 : letterDeriv t B.det = -(B.det * Matrix.trace (B.physicalInverse * physicalShift n t)) :=
    B.det_logderiv ht
  have h2 : letterDeriv t B'.det =
      -(B'.det * Matrix.trace (B'.physicalInverse * physicalShift n t)) := B'.det_logderiv ht
  rw [h1, h2]
  ring


open SkewGluing in
/-- The product of the determinants of the two paired central boards is the same at any two central
intervals. -/
theorem original_central_pair_det_eq {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) {n d j k : ℕ}
    (hj : j < span C) (hk : k < span C) (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hB : (k * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (Fj : CentralReadingBoard hFT hA) (Fk : CentralReadingBoard hFT hB)
    (Fj' : CentralReadingBoard hFrT hA) (Fk' : CentralReadingBoard hFrT hB)
    (Hj : CentralReadingBoard hHT hA) (Hk : CentralReadingBoard hHT hB)
    (Hj' : CentralReadingBoard hHrT hA) (Hk' : CentralReadingBoard hHrT hB) :
    Hj.board.det * Hj'.board.det = Hk.board.det * Hk'.board.det := by
  have htr : ∀ t : ℕ, Matrix.trace (Hj.board.physicalInverse * physicalShift (d + 1) t) +
      Matrix.trace (Hj'.board.physicalInverse * physicalShift (d + 1) t) =
      Matrix.trace (Hk.board.physicalInverse * physicalShift (d + 1) t) +
        Matrix.trace (Hk'.board.physicalInverse * physicalShift (d + 1) t) := by
    intro t
    have h := original_central_linear_trace hη hq hC hH hwhole hj hk hp hA hB hFT hFrT hHT hHrT
      Fj Fk Fj' Fk' Hj Hk Hj' Hk' (PowerSeries.X ^ t)
    rw [← strideShift_eq_toeplitz, ← physicalShift_eq_strideShift] at h
    exact h
  have key : Hj.board.polyDet * Hj'.board.polyDet = Hk.board.polyDet * Hk'.board.polyDet := by
    apply products_eq_of_log_derivs _ _ _ _ (Hj.board.hasUnitMin Hj.board.feasible)
      (Hj'.board.hasUnitMin Hj'.board.feasible) (Hk.board.hasUnitMin Hk.board.feasible)
      (Hk'.board.hasUnitMin Hk'.board.feasible)
    intro t
    by_cases ht : t = 0
    · subst ht
      have z : ∀ B : OrdinaryGapBoard (physicalRawMatrix (d + 1)),
          MvPolynomial.pderiv 0 B.polyDet = 0 := fun B => pderiv_zero_det_polyBoard _ _
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, z, z, z, z]
      ring
    · have htpos : 0 < t := Nat.pos_of_ne_zero ht
      apply physEval_injective
      have e : ∀ p : CohRing, physEval (MvPolynomial.pderiv t p) = letterDeriv t (physEval p) :=
        fun p => (letterDeriv_physEval t p).symm
      simp only [map_mul]
      rw [e, e]
      simp only [map_mul]
      rw [Hj.board.physEval_polyDet, Hj'.board.physEval_polyDet, Hk.board.physEval_polyDet,
        Hk'.board.physEval_polyDet, Hj.board.letterDeriv_det_mul Hj'.board htpos,
        Hk.board.letterDeriv_det_mul Hk'.board htpos, htr t]
      ring
  have := congrArg physEval key
  rwa [map_mul, map_mul, Hj.board.physEval_polyDet, Hj'.board.physEval_polyDet,
    Hk.board.physEval_polyDet, Hk'.board.physEval_polyDet] at this

end SkewRestorationBash

