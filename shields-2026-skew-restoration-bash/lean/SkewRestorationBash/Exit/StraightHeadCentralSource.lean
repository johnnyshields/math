/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCentralDet

/-!
# The paired central determinants of the mate equal those of its source

For the pure-cell source `F`, a coequal `H`, and the central reading boards at one interval of the
two diagrams and of their half-turns, the product of the two board determinants of `H` equals that
of `F` (`a27central:determinant`, without any central-return hypothesis).  The proof is the first-order
trace identity from `original_head_diagonal_pair`, Jacobi's formula, and the unique least-weight
monomial.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField CohRing)
open SkewCoframeRigidity.FixedCap (letterDeriv letterDeriv_mul)

/-- The paired inverse identity with four independent gauges has the same trace against any
Toeplitz matrix. -/
theorem central_pair_trace_conservation4 {d : ℕ}
    (A₁ A₂ B₁ B₂ : OrdinaryGapBoard (physicalRawMatrix (d + 1)))
    (g₁ g₂ g₃ g₄ : (PowerSeries CohField)ˣ) (a : PowerSeries CohField)
    (hPair : normalizedInverse (capSeriesGauge d g₁) A₁.physicalInverse +
        normalizedInverse (capSeriesGauge d g₂) A₂.physicalInverse =
      normalizedInverse (capSeriesGauge d g₃) B₁.physicalInverse +
        normalizedInverse (capSeriesGauge d g₄) B₂.physicalInverse) :
    Matrix.trace (A₁.physicalInverse * powerSeriesToeplitz d a) +
        Matrix.trace (A₂.physicalInverse * powerSeriesToeplitz d a) =
      Matrix.trace (B₁.physicalInverse * powerSeriesToeplitz d a) +
        Matrix.trace (B₂.physicalInverse * powerSeriesToeplitz d a) := by
  have h := congrArg (fun X => Matrix.trace (X * powerSeriesToeplitz d a)) hPair
  simp only [Matrix.add_mul, Matrix.trace_add, trace_normalizedInverse_toeplitz] at h
  exact h

theorem central_linear_trace_source {η : MarkedInner} (hη : η.IsLegal)
    {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) {n d j : ℕ}
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (Fj : CentralReadingBoard hFT hA) (Fj' : CentralReadingBoard hFrT hA)
    (Hj : CentralReadingBoard hHT hA) (Hj' : CentralReadingBoard hHrT hA)
    (a : PowerSeries CohField) :
    Matrix.trace (Hj.board.physicalInverse * powerSeriesToeplitz d a) +
        Matrix.trace (Hj'.board.physicalInverse * powerSeriesToeplitz d a) =
      Matrix.trace (Fj.board.physicalInverse * powerSeriesToeplitz d a) +
        Matrix.trace (Fj'.board.physicalInverse * powerSeriesToeplitz d a) := by
  have hF := hη.isConnectedSkew_compose hC
  have hpair := original_head_diagonal_pair hF hH hwhole hA hFT hFrT hHT hHrT
  have e1 := CentralReadingBoard.diagonal_series_gauge hHT hA Hj
  have e2 := CentralReadingBoard.diagonal_series_gauge hHrT hA Hj'
  have e3 := CentralReadingBoard.diagonal_series_gauge hFT hA Fj
  have e4 := CentralReadingBoard.diagonal_series_gauge hFrT hA Fj'
  dsimp only at hpair e1 e2 e3 e4
  rw [e1, e2, e3, e4] at hpair
  exact central_pair_trace_conservation4 _ _ _ _ _ _ _ _ a hpair

open SkewGluing in
/-- The product of the determinants of the two paired central boards of the mate is that of its
source at every central interval. -/
theorem original_central_pair_det_eq_source {η : MarkedInner} (hη : η.IsLegal)
    {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) {n d j : ℕ}
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (Fj : CentralReadingBoard hFT hA) (Fj' : CentralReadingBoard hFrT hA)
    (Hj : CentralReadingBoard hHT hA) (Hj' : CentralReadingBoard hHrT hA) :
    Hj.board.det * Hj'.board.det = Fj.board.det * Fj'.board.det := by
  have htr : ∀ t : ℕ, Matrix.trace (Hj.board.physicalInverse * physicalShift (d + 1) t) +
      Matrix.trace (Hj'.board.physicalInverse * physicalShift (d + 1) t) =
      Matrix.trace (Fj.board.physicalInverse * physicalShift (d + 1) t) +
        Matrix.trace (Fj'.board.physicalInverse * physicalShift (d + 1) t) := by
    intro t
    have h := central_linear_trace_source hη hC hH hwhole hp hA hFT hFrT hHT hHrT
      Fj Fj' Hj Hj' (PowerSeries.X ^ t)
    rw [← strideShift_eq_toeplitz, ← physicalShift_eq_strideShift] at h
    exact h
  have key : Hj.board.polyDet * Hj'.board.polyDet = Fj.board.polyDet * Fj'.board.polyDet := by
    apply products_eq_of_log_derivs _ _ _ _ (Hj.board.hasUnitMin Hj.board.feasible)
      (Hj'.board.hasUnitMin Hj'.board.feasible) (Fj.board.hasUnitMin Fj.board.feasible)
      (Fj'.board.hasUnitMin Fj'.board.feasible)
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
      rw [Hj.board.physEval_polyDet, Hj'.board.physEval_polyDet, Fj.board.physEval_polyDet,
        Fj'.board.physEval_polyDet, Hj.board.letterDeriv_det_mul Hj'.board htpos,
        Fj.board.letterDeriv_det_mul Fj'.board htpos, htr t]
      ring
  have := congrArg physEval key
  rwa [map_mul, map_mul, Hj.board.physEval_polyDet, Hj'.board.physEval_polyDet,
    Fj.board.physEval_polyDet, Fj'.board.physEval_polyDet] at this

end SkewRestorationBash
