/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadGaugeTrace
import SkewRestorationBash.CentralActualR4
import SkewRestorationBash.CentralPairedDiagonals

/-!
# Rank conservation for the paired central boards

For the pure-cell source `F` and a coequal `H`, the actual central boards of `H` and of its
rotation at two central intervals have the same total rank: the paired central identity of the
whole physical operators, read through the gauge-conjugated diagonal blocks, has the same trace
against the raw matrix at both intervals, and that trace is minus the total rank
(`a27central:identities`, the rank sum before reflection).
-/

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- Total retained rank of the two paired boards is the same at any two central intervals. -/
theorem original_central_rank_conservation {η : MarkedInner} (hη : η.IsLegal)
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
    Hj.board.rows.card + Hj'.board.rows.card = Hk.board.rows.card + Hk'.board.rows.card := by
  have hpair := original_pure_cell_paired_central_stationary hη hq hC hH hwhole hj hk hp hA hB
    hFT hFrT hHT hHrT Fj Fk Fj' Fk'
  have e1 := CentralReadingBoard.diagonal_series_gauge hHT hA Hj
  have e2 := CentralReadingBoard.diagonal_series_gauge hHrT hA Hj'
  have e3 := CentralReadingBoard.diagonal_series_gauge hHT hB Hk
  have e4 := CentralReadingBoard.diagonal_series_gauge hHrT hB Hk'
  dsimp only at hpair e1 e2 e3 e4
  rw [e1, e2, e3, e4] at hpair
  exact central_pair_rank_conservation _ _ _ _ _ _ hpair

/-- The linear traces against every Toeplitz matrix of the paired boards agree at two central
intervals; for the shift by `t` this is the first-order identity behind the equal logarithmic
derivatives of `a27central:identities`. -/
theorem original_central_linear_trace {η : MarkedInner} (hη : η.IsLegal)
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
    (Hj' : CentralReadingBoard hHrT hA) (Hk' : CentralReadingBoard hHrT hB)
    (a : PowerSeries CohField) :
    Matrix.trace (Hj.board.physicalInverse * powerSeriesToeplitz d a) +
        Matrix.trace (Hj'.board.physicalInverse * powerSeriesToeplitz d a) =
      Matrix.trace (Hk.board.physicalInverse * powerSeriesToeplitz d a) +
        Matrix.trace (Hk'.board.physicalInverse * powerSeriesToeplitz d a) := by
  have hpair := original_pure_cell_paired_central_stationary hη hq hC hH hwhole hj hk hp hA hB
    hFT hFrT hHT hHrT Fj Fk Fj' Fk'
  have e1 := CentralReadingBoard.diagonal_series_gauge hHT hA Hj
  have e2 := CentralReadingBoard.diagonal_series_gauge hHrT hA Hj'
  have e3 := CentralReadingBoard.diagonal_series_gauge hHT hB Hk
  have e4 := CentralReadingBoard.diagonal_series_gauge hHrT hB Hk'
  dsimp only at hpair e1 e2 e3 e4
  rw [e1, e2, e3, e4] at hpair
  exact central_pair_trace_conservation _ _ _ _ _ _ a hpair

end SkewRestorationBash

