/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPairLawsLow
import SkewRestorationBash.Exit.CellsEntrance

/-!
# The board data of a native pair

`PairBoardData` collects the board-level hypotheses of the producer of the native pair laws, and
`PairBoardData.laws` is the producer applied to them.  The entrance theorem takes one such record for
each parent.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The board-level data from which the native pair laws of a pair of opposite reads are produced. -/
structure PairBoardData (S w : ℕ) (L R : H8NativeRead w) (T : PowerSeries CohField) where
  χ : CohField
  hχ : χ ≠ 0
  hT : (L.gauge : PowerSeries CohField) * (R.gauge : PowerSeries CohField) = T
  capL : OrdinaryGapBoard (physicalRawMatrix (w + 1))
  capR : OrdinaryGapBoard (physicalRawMatrix (w + 1))
  hc0 : (0 : Fin (w + 1)) ∉ capL.cols
  hco0 : (0 : Fin (w + 1)) ∉ capR.cols
  hrL₀ : capL.rows ⊆ L.one.rows
  hrZ₀ : capL.rows ⊆ L.zero.rows
  hcL₀ : L.one.cols ⊆ insert 0 capL.cols
  hcZ₀ : L.zero.cols ⊆ insert 0 capL.cols
  hroL₀ : capR.rows ⊆ R.one.rows
  hroZ₀ : capR.rows ⊆ R.zero.rows
  hcoL₀ : R.one.cols ⊆ insert 0 capR.cols
  hcoZ₀ : R.zero.cols ⊆ insert 0 capR.cols
  hg0 : PowerSeries.constantCoeff (L.gauge : PowerSeries CohField) = 1
  hh0 : PowerSeries.constantCoeff (R.gauge : PowerSeries CohField) = 1
  hgL : (capSeriesGauge w L.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 = creationColumn capL.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1)
  hgR : (capSeriesGauge w R.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 = creationColumn capR.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1)
  hturnL : ordinaryCapTurn R.one.physicalInverse = L.one.physicalInverse
  hturnZ : ordinaryCapTurn R.zero.physicalInverse = L.zero.physicalInverse
  hp : (physicalRawMatrix (w + 1)).IsLowerTriangular
  hz : 0 ∉ L.zero.cols ∨ Fin.last w ∉ L.zero.rows ∨ L.zero.HasZeroCut
  hzo : 0 ∉ R.zero.cols ∨ Fin.last w ∉ R.zero.rows ∨ R.zero.HasZeroCut
  hl : L.one.physicalInverse 0 (Fin.last w) = -χ⁻¹
  hlo : R.one.physicalInverse 0 (Fin.last w) = -χ⁻¹
  TbL : OrdinaryGapBoard (physicalRawMatrix (w + 1))
  TbR : OrdinaryGapBoard (physicalRawMatrix (w + 1))
  hH : ordinaryCapTurn (physicalRawMatrix (w + 1)) = physicalRawMatrix (w + 1)
  hITL : ordinaryCapTurn TbL.physicalInverse = L.initial
  hITR : ordinaryCapTurn TbR.physicalInverse = R.initial
  hNNR : ordinaryCapTurn L.zero.physicalInverse = R.zero.physicalInverse
  hcL : (capSeriesGauge w L.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 = creationColumn (ordinaryCapTurn TbL.physicalInverse) (physicalRawMatrix (w + 1)) (Pi.single 0 1)
  hcR : (capSeriesGauge w R.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 = creationColumn (ordinaryCapTurn TbR.physicalInverse) (physicalRawMatrix (w + 1)) (Pi.single 0 1)
  hhL : (capSeriesGauge w R.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single (Fin.last w) 1 = Pi.single (Fin.last w) 1
  hhR : (capSeriesGauge w L.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single (Fin.last w) 1 = Pi.single (Fin.last w) 1
  hrL : R.zero.rows ⊆ insert (Fin.last w) TbL.rows
  hcL' : TbL.cols ⊆ R.zero.cols
  hrR : L.zero.rows ⊆ insert (Fin.last w) TbR.rows
  hcR' : TbR.cols ⊆ L.zero.cols
  hw : w < S
  hgL' : ∀ k ≤ w, PowerSeries.coeff k (L.gauge : PowerSeries CohField) ∈ centralOtherRaws S
  hgR' : ∀ k ≤ w, PowerSeries.coeff k (R.gauge : PowerSeries CohField) ∈ centralOtherRaws S

theorem PairBoardData.laws {S w : ℕ} {L R : H8NativeRead w} {T : PowerSeries CohField}
    (D : PairBoardData S w L R T) : H8NativePairLaws S L R T (-D.χ⁻¹) (-D.χ⁻¹) :=
  h8NativePairLaws_of_boards_low L R T D.χ D.hχ D.hT D.hc0 D.hco0 D.hrL₀ D.hrZ₀ D.hcL₀ D.hcZ₀ D.hroL₀ D.hroZ₀ D.hcoL₀ D.hcoZ₀ D.hg0 D.hh0 D.hgL D.hgR D.hturnL D.hturnZ D.hp D.hz D.hzo D.hl D.hlo D.TbL D.TbR D.hH D.hITL D.hITR D.hNNR D.hcL D.hcR D.hhL D.hhR D.hrL D.hcL' D.hrR D.hcR' D.hw D.hgL' D.hgR'

end SkewRestorationBash
