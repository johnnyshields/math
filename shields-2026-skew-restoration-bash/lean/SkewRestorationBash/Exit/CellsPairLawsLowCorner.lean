/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPairLawsLow
import SkewRestorationBash.Exit.CellsPairLawsCorner

/-!
# The native pair laws with the low-field omissions discharged, arbitrary zero corner

`h8NativePairLaws_of_boards_corner` with the omission fields derived from the low field of the gauge
prefixes and the raw matrix, as in `h8NativePairLaws_of_boards_low`.  The zero corner is itself a
board entry, hence in the low field.  `rs:terminal-high-blocks`: "The same conclusion holds at the
zero/zero pair if \(N_0\) is itself connected of full span \(w\)."

Sorry-free.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewCoframeRigidity.Coframe (CohField)

theorem h8NativePairLaws_of_boards_low_corner {S w : ℕ} (L R : H8NativeRead w)
    (T : PowerSeries CohField) (χ z : CohField)
    (hT : (L.gauge : PowerSeries CohField) * (R.gauge : PowerSeries CohField) = T)
    -- literal caps of the two directions
    {capL capR : OrdinaryGapBoard (physicalRawMatrix (w + 1))}
    (hc0 : (0 : Fin (w + 1)) ∉ capL.cols) (hco0 : (0 : Fin (w + 1)) ∉ capR.cols)
    (hrL₀ : capL.rows ⊆ L.one.rows) (hrZ₀ : capL.rows ⊆ L.zero.rows)
    (hcL₀ : L.one.cols ⊆ insert 0 capL.cols) (hcZ₀ : L.zero.cols ⊆ insert 0 capL.cols)
    (hroL₀ : capR.rows ⊆ R.one.rows) (hroZ₀ : capR.rows ⊆ R.zero.rows)
    (hcoL₀ : R.one.cols ⊆ insert 0 capR.cols) (hcoZ₀ : R.zero.cols ⊆ insert 0 capR.cols)
    (hg0 : PowerSeries.constantCoeff (L.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (R.gauge : PowerSeries CohField) = 1)
    (hgL : (capSeriesGauge w L.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn capL.physicalInverse (physicalRawMatrix (w + 1))
          (Pi.single 0 1))
    (hgR : (capSeriesGauge w R.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn capR.physicalInverse (physicalRawMatrix (w + 1))
          (Pi.single 0 1))
    -- half-turns of the zero and one boards
    (hturnL : ordinaryCapTurn R.one.physicalInverse = L.one.physicalInverse)
    (hturnZ : ordinaryCapTurn R.zero.physicalInverse = L.zero.physicalInverse)
    (hp : (physicalRawMatrix (w + 1)).IsLowerTriangular)
    (hzc : L.zero.physicalInverse 0 (Fin.last w) = z)
    (hl : L.one.physicalInverse 0 (Fin.last w) = -χ⁻¹)
    (hlo : R.one.physicalInverse 0 (Fin.last w) = -χ⁻¹)
    -- reflected initial boards of the two directions
    (TbL TbR : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hH : ordinaryCapTurn (physicalRawMatrix (w + 1)) = physicalRawMatrix (w + 1))
    (hITL : ordinaryCapTurn TbL.physicalInverse = L.initial)
    (hITR : ordinaryCapTurn TbR.physicalInverse = R.initial)
    (hNNR : ordinaryCapTurn L.zero.physicalInverse = R.zero.physicalInverse)
    (hcL : (capSeriesGauge w L.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn (ordinaryCapTurn TbL.physicalInverse)
          (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (hcR : (capSeriesGauge w R.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn (ordinaryCapTurn TbR.physicalInverse)
          (physicalRawMatrix (w + 1)) (Pi.single 0 1))
    (hhL : (capSeriesGauge w R.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single (Fin.last w) 1 = Pi.single (Fin.last w) 1)
    (hhR : (capSeriesGauge w L.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single (Fin.last w) 1 = Pi.single (Fin.last w) 1)
    (hrL : R.zero.rows ⊆ insert (Fin.last w) TbL.rows) (hcL' : TbL.cols ⊆ R.zero.cols)
    (hrR : L.zero.rows ⊆ insert (Fin.last w) TbR.rows) (hcR' : TbR.cols ⊆ L.zero.cols)
    -- the low field
    (hw : w < S)
    (hgL' : ∀ k ≤ w, PowerSeries.coeff k (L.gauge : PowerSeries CohField) ∈ centralOtherRaws S)
    (hgR' : ∀ k ≤ w, PowerSeries.coeff k (R.gauge : PowerSeries CohField) ∈ centralOtherRaws S) :
    H8NativePairLaws S L R T (-χ⁻¹ - z) (-χ⁻¹ - z) := by
  have hTc : ∀ k ≤ w, PowerSeries.coeff k T ∈ centralOtherRaws S := by
    intro k hk
    rw [← hT]
    exact product_coeff_mem _ _ hgL' hgR' hk
  have hzL := zeroModel_mem_other hw L hgL'
  have hzR := zeroModel_mem_other hw R hgR'
  have hls : (-χ⁻¹) ∈ centralOtherRaws S := by
    rw [← hl]
    exact board_physicalInverse_mem _ _ (physical_raw_mem_other hw) L.one 0 (Fin.last w)
  have hzs : z ∈ centralOtherRaws S := by
    rw [← hzc]
    exact board_physicalInverse_mem _ _ (physical_raw_mem_other hw) L.zero 0 (Fin.last w)
  have hls' : (-χ⁻¹ - z) ∈ centralOtherRaws S := sub_mem hls hzs
  have hdrive (N : H8NativeRead w) (hN : ∀ i j, N.zeroModel i j ∈ centralOtherRaws S) :
      (((N.zeroModel *ᵥ Pi.single (Fin.last w) 1) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
        (Fin.last w) ∈ centralOtherRaws S := by
    refine vecMul_toeplitz_mem T hTc _ (fun i => ?_) _
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hN _ _
  exact h8NativePairLaws_of_boards_corner L R T χ z hT hc0 hco0 hrL₀ hrZ₀ hcL₀ hcZ₀ hroL₀ hroZ₀ hcoL₀ hcoZ₀ hg0 hh0 hgL hgR hturnL hturnZ hp hzc
    hl hlo TbL TbR hH hITL hITR hNNR hcL hcR hhL hhR hrL hcL' hrR hcR' hls' hzL
    (commonGap_mem_other T hTc) (hdrive L hzL) (hdrive R hzR)

end SkewRestorationBash
