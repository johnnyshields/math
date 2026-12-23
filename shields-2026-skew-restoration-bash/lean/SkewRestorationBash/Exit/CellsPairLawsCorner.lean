/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPairLaws
import SkewRestorationBash.Exit.CellsPairGapsCorner

/-!
# The native pair laws with an arbitrary zero corner

`h8NativePairLaws_of_boards` with the nonspanning hypotheses on the two zero boards replaced by the
corner \(z\) of the zero board of the left direction.  Both gap constants are
\(-\chi^{-1}-z\); for a nonspanning zero board \(z=0\) is the former statement.  Nothing else in
the pair laws reads the zero corner.  `rs:terminal-high-blocks`: "The same conclusion holds at the
zero/zero pair if \(N_0\) is itself connected of full span \(w\)."

Sorry-free.
-/

open scoped Matrix
open SkewCoframeRigidity.Coframe (CohField)

namespace SkewRestorationBash

theorem h8NativePairLaws_of_boards_corner {S w : ℕ} (L R : H8NativeRead w)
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
    -- low-field memberships
    (hLs : (-χ⁻¹ - z) ∈ centralOtherRaws S) (hz_omits : ∀ i j, L.zeroModel i j ∈ centralOtherRaws S)
    (hgap_omits : ∀ i j, h8CommonGap w T i j ∈ centralOtherRaws S)
    (hld : (((L.zeroModel *ᵥ Pi.single (Fin.last w) 1) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
      (Fin.last w) ∈ centralOtherRaws S)
    (hrd : (((R.zeroModel *ᵥ Pi.single (Fin.last w) 1) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
      (Fin.last w) ∈ centralOtherRaws S) :
    H8NativePairLaws S L R T (-χ⁻¹ - z) (-χ⁻¹ - z) := by
  obtain ⟨hgl, hgr⟩ := pair_gap_laws_of_inclusions_corner L R hc0 hco0 hrL₀ hrZ₀ hcL₀ hcZ₀ hroL₀
    hroZ₀ hcoL₀ hcoZ₀ T χ hT hg0 hh0 hgL hgR hturnL hturnZ hp z hzc hl hlo
  have hTL : (↑(R.gauge * L.gauge) : PowerSeries CohField) = T := by
    rw [Units.val_mul, mul_comm]; exact hT
  have hTR : (↑(L.gauge * R.gauge) : PowerSeries CohField) = T := by
    rw [Units.val_mul]; exact hT
  have iL := pair_left_initial_of_boards L R TbL hH hITL hturnZ hcL hhL hrL hcL'
  have iR := pair_left_initial_of_boards R L TbR hH hITR hNNR hcR hhR hrR hcR'
  rw [hTL] at iL
  rw [hTR] at iR
  exact ⟨hgl, hgr, hLs, hLs, hz_omits, hgap_omits, iL, iR, hld, hrd⟩

end SkewRestorationBash
