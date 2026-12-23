/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPairGaps
import SkewRestorationBash.Exit.OrdinaryZeroGapCorner
import SkewRestorationBash.Exit.CellsSpanningZero

/-!
# The native pair gap laws with an arbitrary zero corner

`pair_gap_laws_of_inclusions` with the nonspanning hypotheses replaced by the corner \(z\) of the
zero board: the live-to-zero gap of each direction is \((-\chi^{-1}-z)\) times the common gap.
The corner of the opposite zero board is the same by the half-turn.  `rs:terminal-high-blocks`:
"The same conclusion holds at the zero/zero pair if \(N_0\) is itself connected of full span
\(w\)."

Sorry-free.
-/

open scoped Matrix
open SkewCoframeRigidity.Coframe (CohField)

namespace SkewRestorationBash

theorem pair_gap_laws_of_inclusions_corner {w : ℕ} (L R : H8NativeRead w)
    {capL capR : OrdinaryGapBoard (physicalRawMatrix (w + 1))}
    (hc0 : (0 : Fin (w + 1)) ∉ capL.cols) (hco0 : (0 : Fin (w + 1)) ∉ capR.cols)
    (hrL : capL.rows ⊆ L.one.rows) (hrZ : capL.rows ⊆ L.zero.rows)
    (hcL : L.one.cols ⊆ insert 0 capL.cols) (hcZ : L.zero.cols ⊆ insert 0 capL.cols)
    (hroL : capR.rows ⊆ R.one.rows) (hroZ : capR.rows ⊆ R.zero.rows)
    (hcoL : R.one.cols ⊆ insert 0 capR.cols) (hcoZ : R.zero.cols ⊆ insert 0 capR.cols)
    (T : PowerSeries CohField) (χ : CohField)
    (hT : (L.gauge : PowerSeries CohField) * (R.gauge : PowerSeries CohField) = T)
    (hg0 : PowerSeries.constantCoeff (L.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (R.gauge : PowerSeries CohField) = 1)
    (hg : (capSeriesGauge w L.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn capL.physicalInverse (physicalRawMatrix (w + 1))
          (Pi.single 0 1))
    (hh : (capSeriesGauge w R.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn capR.physicalInverse (physicalRawMatrix (w + 1))
          (Pi.single 0 1))
    (hturnL : ordinaryCapTurn R.one.physicalInverse = L.one.physicalInverse)
    (hturnZ : ordinaryCapTurn R.zero.physicalInverse = L.zero.physicalInverse)
    (hp : (physicalRawMatrix (w + 1)).IsLowerTriangular)
    (z : CohField) (hzc : L.zero.physicalInverse 0 (Fin.last w) = z)
    (hl : L.one.physicalInverse 0 (Fin.last w) = -χ⁻¹)
    (hlo : R.one.physicalInverse 0 (Fin.last w) = -χ⁻¹) :
    L.oneModel - L.zeroModel = (-χ⁻¹ - z) • h8CommonGap w T ∧
      R.oneModel - R.zeroModel = (-χ⁻¹ - z) • h8CommonGap w T := by
  have ht (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
      ordinaryCapTurn (ordinaryCapTurn P) = P := by
    apply Matrix.ext
    intro i j
    change P i.rev.rev j.rev.rev = P i j
    rw [Fin.rev_rev, Fin.rev_rev]
  have hturnLo : ordinaryCapTurn L.one.physicalInverse = R.one.physicalInverse := by
    rw [← hturnL, ht]
  have hturnZo : ordinaryCapTurn L.zero.physicalInverse = R.zero.physicalInverse := by
    rw [← hturnZ, ht]
  have hzoc : R.zero.physicalInverse 0 (Fin.last w) = z := (turn_corner_eq hturnZ).symm.trans hzc
  obtain ⟨h1, h2⟩ := ordinary_paired_zero_gaps_corner capL L.one L.zero capR R.one R.zero
    L.gauge R.gauge χ hg0 hh0 hg hh hc0 hco0 hrL hrZ hroL hroZ hcL hcZ hcoL hcoZ hturnL hturnZ
    hturnLo hturnZo z hzc hzoc hl hlo
  have hc : coframeColumn w (1 : PowerSeries CohField) = Pi.single 0 1 := by
    funext i
    by_cases hi : i = 0
    · subst i; simp [coframeColumn]
    · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [coframeColumn, PowerSeries.coeff_one, hi, hn]
  have hT' (p : PowerSeries CohField) :
      h8CommonGap w p = Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
        (coframeRow w p) := by
    rw [common_gap_eq_tensor]
    unfold coframeTensor
    rw [hc]
  refine ⟨?_, ?_⟩
  · refine (h1 : L.oneModel - L.zeroModel = _).trans ?_
    rw [← hT, hT', mul_comm (R.gauge : PowerSeries CohField)]
  · refine (h2 : R.oneModel - R.zeroModel = _).trans ?_
    rw [← hT, hT']

end SkewRestorationBash
