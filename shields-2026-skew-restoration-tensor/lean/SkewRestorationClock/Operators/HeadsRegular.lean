/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsRegular.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsGauge
import SkewRestorationClock.Operators.GaugeRegular
import SkewRestorationClock.Operators.SpanHeadReg

/-!
# Regularity of the end heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "All end matrices are regular at `χ = 0`. ... the exterior gauges have
low denominators and unit heads."

`Regular` (`PoleRegular`) and `IsReg` (`HeadsPole`) are the same condition.  For a board `L` whose
selected columns omit `0`, and a window `[a, a + w]` with cuts on both sides whose own selection
omits the column `0`, the head `blk (projOp L) a a (w + 1)` has regular entries at the pole
(`head_regMat`), given that the unit series `U` of `L` has regular coefficients through degree `w`
(`gauge_coeff_regular` supplies this from the initial window).  These are the data `RegMat` of
`neighbors_both` for the end heads and the gauges.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

theorem isReg_of_regular {f : LaurentSeries KK} (h : Regular f) : IsReg f := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hr.symm⟩

theorem regMat_of_regular {n : Type*} [Fintype n] [DecidableEq n] {ι : LambdaField →+* LaurentSeries KK}
    {A : Matrix n n LambdaField} (h : ∀ i j, Regular (ι (A i j))) : RegMat ι A :=
  fun i j => isReg_of_regular (h i j)

/-- The coefficients of `U⁻¹` and `H U` through degree `w` are regular when those of `U` are. -/
theorem gauge_coeff_regular {ι : LambdaField →+* LaurentSeries KK} {U : PowerSeries LambdaField}
    {w : ℕ} (hU1 : constantCoeff U = 1) (hU : ∀ n ≤ w, Regular (ι (coeff n U)))
    (c : KK) (b : ℕ+) (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b c p) :
    (∀ n ≤ w, Regular (ι (coeff n U⁻¹))) ∧ (∀ n ≤ w, Regular (ι (coeff n (jtSeries * U)))) := by
  refine ⟨regular_inv_coeff_le ι U hU1 w hU, fun n hn => ?_⟩
  rw [PowerSeries.coeff_mul, map_sum]
  exact sum_mem fun p hp => by
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [map_mul]
    exact Regular.mul (regular_jt_coeff ι b c hι _) (hU _ (by omega))

/-- **The head of the projection of a board is regular at the pole** when its window selection
omits the column `0` and the unit series is regular through degree `w`. -/
theorem head_regMat {m w a : ℕ} (hwpos : 0 < w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hwpos⟩ c p)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0C : (0 : Fin (m + 1)) ∉ C)
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (h0win : (0 : Fin (w + 1)) ∉ Finset.univ.filter fun j => winEmb a w hw j ∈ C)
    (hU : ∀ n ≤ w, Regular (ι (coeff n (unitU m L jtSeries)))) :
    RegMat ι (blk (projOp m L jtSeries) a a (w + 1)) := by
  have hUc : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0C)
  obtain ⟨hUi, hHU⟩ := gauge_coeff_regular hUc hU c ⟨w, hwpos⟩ hι
  have hΛ := paddedInv_regular_window hwpos ι c hι (isPaddedInverse_blk hL hw hc1 hc2) h0win
  have e : blk (projOp m L jtSeries) a a (w + 1) =
      mulMat w (unitU m L jtSeries)⁻¹ * blk L a a (w + 1) *
        mulMat w (jtSeries * unitU m L jtSeries) := blk_projOpOf L jtSeries _ hw hc1 hc2
  rw [e]
  refine ((regMat_mulMat (fun n hn => isReg_of_regular (hUi n hn))).mul
    (regMat_of_regular hΛ)).mul (regMat_mulMat (fun n hn => isReg_of_regular (hHU n hn)))

end SkewRestorationClock.Operators
