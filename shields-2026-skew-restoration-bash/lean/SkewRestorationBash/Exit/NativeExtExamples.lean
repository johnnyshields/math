/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeExtRealize

/-!
# Instances of the exterior of period `6`

The baseline board `I = {2, 4}`, `C = {1, 3}` of period `6` is weakly feasible: its height is
`0, 1, 0, 1, 0, 0` at the seats `0, …, 5`.  With the labels `L_1` at the band `1` (delete the column
`1`, grid column `0`), `H_5` at the band `2` (add the row `5`) the exterior of three bands satisfies
the hypotheses of the series, recurrence and head theorems, and a genuine unit `H_0` at the band `2`
the hypotheses of the unit theorem.  These are the witnesses that those hypotheses are satisfiable.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response SkewCoframeRigidity
  SkewCofactorIndependence Bridge PeriodBand BandUnion Hprod HeadCoeff PowerSeries

/-- The baseline board of period `6` is weakly feasible. -/
theorem base6_height : ∀ x < 6, 0 ≤ height ({2, 4} : Finset ℕ) ({1, 3} : Finset ℕ) x := by decide

/-- The labels `L_1`, `H_5` at the bands `1`, `2`. -/
def lab6 : ℕ → Band := fun j => if j = 1 then Band.del 1 else Band.add 5

/-- **Witness:** an exterior of period `6` with three bands. -/
theorem ext6 : ExtOK 6 ({2, 4} : Finset ℕ) ({1, 3} : Finset ℕ) lab6 3 where
  hp := by norm_num
  hI := by decide
  hC := by decide
  hcard := by decide
  hbase := base6_height
  hlab := by
    intro j hj1 hj3
    interval_cases j
    · simp [lab6, Band.Valid]
    · simp [lab6, Band.Valid]

/-- **Witness for the recurrence:** the series of the labels of `ext6` obeys the recurrence of the
kernels of its labels. -/
example : gridU 6 iotaLetters (baseCoframe ext6 (by norm_num)) lab6 0 = 1 ∧
    ∀ j, gridU 6 iotaLetters (baseCoframe ext6 (by norm_num)) lab6 (j + 1) =
      ∑ i ∈ Finset.range (j + 1), kern 6 iotaLetters (baseCoframe ext6 (by norm_num)) (lab6 (j + 1))
        (j + 1 - i) * gridU 6 iotaLetters (baseCoframe ext6 (by norm_num)) lab6 i :=
  ⟨by simp [gridU], fun j => gridU_succ _ _ _ _ j⟩

/-- **Witness for the coefficient identification:** the coefficients of the forward coframe of the
exterior at the grid seats are the series of its labels, with no hypothesis on the denominators. -/
example : (profileForwardCoframe (extProfile ext6 (by norm_num))).coeff (2 * 6) =
    gridU 6 iotaLetters (baseCoframe ext6 (by norm_num)) lab6 2 :=
  extCoframe_grid_coeff ext6 (by norm_num) (ext_nonvanishing ext6 _) (by norm_num)

/-- **Witness for a positive head:** at the band `1` of `ext6` the series coefficient is the response
`Ψ_K(B)` of a block against its context. -/
example : ∃ (pr m b : ℕ) (hn : pr + (m + (b + 1)) =
      (unionAt 6 3 (rowsB ({2, 4} : Finset ℕ) lab6 3)).card)
    (hs : Split (fun i => (extProfile ext6 (by norm_num)).xi (Fin.cast hn i).succ)
      (fun i => (extProfile ext6 (by norm_num)).zeta (Fin.cast hn i).castSucc)),
    gridU 6 iotaLetters (baseCoframe ext6 (by norm_num)) lab6 1 =
      -((-1) ^ m * iota (splice hs.B hs.K hs.B_norm hs.K_norm).schur /
        (iota (rawMatrix hh (fun i : Fin m => rowSeq hs.K i)
          (fun i : Fin m => colSeq hs.K (i + 1))).det * iota hs.B.schur)) :=
  gridU_head ext6 (by norm_num) (by norm_num) (by norm_num) (by simp [lab6])
    (by simp [lab6])

/-- A genuine unit at the band `2`. -/
def labU6 : ℕ → Band := fun j => if j = 1 then Band.del 1 else Band.add 0

theorem extU6 : ExtOK 6 ({2, 4} : Finset ℕ) ({1, 3} : Finset ℕ) labU6 3 where
  hp := by norm_num
  hI := by decide
  hC := by decide
  hcard := by decide
  hbase := base6_height
  hlab := by
    intro j hj1 hj3
    interval_cases j
    · simp [labU6, Band.Valid]
    · simp [labU6, Band.Valid]

/-- **Witness for a genuine unit:** the response at the unit band is `-χ_K`. -/
example : ∃ (pr n : ℕ) (hn : pr + (1 + n) = (unionAt 6 3 (rowsB ({2, 4} : Finset ℕ) labU6 3)).card),
    (profileForwardCoframe (extProfile extU6 (by norm_num))).coeff (2 * 6) =
      -(iota (hh (((2 * 6 : ℕ) : ℤ))) -
        ∑ i : Fin n, iota (hh (((2 * 6 : ℕ) : ℤ) -
            (extProfile extU6 (by norm_num)).zeta
              (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i))).castSucc)) *
          srcU (fun i' : Fin n =>
              (extProfile extU6 (by norm_num)).xi (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i'))).succ)
            (fun i' : Fin n =>
              (extProfile extU6 (by norm_num)).zeta
                (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i'))).castSucc) i) :=
  ext_response_unit extU6 (by norm_num) (by norm_num) (by norm_num) (by simp [labU6])

/-- **Witness for the actual-diagram theorems:** the exterior `ext6` is realized by a connected
skew diagram whose three bands are admitted, and the hypotheses of the series theorem hold for it. -/
example : ∃ (H : Diagram) (N0 : ℕ), IsConnectedSkew H ∧ BandsAdmitted 6 H 3 ∧
    (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ) ∧ 3 * 6 ≤ N0 + 1 :=
  ⟨_, _, (ext_realize ext6 (by norm_num)).1, (ext_realize ext6 (by norm_num)).2.1,
    (ext_realize ext6 (by norm_num)).2.2.1, (ext_realize ext6 (by norm_num)).2.2.2⟩

/-- **The actual coefficient at the band `1` of the realized diagram is the series of its labels.** -/
example : ∃ (H : Diagram), IsConnectedSkew H ∧ ∃ hadm : BandsAdmitted 6 H 3,
    (profileForwardCoframe (cellProfile H).2).coeff (1 * 6) =
      gridU 6 iotaLetters (actualBase (by norm_num) hadm (by norm_num)) (labelOf 6 H) 1 := by
  obtain ⟨hD, hadm, hN, hkN⟩ := ext_realize ext6 (by norm_num : 0 < 3)
  exact ⟨_, hD, hadm, actual_u_eq_gridU (by norm_num) hD hadm (by norm_num) hN hkN (by norm_num)⟩

end Recurrence

end SkewRestorationBash
