/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeGridUnitCoeff
import SkewRestorationBash.Exit.NativeGridHeadCoeff
import SkewRestorationBash.Exit.SingleUnitFinal

/-!
# The coefficient of the actual coframe at the grid seat, by the current head

At a grid `j p` of a connected parent whose preceding bands are admitted, the coefficient of the
forward coframe at `z^{jp}` is
* `Ψ_{K_j}(E)` when a positive head `E` is current (`forward_coeff_at_head`),
* `-χ_{K_j}` when no head is current and the reading has a genuine unit (`forward_coeff_unit_case`),
* `0` when no head is current and there is no unit (`forward_coeff_absent_case`).

Sorry-free.
-/

namespace SkewRestorationBash

namespace HeadCoeff

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response SkewCoframeRigidity
  SkewCofactorIndependence SkewAreaInduction Bridge PeriodBand BandUnion Hprod

open Classical in
/-- The square cuts of a parent with no current head at the grid, in the integer form of the
profile. -/
theorem no_head_cuts {ω : MarkedInner} (hper : 0 < ω.period) {D : Diagram}
    (hD : IsConnectedSkew D) {j : ℕ} (hj : 0 < j) (hadm : BandsFeasible ω.period.toNat D j)
    {N0 : ℕ} (hN : (cellProfile D).2.xi 0 = ((N0 + 1 : ℕ) : ℤ))
    (hjn : j * ω.period.toNat ≤ N0) (hnone : currentHeads ω D j = ∅) (L : ℕ+)
    (hL : (L : ℕ) = j * ω.period.toNat) :
    (∀ i : Fin (cellProfile D).1, (cellProfile D).2.xi i.succ < ((L : ℕ) : ℤ) ↔
        (cellProfile D).2.zeta i.castSucc < ((L : ℕ) : ℤ)) ∧
      ∀ i : Fin (cellProfile D).1, (cellProfile D).2.xi i.succ < ((L : ℕ) : ℤ) + 1 ↔
        (cellProfile D).2.zeta i.castSucc < ((L : ℕ) : ℤ) + 1 := by
  have hp : 0 < ω.period.toNat := by omega
  have hperZ : ω.period = ((ω.period.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hper.le).symm
  have hnone' : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D),
      minContent Y ≠ minContent D + ((j * ω.period.toNat : ℕ) : ℤ) := fun Y hY heq => by
    have : Y ∈ currentHeads ω D j :=
      mem_currentHeads.mpr ⟨hY, by rw [hperZ]; push_cast at heq ⊢; exact heq⟩
    rw [hnone] at this; simp at this
  obtain ⟨hc0, hc1⟩ := cuts_of_no_head hp hD hj hadm hN hjn hnone'
  refine ⟨fun i => by rw [hL]; exact hc0 i, fun i => ?_⟩
  have := hc1 i
  rw [hL]; push_cast at this; exact this

open Classical in
/-- **A genuine unit at the grid seat:** the coefficient is `-χ_K`, minus the Schur complement of
the lower part at the seat. -/
theorem forward_coeff_unit_case {ω : MarkedInner} (hper : 0 < ω.period) {D : Diagram}
    (hD : IsConnectedSkew D) {j : ℕ} (hj : 0 < j) (hadm : BandsFeasible ω.period.toNat D j)
    {N0 : ℕ} (hN : (cellProfile D).2.xi 0 = ((N0 + 1 : ℕ) : ℤ))
    (hjn : j * ω.period.toNat ≤ N0) (hnone : currentHeads ω D j = ∅) (L : ℕ+)
    (hL : (L : ℕ) = j * ω.period.toNat) (hu : HasUnit ω D j) :
    ∃ (pr k : ℕ) (hk : pr + (1 + k) = (cellProfile D).1),
      (profileForwardCoframe (cellProfile D).2).coeff (j * ω.period.toNat) =
        -(iota (hh ((L : ℕ) : ℤ)) -
          ∑ i : Fin k, iota (hh (((L : ℕ) : ℤ) -
              (cellProfile D).2.zeta (Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 i))).castSucc)) *
            srcU (fun i' : Fin k =>
                (cellProfile D).2.xi (Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 i'))).succ)
              (fun i' : Fin k =>
                (cellProfile D).2.zeta (Fin.cast hk (Fin.natAdd pr (Fin.natAdd 1 i'))).castSucc)
              i) := by
  obtain ⟨hc0, hc1⟩ := no_head_cuts hper hD hj hadm hN hjn hnone L hL
  have hperZ : ω.period = ((ω.period.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hper.le).symm
  have hHU : ∃ i : Fin (cellProfile D).1, (cellProfile D).2.xi i.succ = ((L : ℕ) : ℤ) := by
    obtain ⟨i, hi⟩ := hu
    refine ⟨i, ?_⟩
    rw [hi, hL, hperZ]; push_cast; rfl
  rw [← hL]
  exact forward_coeff_at_unit (cellProfile D).2 L hc0 hc1 hHU

open Classical in
/-- **No head and no unit at the seat:** the coefficient vanishes. -/
theorem forward_coeff_absent_case {ω : MarkedInner} (hper : 0 < ω.period) {D : Diagram}
    (hD : IsConnectedSkew D) {j : ℕ} (hj : 0 < j) (hadm : BandsFeasible ω.period.toNat D j)
    {N0 : ℕ} (hN : (cellProfile D).2.xi 0 = ((N0 + 1 : ℕ) : ℤ))
    (hjn : j * ω.period.toNat ≤ N0) (hnone : currentHeads ω D j = ∅) (L : ℕ+)
    (hL : (L : ℕ) = j * ω.period.toNat) (hu : ¬ HasUnit ω D j) :
    (profileForwardCoframe (cellProfile D).2).coeff (j * ω.period.toNat) = 0 := by
  obtain ⟨hc0, hc1⟩ := no_head_cuts hper hD hj hadm hN hjn hnone L hL
  have hperZ : ω.period = ((ω.period.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hper.le).symm
  rw [← hL]
  refine forward_coeff_no_unit (cellProfile D).2 L hc0 hc1 fun i hi => hu ⟨i, ?_⟩
  rw [hi, hL, hperZ]; push_cast; rfl

end HeadCoeff

end SkewRestorationBash
