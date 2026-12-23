/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Bridge/Series.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Setting
import SkewRibbonClock.Bridge.Eval

/-!
# From equal Schur functions to the consistent recurrences

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:boundary`
(`lem:boundary-product`, `eq:boundary-product`, `eq:coordinates`, `eq:recurrence`).

Equal ribbon Schur functions give `U_F U_{F*} = U_G U_{G*}` (`product_eq` of the copied
`SkewRibbonAYB.MatrixRibbon`).  Evaluating `h_j ↦ [z^j] (V / A)` in the coordinates
`v_i` of `eq:coordinates` (`evH_Rvec`) turns `U_S` into `A (1 + Z_S)` with `Z_S` the solution of
`eq:recurrence`, and canceling the unit `A²` gives `1 + W = (1 + X)(1 + Y)` below `N`
(`Consistent`).  Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings SkewRibbonAYB

/-- Equal unsigned inventories of two ribbons of weight `N` give compatible coordinate
recurrences: `zp F F* = zp F H + zp F H* + (zp F H)(zp F H*)` below `N`.

**Differs from the paper's route.** The paper derives the recurrences from the product identity
with `h_0` an indeterminate (`boundary_product`), in the coordinates `v_i` of `eq:coordinates`
(`recover`).  Here the product identity of the copied matrix layer, at `h_0 = 1`, is evaluated
along `h_j ↦ [z^j] V / A` in `ℤ[v]`, and the two paper statements are proved separately. -/
theorem consistent_of_G_eq {N : ℕ} {F H : Finset ℕ} (hN : 0 < N) (hF : IsCutSet N F)
    (hH : IsCutSet N H) (h : G N F = G N H) : Consistent N F H := by
  have hrib : ribbon N F = ribbon N H := (schur_eq_iff_G_eq hN hF hH).mpr h
  have hprod := product_eq hN hF hH hrib
  have hcF : cutSetOf (CutList.ofFinset N F hF) = F := cutSetOf_ofFinset hF
  have hcH : cutSetOf (CutList.ofFinset N H hH) = H := cutSetOf_ofFinset hH
  have hZ : Zser F F = 0 := by
    ext k
    simp [Zser, zp_self]
  have key : ∀ i ≤ N,
      PowerSeries.coeff i (Aser F * (Aser F * (1 + Zser F (revCuts N F)))) =
        PowerSeries.coeff i ((Aser F * (1 + Zser F H)) *
          (Aser F * (1 + Zser F (revCuts N H)))) := by
    intro i hi
    have e := congrArg (fun v => evH N F (v ⟨i, by omega⟩)) hprod
    simp only [Lvec] at e
    rw [evH_serMul_Rvec, evH_serMul_Rvec, cutSetOf_rev, cutSetOf_rev, hcF, hcH, hZ] at e
    simpa using e
  have hB : PowerSeries.constantCoeff (Aser F * Aser F) = 1 := by
    rw [map_mul, constantCoeff_Aser, one_mul]
  have hcancel := coeff_eq_zero_of_mul_eq_zero (N := N)
    (D := (1 + Zser F (revCuts N F)) - (1 + Zser F H) * (1 + Zser F (revCuts N H))) hB
    (fun i hi => by
      have : Aser F * Aser F * ((1 + Zser F (revCuts N F)) -
          (1 + Zser F H) * (1 + Zser F (revCuts N H))) =
          Aser F * (Aser F * (1 + Zser F (revCuts N F))) -
            (Aser F * (1 + Zser F H)) * (Aser F * (1 + Zser F (revCuts N H))) := by ring
      rw [this, map_sub, key i hi, sub_self])
  intro k hk0 hkN
  have e := hcancel k hkN.le
  rw [map_sub, Zser, Zser, Zser] at e
  rw [coeff_one_add_mul_one_add _ _ (zp_zero F H) (zp_zero F (revCuts N H)) hk0, map_add,
    PowerSeries.coeff_one, if_neg hk0.ne', PowerSeries.coeff_mk, zero_add] at e
  exact sub_eq_zero.mp e

end SkewRibbonClock
