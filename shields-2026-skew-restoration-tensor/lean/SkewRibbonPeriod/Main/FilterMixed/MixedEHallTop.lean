-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEHallTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEHallTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEHallTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedEHallNu
import SkewRibbonPeriod.Main.FilterWindows.HorizonSum

/-!
# The Hall identity `X + Y = 1` at the horizon `k g`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:cap-high`, `D(z) = w_c (1 - T_R - T_L)`) and section "Type and clock
compatibility" (`prop:clocks`: "for mixed/mixed charts the genuine relation is `T_R + T_L = 1`").

For a source `S` with the Hall zero `δ_{k g} s_S = 0` and return setups `R_u`, `R_l` carrying the
lists of `S` at the horizon `k g` (nonsingular cores), the constant coefficients `X`, `Y` of the
numerators of the projections `yR`, `yLR` of the readings of the first-window coframes satisfy
`X + Y = 1` exactly: the constant coefficient of the Hall cap-high equations, the vectors `ξ`, `η`
of `cap_high_nu_at_hall` being the projections by uniqueness (`proj_unique`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset HahnSeries SkewRibbonPeriod

/-- **The Hall identity `X + Y = 1`** (`eq:cap-high`, constant coefficient). -/
theorem horizon_top_identity_hall {S : Diagram} {g L r k : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hk1 : 1 ≤ k) (hkL : k < L)
    (hW : Response.hallDer (k * g) (cellProfile S).2.schur = 0)
    (Ru Rl : ProjSetup) (hdu : Ru.A.det ≠ 0) (hdl : Rl.A.det ≠ 0) (astar : ℤ)
    (hast : (r : ℤ) < astar)
    (hur : Ru.I₀ ∪ Ru.Z = window (flagI S) (((L * g : ℕ) : ℤ) - (k * g : ℕ))
      ((span S : ℤ) - ((k * g : ℕ) : ℤ)) (((L * g : ℕ) : ℤ) - (k * g : ℕ)))
    (huc : Ru.C₀ ∪ Ru.Z = window (flagC S) (((L * g : ℕ) : ℤ) - (k * g : ℕ))
      ((span S : ℤ) - ((k * g : ℕ) : ℤ)) (((L * g : ℕ) : ℤ) - (k * g : ℕ)))
    (hlr : Rl.I₀ ∪ Rl.Z = (window (flagC S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r)
      ((k * g : ℕ) : ℤ)).map (ProjSetup.refl r))
    (hlc : Rl.C₀ ∪ Rl.Z = (window (flagI S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r)
      ((k * g : ℕ) : ℤ)).map (ProjSetup.refl r))
    (yR yLR : ℤ → HahnSeries ℤ LamK)
    (hyR : Ru.IsProj (fun x => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) ((r : ℤ) - x)) yR)
    (hyL : Rl.IsProj (fun x => readNu
      ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) ((r : ℤ) - x)) yLR) :
    PowerSeries.coeff 0 (Ru.numer r yR) + PowerSeries.coeff 0 (Rl.numer r yLR) = 1 := by
  classical
  obtain ⟨xv, yv, h1, h2, h3⟩ := cap_high_nu_at_hall hSc hPS hspS hr0 hrg hk1 hkL hW
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspS
  have hLg : ((L * g : ℕ) : ℤ) = (L : ℤ) * g := by push_cast; ring
  have hkg : ((k * g : ℕ) : ℤ) = (k : ℤ) * g := by push_cast; ring
  have hrg' : (r : ℤ) < g := by exact_mod_cast hrg
  have hLk : (k : ℤ) + 1 ≤ L := by exact_mod_cast hkL
  have hLkg : (g : ℤ) ≤ (L : ℤ) * g - (k : ℤ) * g := by nlinarith
  have hgpos : (0 : ℤ) < g := by omega
  have hI : ∀ i, srcRows S i ≤ (span S : ℤ) := fun i => (srcRows_lt_span hSc i).le
  have hC : ∀ j, 0 ≤ srcCols S j := fun j => by have := srcCols_pos hSc j; omega
  set a : ℤ := ((L * g : ℕ) : ℤ) - (k * g : ℕ) with ha
  set m : ℤ := (span S : ℤ) - ((k * g : ℕ) : ℤ) with hm
  set q : ℤ := ((k * g : ℕ) : ℤ) with hq
  have hma : m = a + r := by omega
  have har : (r : ℤ) < a := by omega
  have hNm : (span S : ℤ) - m = q := by omega
  have hNa : (span S : ℤ) - a = q + r := by omega
  have hxv : Ru.IsProj (fun x => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) ((r : ℤ) - x))
      (xiRel S a m xv) := by
    refine xi_isProj hSc Ru a m _ xv hur huc fun j hj => ?_
    rw [h1 j hj]
    rw [show (r : ℤ) - (srcCols S j - a) = m - srcCols S j by omega]
    refine readNu_congr _ _ ?_ ?_
    · omega
    intro e he
    exact leftBase_map_coeff_congr _ _ _ hI (by omega) (by omega)
  have hyv : Rl.IsProj (fun x => readNu
      ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) ((r : ℤ) - x))
      (etaRel S r q yv) := by
    refine eta_isProj hSc Rl r q _ yv hlr hlc fun i hi => ?_
    have hi' : (span S : ℤ) - m ≤ srcRows S i ∧ ¬ (span S : ℤ) - a < srcRows S i := by omega
    rw [Finset.sum_congr (Finset.filter_congr fun j _ => (by omega :
      (q ≤ srcCols S j ∧ srcCols S j ≤ q + r) ↔
        ((span S : ℤ) - m ≤ srcCols S j ∧ ¬ (span S : ℤ) - a < srcCols S j))) fun _ _ => rfl]
    rw [h2 i hi']
    rw [show (r : ℤ) - (r - (srcRows S i - q)) = m - ((span S : ℤ) - srcRows S i) by omega]
    refine readNu_congr _ _ ?_ ?_
    · omega
    intro e he
    exact rightBase_map_coeff_congr _ _ hC (by omega) (by omega)
  have u1 : xiRel S a m xv = yR := proj_unique Ru hdu hyR hxv
  have u2 : xiRel S a m (xiU S a m yR) = yR :=
    proj_unique Ru hdu hyR (xi_isProj hSc Ru a m _ (xiU S a m yR) hur huc
      (fun j hj => xiU_system hSc Ru a m _ yR hyR hur huc j hj))
  have u3 : etaRel S r q yv = yLR := proj_unique Rl hdl hyL hyv
  have u4 : etaRel S r q (etaU S r q yLR) = yLR :=
    proj_unique Rl hdl hyL (eta_isProj hSc Rl r q _ (etaU S r q yLR) hlr hlc
      (fun i hi => etaU_system hSc Rl r q _ yLR hyL hlr hlc i hi))
  have eX : PowerSeries.coeff 0 (Ru.numer r yR) = (capXNu (srcRows S) xv a m).coeff 0 := by
    rw [numer_coeff_xiU hSc Ru r a m hma yR hur 0, capXNu_coeff_zero (S := S) a m
      (xiU S a m yR), capXNu_coeff_zero (S := S) a m xv, u2, u1]
  have eY : PowerSeries.coeff 0 (Rl.numer r yLR) =
      (capYNu (srcCols S) (span S : ℤ) yv a m).coeff 0 := by
    have t := numer_coeff_etaU hSc Rl r q m (by omega) yLR hlr 0
    rw [show m - (r : ℤ) = a by omega] at t
    rw [t, capYNu_coeff_zero (S := S) r q a m (by omega) (by omega) (etaU S r q yLR),
      capYNu_coeff_zero (S := S) r q a m (by omega) (by omega) yv, u4, u3]
  have E := h3 0 (by simp; omega)
  simp only [Polynomial.mul_coeff_zero] at E
  have c1 : ((rightBase (srcRows S) (srcCols S) a).map nuScaleK).coeff 0 = 1 := by
    rw [Polynomial.coeff_map, rightBase_coeff_zero _ _ (fun j => srcCols_pos hSc j), map_one]
  have c2 : ((leftBase (srcRows S) (srcCols S) (span S : ℤ) a).map nuScaleK).coeff 0 = 1 := by
    rw [Polynomial.coeff_map, leftBase_coeff_zero _ _ _ (fun i => srcRows_lt_span hSc i), map_one]
  rw [c1, c2] at E
  rw [eX, eY]
  linear_combination -E

end SkewRibbonPeriod.Response
