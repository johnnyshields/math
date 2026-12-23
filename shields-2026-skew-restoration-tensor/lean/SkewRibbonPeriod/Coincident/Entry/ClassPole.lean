-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/ClassPole.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/ClassPole.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/ClassPole.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.PoleOrder

/-!
# The class prime as the residue variable

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`, `lem:coincident-reader`): "Fix any connected
span-`u` component prime `f = c_f h_u + d_f`.  Localize `c_f ≠ 0` and set `f = ε`, so
`h_u = (ε - d_f) / c_f`."

Over a field `F` and an element `h` of an `F`-field `K`, transcendental over `F`, put
`φ = c h + d` with `c ≠ 0`.  Then `φ` is transcendental (`transcendental_affine`), `h` is
`(φ - d) / c` (`affine_inv`), every polynomial in `h` over `F` is regular at `φ = 0` with residue
its value at `h = -d / c` (`isRegAt_aeval_affine`, `resAt_aeval_affine`), and a polynomial with
nonzero value there is a `φ`-unit.

Sorry-free.
-/

namespace SkewRibbonPeriod.PoleOrder

open Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {h : K} {c d : F}

theorem affine_inv (hc : c ≠ 0) :
    h = aeval (algebraMap F K c * h + algebraMap F K d) (C c⁻¹ * (X - C d)) := by
  simp only [map_mul, aeval_C, map_sub, aeval_X, add_sub_cancel_right]
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

/-- **A polynomial in `h` is regular at `φ = c h + d`.** -/
theorem isRegAt_aeval_affine (hc : c ≠ 0) (P : F[X]) :
    IsRegAt (F := F) (algebraMap F K c * h + algebraMap F K d) (aeval h P) := by
  refine ⟨P.comp (C c⁻¹ * (X - C d)), 1, by simp, ?_⟩
  rw [map_one, mul_one, aeval_comp, ← affine_inv hc]

/-- **The residue of a polynomial in `h` at `φ = c h + d`** is its value at `h = -d / c`. -/
theorem resAt_aeval_affine (hh : Transcendental F h) (hc : c ≠ 0) (P : F[X]) :
    resAt (F := F) (algebraMap F K c * h + algebraMap F K d) (aeval h P) =
      P.eval (-(d / c)) := by
  have hε := transcendental_affine (d := d) hh hc
  rw [resAt_eq hε (P := P.comp (C c⁻¹ * (X - C d))) (Q := 1) (by simp)
    (by rw [map_one, mul_one, aeval_comp, ← affine_inv hc])]
  simp [eval_comp, div_eq_inv_mul]

end SkewRibbonPeriod.PoleOrder
