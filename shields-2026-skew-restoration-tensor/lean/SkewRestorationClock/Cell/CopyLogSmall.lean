/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyLogSmall.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cell.CopyFSmall
import SkewRestorationClock.Compensation.Comp2LogDeriv

/-!
# Series congruences modulo `f` and their logarithmic derivatives

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`): "Differentiate this congruence logarithmically with the positive
driver `z^p u`."

`RegSer f A`: every coefficient of `A` lies in `Λ_{(f)}`; `SmallTo f d A`: the coefficients of `A`
of degree `≤ d` lie in `f Λ_{(f)}` (`Grid.SmallSeries`).  `log_deriv_small`: if `A - B` is
`SmallTo f d`, with `A, B` `RegSer` of constant term `1`, and `D` is a `Λ`-derivation tangent to the
normal (`D f` small at `f`), then `A⁻¹ D A - B⁻¹ D B` is `SmallTo f d`; this is
`Compensation.logDeriv_congr_tan` for series regular in every degree.  `D f = 0` is the case
`log_deriv_small_of_eq_zero`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries
  SkewRestorationClock.Compensation SkewRestorationClock.Grid

variable {f : Lambda}

/-- The coefficients through degree `d` lie in `Λ_{(f)}` (`Grid.LocSeries`). -/
def RegSer (f : Lambda) (d : ℕ) (A : LambdaField⟦X⟧) : Prop := LocSeries f d A

/-- The coefficients of degree `≤ d` lie in `f Λ_{(f)}`. -/
def SmallTo (f : Lambda) (d : ℕ) (A : LambdaField⟦X⟧) : Prop := ∀ k, k ≤ d → FSmall f (coeff k A)

/-- **The logarithmic derivative of a congruence modulo `f`** along a local direction tangent to
the normal (`D f` small at `f`). -/
theorem log_deriv_small (hf : Prime f) {A B : LambdaField⟦X⟧} {d : ℕ} (hA : RegSer f d A)
    (hB : RegSer f d B) (hA0 : constantCoeff A = 1) (hB0 : constantCoeff B = 1)
    (hAB : SmallTo f d (A - B)) (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : FSmall f (D (algebraMap Lambda LambdaField f))) :
    SmallTo f d (A⁻¹ * SkewRestorationClock.Operators.serD D A -
      B⁻¹ * SkewRestorationClock.Operators.serD D B) :=
  logDeriv_congr_tan hf D hloc hD hA0 hB0 hA hB hAB

/-- The case `D f = 0`. -/
theorem log_deriv_small_of_eq_zero (hf : Prime f) {A B : LambdaField⟦X⟧} {d : ℕ}
    (hA : RegSer f d A) (hB : RegSer f d B) (hA0 : constantCoeff A = 1) (hB0 : constantCoeff B = 1)
    (hAB : SmallTo f d (A - B)) (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : D (algebraMap Lambda LambdaField f) = 0) :
    SmallTo f d (A⁻¹ * SkewRestorationClock.Operators.serD D A -
      B⁻¹ * SkewRestorationClock.Operators.serD D B) :=
  log_deriv_small hf hA hB hA0 hB0 hAB D hloc (by rw [hD]; exact FSmall.zero hf)

end SkewRestorationClock.Windows
