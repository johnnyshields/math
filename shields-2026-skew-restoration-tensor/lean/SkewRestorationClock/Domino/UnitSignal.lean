/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/UnitSignal.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.EulerCoord
import SkewRestorationClock.Domino.TildeAtExp

/-!
# The finite signal `U` of a strip of either kind

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): the signal `u` with the unit restored at `0`.

The finite signal `U` of a strip has `U_0 = 1` (`coeff_zero_anyU`), homogeneous evaluable
coefficients (`goodSeries_anyU`), `eulerF (U_n) = n U_n` (`eulerF_coeff_anyU`), and for `n < 2p`
`U_n = a û_n`; hence `û_1 / û_0 = U_1` (`uone_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {p : ℕ}

theorem coeff_zero_anyU (S : AnyStrip LambdaField p jtSeries) : coeff 0 S.U = 1 := by
  cases S with
  | inp S =>
    show coeff 0 (unitU S.m S.Lf jtSeries) = 1
    rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_unitU S.hLf S.h0
  | out S =>
    show coeff 0 (unitU S.m S.Lf jtSeries) = 1
    rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_unitU S.hLf S.h0

theorem goodSeries_anyU (S : AnyStrip LambdaField p jtSeries) : GoodSeries S.U := by
  cases S with
  | inp S => exact goodSeries_unitU S.hLf
  | out S => exact goodSeries_unitU S.hLf

theorem eulerF_coeff_anyU (hp : 2 ≤ p) (S : AnyStrip LambdaField p jtSeries) {k : ℕ} (hk : k < p) :
    eulerF (coeff k S.U) = (k : LambdaField) * coeff k S.U := by
  cases S with
  | inp S => exact eulerF_coeff_unitU S.hLf (by have := S.hm; omega)
  | out S => exact eulerF_coeff_unitU S.hLf (by have := S.hm; omega)

theorem uone_eq (hp : 2 ≤ p) (S : AnyStrip LambdaField p jtSeries) :
    coeff 1 S.û * (coeff 0 S.û)⁻¹ = coeff 1 S.U := by
  have ha := S.a_ne (by omega)
  have h0 := S.U_eq (by omega) 0 (by omega)
  have h1 := S.U_eq (by omega) 1 (by omega)
  rw [coeff_zero_anyU] at h0
  have hu0 : coeff 0 S.û = S.a⁻¹ := by
    field_simp; linear_combination -h0
  rw [hu0, inv_inv]
  have : coeff 1 S.û = S.a⁻¹ * coeff 1 S.U := by
    field_simp; linear_combination -h1
  rw [this]; field_simp

end SkewRestorationClock.Domino
