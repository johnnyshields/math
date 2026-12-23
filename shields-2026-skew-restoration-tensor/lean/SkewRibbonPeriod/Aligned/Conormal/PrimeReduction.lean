-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/PrimeReduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/PrimeReduction.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/PrimeReduction.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.PivotLow

/-!
# Reduction modulo a high prime is injective on the low field

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): "The high
prime has an independent fresh pivot, so reduction modulo that prime is injective on this field.
The identity is therefore an exact truncated low identity."

If `P` involves a generator `h_d` and `a` uses only generators in a set `T` not containing `d`,
then `P ∣ a` forces `a = 0` (`eq_zero_of_dvd_of_fresh`).  Hence two elements of the subalgebra
supported on `T` that agree modulo `P` are equal (`eq_of_dvd_sub_of_fresh`), and the same holds
for cleared fractions `a/c ≡ a'/c'` with `c, c'` also supported on `T`
(`eq_of_cross_dvd_of_fresh`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- A polynomial involving a fresh generator divides no nonzero polynomial without it. -/
theorem eq_zero_of_dvd_of_fresh {P a : Lambda} {T : Set ℕ+} {d : ℕ+} (hd : d ∈ P.vars)
    (hdT : d ∉ T) (ha : a ∈ supported ℚ T) (hPa : P ∣ a) : a = 0 := by
  by_contra h0
  have hP := mem_supported_of_dvd h0 ha hPa
  rw [mem_supported] at hP
  exact hdT (hP (Finset.mem_coe.2 hd))

/-- **Reduction modulo a high prime is injective on the low subalgebra.** -/
theorem eq_of_dvd_sub_of_fresh {P a b : Lambda} {T : Set ℕ+} {d : ℕ+} (hd : d ∈ P.vars)
    (hdT : d ∉ T) (ha : a ∈ supported ℚ T) (hb : b ∈ supported ℚ T) (hPab : P ∣ a - b) :
    a = b :=
  sub_eq_zero.mp (eq_zero_of_dvd_of_fresh hd hdT (Subalgebra.sub_mem _ ha hb) hPab)

/-- Reduction modulo a high prime is injective on fractions of the low subalgebra. -/
theorem eq_of_cross_dvd_of_fresh {P a a' c c' : Lambda} {T : Set ℕ+} {d : ℕ+} (hd : d ∈ P.vars)
    (hdT : d ∉ T) (ha : a ∈ supported ℚ T) (ha' : a' ∈ supported ℚ T)
    (hc : c ∈ supported ℚ T) (hc' : c' ∈ supported ℚ T) (h : P ∣ a * c' - a' * c) :
    a * c' = a' * c :=
  eq_of_dvd_sub_of_fresh hd hdT (Subalgebra.mul_mem _ ha hc') (Subalgebra.mul_mem _ ha' hc) h

end SkewRibbonPeriod
