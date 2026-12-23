/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Order.lean (neutral strip)
import SkewRestorationClock.Domino.Frequencies
import Mathlib.RingTheory.LaurentSeries

/-!
# Laurent series orders of the transformed matrix

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, the transformed matrices `(d_{ij})`, `eq:skew`, `eq:twist`).

`tSeries D i j` is the entry `d_{ij}` of the transformed matrix as a Laurent series in `s`
(`t = s^p`).  Its order is at least `1 - p`, and a position is red exactly when the series is
nonzero of order at most zero.  `twist` derives `eq:twist`, `f_a(-u) = -ζ^{(a-w)u} f_a(u)`, from
the skew law `eq:skew` at degree `-a` with weights `λ_i = ζ^{-iw}`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries Finset

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} {ζ : L}

/-- The entry `d_{ij}` of the transformed matrix of the phase matrix `D`, as a Laurent
series in `s`. -/
noncomputable def tSeries (p : ℕ) (ζ : L) (D : Fin p → Fin p → K⟦X⟧) (i j : ℕ) :
    LaurentSeries L :=
  HahnSeries.ofSuppBddBelow (tCoeff p ζ D i j) ⟨1 - p, fun e he => by
    by_contra h
    exact he (tCoeff_eq_zero_of_lt D i j (by omega))⟩

theorem coeff_tSeries (D : Fin p → Fin p → K⟦X⟧) (i j : ℕ) (e : ℤ) :
    (tSeries p ζ D i j).coeff e = tCoeff p ζ D i j e := by
  exact congrFun HahnSeries.coeff_ofSuppBddBelow e

/-- The order of a nonzero entry of the transformed matrix is at least `1 - p`. -/
theorem one_sub_le_order {D : Fin p → Fin p → K⟦X⟧} {i j : ℕ}
    (h : tSeries p ζ D i j ≠ 0) : 1 - (p : ℤ) ≤ (tSeries p ζ D i j).order := by
  rw [HahnSeries.le_order_iff_forall h]
  intro e he
  rw [coeff_tSeries]
  exact tCoeff_eq_zero_of_lt D i j he

/-- A position is red exactly when the entry is nonzero of order at most zero. -/
theorem isRed_iff_order (D : Fin p → Fin p → K⟦X⟧) (i j : ℕ) :
    IsRed p ζ D i j ↔ tSeries p ζ D i j ≠ 0 ∧ (tSeries p ζ D i j).order ≤ 0 := by
  constructor
  · rintro ⟨a, ha, hne⟩
    have hc : (tSeries p ζ D i j).coeff (-(a : ℤ)) ≠ 0 := by rwa [coeff_tSeries]
    exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc,
      (HahnSeries.order_le_of_coeff_ne_zero hc).trans (by omega)⟩
  · rintro ⟨hne, hord⟩
    have h1 := one_sub_le_order hne
    refine ⟨(-(tSeries p ζ D i j).order).toNat, by omega, ?_⟩
    have : -(((-(tSeries p ζ D i j).order).toNat : ℕ) : ℤ) = (tSeries p ζ D i j).order := by omega
    rw [this, ← coeff_tSeries]
    exact fun h => hne (HahnSeries.coeff_order_eq_zero.mp h)

/-- **`eq:twist`.**  Let the degree `-a` coefficients `F i j` of the transformed matrix have the
form `ζ^{-ja} f(i - j)` and satisfy the skew law with weights `ζ^{-iw}`.  Then
`f(-u) = -ζ^{(a-w)u} f(u)` for every integer `u`. -/
theorem twist (hζ : ζ ≠ 0) (a w : ℕ) (f : ℤ → L) (F : ℕ → ℕ → L)
    (hform : ∀ i j : ℕ, F i j = (ζ ^ (j * a))⁻¹ * f ((i : ℤ) - j))
    (hskew : ∀ i j : ℕ, (ζ ^ (i * w))⁻¹ * F i j + (ζ ^ (j * w))⁻¹ * F j i = 0) (u : ℤ) :
    f (-u) = -(ζ ^ (((a : ℤ) - w) * u) * f u) := by
  obtain ⟨i, j, hij⟩ : ∃ i j : ℕ, (i : ℤ) - j = u :=
    ⟨u.toNat, (-u).toNat, by omega⟩
  subst hij
  have h := hskew i j
  rw [hform, hform] at h
  have hneg : -((i : ℤ) - j) = (j : ℤ) - i := by ring
  rw [hneg]
  have hexp : ((a : ℤ) - w) * ((i : ℤ) - j) =
      ((a * i + w * j : ℕ) : ℤ) - ((a * j + w * i : ℕ) : ℤ) := by
    push_cast; ring
  rw [hexp, zpow_sub₀ hζ, zpow_natCast, zpow_natCast]
  have h1 : ζ ^ (i * w) ≠ 0 := pow_ne_zero _ hζ
  have h2 : ζ ^ (j * w) ≠ 0 := pow_ne_zero _ hζ
  have h3 : ζ ^ (i * a) ≠ 0 := pow_ne_zero _ hζ
  have h4 : ζ ^ (j * a) ≠ 0 := pow_ne_zero _ hζ
  have e1 : ζ ^ (a * i + w * j) = ζ ^ (i * a) * ζ ^ (j * w) := by rw [← pow_add]; ring_nf
  have e2 : ζ ^ (a * j + w * i) = ζ ^ (j * a) * ζ ^ (i * w) := by rw [← pow_add]; ring_nf
  rw [e1, e2]
  field_simp
  field_simp at h
  linear_combination h

end SkewRestorationClock.Domino
