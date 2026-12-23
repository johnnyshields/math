/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleHprodVars
import SkewRestorationBash.Exit.SingleFaithfulAssemble

/-!
# Lifting a congruence modulo the selected prime

If a polynomial divisible by `g` equals `κ x` with `κ` and `x` involving only raws in which `g` has
degree zero, while `g` has positive degree in another raw, then the polynomial vanishes.
-/

namespace SkewRestorationBash

namespace Hprod

open SkewGluing SkewRibbonPeriod.Response MvPolynomial

theorem lift_zero {S : Finset ℕ+} {g Δ κ : Lambda} {x : LamK} (d : ℕ+) (hd : d ∉ S)
    (hgd : 1 ≤ g.degreeOf d) (hdvd : g ∣ Δ) (hκ : κ ≠ 0) (hκS : κ.vars ⊆ S)
    (hx : InVars S x) (hΔ : iota Δ = iota κ * x) : x = 0 := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨e, rfl⟩ := hdvd
  have hb' := iota_ne_zero hb0
  have h0 : iota (g * e) * iota b = iota κ * iota a := by
    calc iota (g * e) * iota b = iota κ * (iota a / iota b) * iota b := by rw [hΔ]
      _ = iota κ * iota a := by field_simp
  have h1 : g * e * b = κ * a := by
    apply IsFractionRing.injective Lambda LamK
    simpa [map_mul] using h0
  have hg0 : g ≠ 0 := by
    rintro rfl; simp at hgd
  have hrhs : (κ * a).degreeOf d = 0 :=
    Faithful.degreeOf_eq_zero_of_notMem_vars fun hm =>
      hd ((MvPolynomial.vars_mul _ _ hm |> Finset.mem_union.mp).elim (fun h => hκS h) (fun h => ha h))
  by_cases he : e = 0
  · subst he
    simp only [mul_zero, zero_mul] at h1
    have : a = 0 := (mul_eq_zero.mp h1.symm).resolve_left hκ
    simp [this]
  · exfalso
    have : 1 ≤ (g * e * b).degreeOf d := by
      rw [degreeOf_mul_eq (mul_ne_zero hg0 he) hb0, degreeOf_mul_eq hg0 he]
      omega
    rw [h1, hrhs] at this
    omega

/-- The lifting step with a prime `g` not dividing the multiplier `κ`; `κ` may involve any raws. -/
theorem lift_zero_prime {S : Finset ℕ+} {g Δ κ : Lambda} {x : LamK} (hg : Prime g) (d : ℕ+)
    (hd : d ∉ S) (hgd : 1 ≤ g.degreeOf d) (hdvd : g ∣ Δ) (hκ : ¬ g ∣ κ)
    (hx : InVars S x) (hΔ : iota Δ = iota κ * x) : x = 0 := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  have hb' := iota_ne_zero hb0
  have h0 : iota Δ * iota b = iota κ * iota a := by
    calc iota Δ * iota b = iota κ * (iota a / iota b) * iota b := by rw [hΔ]
      _ = iota κ * iota a := by field_simp
  have h1 : Δ * b = κ * a := by
    apply IsFractionRing.injective Lambda LamK
    simpa [map_mul] using h0
  have hga : g ∣ κ * a := by rw [← h1]; exact dvd_mul_of_dvd_left hdvd b
  have hga' : g ∣ a := (hg.dvd_or_dvd hga).resolve_left hκ
  obtain ⟨f, rfl⟩ := hga'
  have hg0 : g ≠ 0 := hg.ne_zero
  have hrhs : (g * f).degreeOf d = 0 :=
    Faithful.degreeOf_eq_zero_of_notMem_vars fun hm => hd (ha hm)
  by_cases hf : f = 0
  · subst hf; simp
  · exfalso
    rw [degreeOf_mul_eq hg0 hf] at hrhs
    omega

end Hprod

end SkewRestorationBash
