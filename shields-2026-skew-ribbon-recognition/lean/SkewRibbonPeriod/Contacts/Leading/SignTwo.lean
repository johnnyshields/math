-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/SignTwo.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Contacts.Leading.Sign

/-!
# The common sign of products of forcing coefficients from two different anchor pairs

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `eq:contact-cramer-signs`) as used by `lem:column-extension`.

`sign_two` is `sign_uniform` for an `A`-type coefficient with anchors `(I₁, C₁, t₁)` and a
`G`-type coefficient with anchors `(I₂, C₂, r₂)`, each divided by its own anchor determinant: the
sign of `a_z g_z` is `σ` times the parity of the count `#{I₁ > z} + #{C₁ < z} + #{I₂ > z} +
#{C₂ > z}`, which the caller shows is constant.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

theorem sign_core2 {a g d1 d2 sA sG : ℝ} {pA pG ηA ηG η1 η2 : ℕ} (had : a * d1 = (-1) ^ pA * sA)
    (hgd : g * d2 = (-1) ^ pG * sG) (hA : 0 < (-1 : ℝ) ^ ηA * sA)
    (hG : 0 < (-1 : ℝ) ^ ηG * sG) (h1 : 0 < (-1 : ℝ) ^ η1 * d1) (h2 : 0 < (-1 : ℝ) ^ η2 * d2) :
    0 < (-1 : ℝ) ^ (pA + pG + ηA + ηG + η1 + η2) * (a * g) ∧ a ≠ 0 ∧ g ≠ 0 := by
  have hd1 : d1 ≠ 0 := by rintro rfl; simp at h1
  have hd2 : d2 ≠ 0 := by rintro rfl; simp at h2
  have hsq : 0 < (d1 * d2) * (d1 * d2) := mul_self_pos.mpr (mul_ne_zero hd1 hd2)
  have s1 : ((-1 : ℝ) ^ pA) * ((-1 : ℝ) ^ pA) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have s2 : ((-1 : ℝ) ^ pG) * ((-1 : ℝ) ^ pG) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have key1 : (-1 : ℝ) ^ (pA + pG + ηA + ηG) * (a * g) * (d1 * d2) =
      ((-1 : ℝ) ^ ηA * sA) * ((-1 : ℝ) ^ ηG * sG) := by
    have e : a * g * (d1 * d2) = (a * d1) * (g * d2) := by ring
    calc (-1 : ℝ) ^ (pA + pG + ηA + ηG) * (a * g) * (d1 * d2)
        = (-1 : ℝ) ^ (pA + pG + ηA + ηG) * ((a * d1) * (g * d2)) := by rw [mul_assoc, e]
      _ = (-1 : ℝ) ^ (pA + pG + ηA + ηG) * (((-1) ^ pA * sA) * ((-1) ^ pG * sG)) := by
          rw [had, hgd]
      _ = (((-1 : ℝ) ^ pA * (-1) ^ pA) * ((-1) ^ pG * (-1) ^ pG)) *
            (((-1 : ℝ) ^ ηA * sA) * ((-1 : ℝ) ^ ηG * sG)) := by
          simp only [pow_add]; ring
      _ = _ := by rw [s1, s2]; ring
  have p1 : 0 < (-1 : ℝ) ^ (pA + pG + ηA + ηG) * (a * g) * (d1 * d2) := by
    rw [key1]; exact mul_pos hA hG
  have p2 : 0 < (-1 : ℝ) ^ (η1 + η2) * (d1 * d2) := by
    rw [pow_add]
    have := mul_pos h1 h2
    calc (0 : ℝ) < ((-1 : ℝ) ^ η1 * d1) * ((-1 : ℝ) ^ η2 * d2) := this
      _ = _ := by ring
  have p3 : 0 < (-1 : ℝ) ^ (pA + pG + ηA + ηG + η1 + η2) * (a * g) * ((d1 * d2) * (d1 * d2)) := by
    have := mul_pos p1 p2
    calc (0 : ℝ) < ((-1 : ℝ) ^ (pA + pG + ηA + ηG) * (a * g) * (d1 * d2)) *
          ((-1 : ℝ) ^ (η1 + η2) * (d1 * d2)) := this
      _ = _ := by
        have : (pA + pG + ηA + ηG + η1 + η2) = (pA + pG + ηA + ηG) + (η1 + η2) := by ring
        rw [this, pow_add]; ring
  have h3 := (mul_pos_iff_of_pos_right hsq).mp p3
  refine ⟨h3, ?_, ?_⟩
  · rintro rfl
    simp at h3
  · rintro rfl
    simp at h3

variable {I1 C1 I2 C2 : Finset ℤ} {t1 r2 : ℤ}

/-- Sign uniformity for two anchor pairs with a constant count parity. -/
theorem sign_two (hCt : t1 ∉ C1) (hrI : r2 ∉ I2) (Zs : Finset ℤ)
    (hZ : ∀ z ∈ Zs, t1 < z ∧ z < r2 ∧ z ∉ I1 ∧ z ∉ C2)
    (hcount : ∃ K0 : ℕ, ∀ z ∈ Zs,
      (cG I1 z + cL C1 z + cG I2 z + cG C2 z) % 2 = K0 % 2)
    (hr : ℤ → ℝ) (d1 d2 : ℝ) (a g : ℤ → ℝ)
    (hfA : ∀ z ∈ Zs, Feas (numA I1 C1 t1 z).1 (numA I1 C1 t1 z).2)
    (hfG : ∀ z ∈ Zs, Feas (numG I2 C2 r2 z).1 (numG I2 C2 r2 z).2)
    (hd1 : 0 < (-1 : ℝ) ^ seta I1 C1 * d1) (hd2 : 0 < (-1 : ℝ) ^ seta I2 C2 * d2)
    (hAid : ∀ z ∈ Zs, a z * d1 = (-1) ^ pA I1 C1 t1 z *
      sdet hr (numA I1 C1 t1 z).1 (numA I1 C1 t1 z).2)
    (hGid : ∀ z ∈ Zs, g z * d2 = (-1) ^ pG I2 C2 r2 z *
      sdet hr (numG I2 C2 r2 z).1 (numG I2 C2 r2 z).2)
    (hpA : ∀ z ∈ Zs, 0 < (-1 : ℝ) ^ seta (numA I1 C1 t1 z).1 (numA I1 C1 t1 z).2 *
      sdet hr (numA I1 C1 t1 z).1 (numA I1 C1 t1 z).2)
    (hpG : ∀ z ∈ Zs, 0 < (-1 : ℝ) ^ seta (numG I2 C2 r2 z).1 (numG I2 C2 r2 z).2 *
      sdet hr (numG I2 C2 r2 z).1 (numG I2 C2 r2 z).2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ Zs, 0 < σ * (a z * g z) ∧ a z ≠ 0 ∧ g z ≠ 0 := by
  obtain ⟨K0, hK0⟩ := hcount
  obtain ⟨KA, hA⟩ := exp_A hCt (I0 := I1)
  obtain ⟨KG, hG⟩ := exp_G hrI (C0 := C2)
  set cA0 : ℕ := if t1 ∈ I1 then I1.card else I1.card + 1 with hcA0
  set cG0 : ℕ := if r2 ∈ C2 then I2.card else I2.card + 1 with hcG0
  set K' : ℕ := K0 + KA + KG + tri cA0 + tri cG0 + seta I1 C1 + seta I2 C2 with hK'
  refine ⟨(-1) ^ K', by rcases neg_one_pow_eq_or ℝ K' with h | h <;> simp [h], fun z hz => ?_⟩
  obtain ⟨hzt, hzr, hzI, hzC⟩ := hZ z hz
  have hcore := sign_core2 (hAid z hz) (hGid z hz) (hpA z hz) (hpG z hz) hd1 hd2
  have eA := seta_add_tri (R := (numA I1 C1 t1 z).1) (C := (numA I1 C1 t1 z).2) rfl
    (hfA z hz).1 (hfA z hz).2
  have eG := seta_add_tri (R := (numG I2 C2 r2 z).1) (C := (numG I2 C2 r2 z).2) rfl
    (hfG z hz).1 (hfG z hz).2
  rw [card_numA_fst hzI, ← hcA0] at eA
  rw [card_numG_fst hrI, ← hcG0] at eG
  have k1 := hA z hzt hzI
  have k2 := hG z hzr hzC
  have k3 := hK0 z hz
  have hN : (pA I1 C1 t1 z + pG I2 C2 r2 z + seta (numA I1 C1 t1 z).1 (numA I1 C1 t1 z).2 +
      seta (numG I2 C2 r2 z).1 (numG I2 C2 r2 z).2 + seta I1 C1 + seta I2 C2) % 2 = K' % 2 := by
    simp only [hK']
    omega
  have e : (-1 : ℝ) ^ (pA I1 C1 t1 z + pG I2 C2 r2 z +
      seta (numA I1 C1 t1 z).1 (numA I1 C1 t1 z).2 +
      seta (numG I2 C2 r2 z).1 (numG I2 C2 r2 z).2 + seta I1 C1 + seta I2 C2) = (-1) ^ K' := by
    rw [neg_one_pow_eq_pow_mod_two, hN, ← neg_one_pow_eq_pow_mod_two]
  obtain ⟨h1, h2, h3⟩ := hcore
  rw [e] at h1
  exact ⟨h1, h2, h3⟩

end Contacts

end SkewRibbonPeriod
