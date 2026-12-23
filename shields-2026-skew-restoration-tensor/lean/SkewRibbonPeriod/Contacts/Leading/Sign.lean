-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Sign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Sign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Sign.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Feasible
import SkewRibbonPeriod.Contacts.Leading.Numerator
import SkewRibbonPeriod.Contacts.Directional

/-!
# The common sign of the products `A_z G_z`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-leading`, `eq:contact-cramer-signs`, `eq:contact-numerator-boards`).

If `a d` and `g d` are the signed sorted numerators `(-1)^p s` of boards whose signs `(-1)^η s`
are positive, and `d` is a nonvanishing sorted determinant with the same property, then `a g` has
the sign `(-1)^{pA + pG + ηA + ηG}` (`sign_core`).  That exponent has one parity for all `z`
between the contacts (`N_parity`, from `Eexp_mod`), so all products `A_z G_z` share one sign.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

theorem sign_core {a g d sA sG : ℝ} {pA pG ηA ηG : ℕ} (had : a * d = (-1) ^ pA * sA)
    (hgd : g * d = (-1) ^ pG * sG) (hA : 0 < (-1 : ℝ) ^ ηA * sA)
    (hG : 0 < (-1 : ℝ) ^ ηG * sG) (hd : d ≠ 0) :
    0 < (-1 : ℝ) ^ (pA + pG + ηA + ηG) * (a * g) ∧ a ≠ 0 ∧ g ≠ 0 := by
  have hd2 : 0 < d * d := mul_self_pos.mpr hd
  have key : (-1 : ℝ) ^ (pA + pG + ηA + ηG) * (a * g) * (d * d) =
      ((-1 : ℝ) ^ ηA * sA) * ((-1 : ℝ) ^ ηG * sG) := by
    have e : a * g * (d * d) = (a * d) * (g * d) := by ring
    have s1 : ((-1 : ℝ) ^ pA) * ((-1 : ℝ) ^ pA) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have s2 : ((-1 : ℝ) ^ pG) * ((-1 : ℝ) ^ pG) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    calc (-1 : ℝ) ^ (pA + pG + ηA + ηG) * (a * g) * (d * d)
        = (-1 : ℝ) ^ (pA + pG + ηA + ηG) * ((a * d) * (g * d)) := by rw [mul_assoc, e]
      _ = (-1 : ℝ) ^ (pA + pG + ηA + ηG) * (((-1) ^ pA * sA) * ((-1) ^ pG * sG)) := by
          rw [had, hgd]
      _ = (((-1 : ℝ) ^ pA * (-1) ^ pA) * ((-1) ^ pG * (-1) ^ pG)) *
            (((-1 : ℝ) ^ ηA * sA) * ((-1 : ℝ) ^ ηG * sG)) := by
          simp only [pow_add]; ring
      _ = _ := by rw [s1, s2]; ring
  have hpos : 0 < (-1 : ℝ) ^ (pA + pG + ηA + ηG) * (a * g) * (d * d) := by
    rw [key]; exact mul_pos hA hG
  have h1 : 0 < (-1 : ℝ) ^ (pA + pG + ηA + ηG) * (a * g) := (mul_pos_iff_of_pos_right hd2).mp hpos
  refine ⟨h1, ?_, ?_⟩
  · rintro rfl
    simp at h1
  · rintro rfl
    simp at h1

section Uniform

variable {I0 C0 : Finset ℤ} {t r z : ℤ}

theorem card_numA_fst (hz : z ∉ I0) :
    (numA I0 C0 t z).1.card = if t ∈ I0 then I0.card else I0.card + 1 := by
  unfold numA
  by_cases ht : t ∈ I0
  · have hz' : z ∉ I0.erase t := fun h => hz (mem_of_mem_erase h)
    simp only [ht, ↓reduceIte]
    rw [card_insert_of_notMem hz', card_erase_of_mem ht]
    have := card_pos.mpr ⟨t, ht⟩
    omega
  · simp only [ht, ↓reduceIte]
    rw [card_insert_of_notMem hz]

theorem card_numG_fst (hrI : r ∉ I0) :
    (numG I0 C0 r z).1.card = if r ∈ C0 then I0.card else I0.card + 1 := by
  unfold numG
  by_cases hr : r ∈ C0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    rw [card_insert_of_notMem hrI]

/-- All products `a_z g_z` share one nonzero sign. -/
theorem sign_uniform (hCt : t ∉ C0) (hrI : r ∉ I0) (Zs : Finset ℤ)
    (hZ : ∀ z ∈ Zs, t < z ∧ z < r ∧ z ∉ I0 ∧ z ∉ C0) (hr : ℤ → ℝ) (d : ℝ) (a g : ℤ → ℝ)
    (hfA : ∀ z ∈ Zs, Feas (numA I0 C0 t z).1 (numA I0 C0 t z).2)
    (hfG : ∀ z ∈ Zs, Feas (numG I0 C0 r z).1 (numG I0 C0 r z).2)
    (hd : 0 < (-1 : ℝ) ^ seta I0 C0 * d)
    (hAid : ∀ z ∈ Zs, a z * d = (-1) ^ pA I0 C0 t z *
      sdet hr (numA I0 C0 t z).1 (numA I0 C0 t z).2)
    (hGid : ∀ z ∈ Zs, g z * d = (-1) ^ pG I0 C0 r z *
      sdet hr (numG I0 C0 r z).1 (numG I0 C0 r z).2)
    (hpA : ∀ z ∈ Zs, 0 < (-1 : ℝ) ^ seta (numA I0 C0 t z).1 (numA I0 C0 t z).2 *
      sdet hr (numA I0 C0 t z).1 (numA I0 C0 t z).2)
    (hpG : ∀ z ∈ Zs, 0 < (-1 : ℝ) ^ seta (numG I0 C0 r z).1 (numG I0 C0 r z).2 *
      sdet hr (numG I0 C0 r z).1 (numG I0 C0 r z).2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ Zs, 0 < σ * (a z * g z) ∧ a z ≠ 0 ∧ g z ≠ 0 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
  set N : ℤ → ℕ := fun z => pA I0 C0 t z + pG I0 C0 r z +
    seta (numA I0 C0 t z).1 (numA I0 C0 t z).2 + seta (numG I0 C0 r z).1 (numG I0 C0 r z).2
    with hN
  have hcore : ∀ z ∈ Zs, 0 < (-1 : ℝ) ^ N z * (a z * g z) ∧ a z ≠ 0 ∧ g z ≠ 0 := fun z hz =>
    sign_core (hAid z hz) (hGid z hz) (hpA z hz) (hpG z hz) hd0
  obtain ⟨K, hK⟩ := Eexp_mod hCt hrI
  have hmod : ∀ z ∈ Zs, ∀ z' ∈ Zs, N z % 2 = N z' % 2 := by
    intro z hz z' hz'
    obtain ⟨h1, h2, h3, h4⟩ := hZ z hz
    obtain ⟨h1', h2', h3', h4'⟩ := hZ z' hz'
    have eA := seta_add_tri (R := (numA I0 C0 t z).1) (C := (numA I0 C0 t z).2) rfl
      (hfA z hz).1 (hfA z hz).2
    have eG := seta_add_tri (R := (numG I0 C0 r z).1) (C := (numG I0 C0 r z).2) rfl
      (hfG z hz).1 (hfG z hz).2
    have eA' := seta_add_tri (R := (numA I0 C0 t z').1) (C := (numA I0 C0 t z').2) rfl
      (hfA z' hz').1 (hfA z' hz').2
    have eG' := seta_add_tri (R := (numG I0 C0 r z').1) (C := (numG I0 C0 r z').2) rfl
      (hfG z' hz').1 (hfG z' hz').2
    have cA : (numA I0 C0 t z).1.card = (numA I0 C0 t z').1.card := by
      rw [card_numA_fst h3, card_numA_fst h3']
    have cG : (numG I0 C0 r z).1.card = (numG I0 C0 r z').1.card := by
      rw [card_numG_fst hrI, card_numG_fst hrI]
    rw [cA] at eA
    rw [cG] at eG
    have k1 := hK z h1 h2 h3 h4
    have k2 := hK z' h1' h2' h3' h4'
    unfold Eexp at k1 k2
    simp only [hN]
    omega
  rcases Zs.eq_empty_or_nonempty with he | ⟨z0, hz0⟩
  · exact ⟨1, Or.inl rfl, by simp [he]⟩
  · refine ⟨(-1) ^ N z0, ?_, fun z hz => ?_⟩
    · rcases neg_one_pow_eq_or ℝ (N z0) with h | h <;> simp [h]
    · have e : (-1 : ℝ) ^ N z0 = (-1) ^ N z := by
        rw [neg_one_pow_eq_pow_mod_two, hmod z0 hz0 z hz, ← neg_one_pow_eq_pow_mod_two]
      rw [e]
      exact hcore z hz

theorem sortSign_eq_pow (r t z : ℤ) : sortSign r t z = (-1 : ℝ) ^ sgn2 r t z := by
  unfold sortSign sgn2
  split_ifs <;> simp

/-- All products `a_z g_z` have the sign `σ · sortSign` for one `σ`, for labels off the
contacts. -/
theorem sign_uniform' (hCt : t ∉ C0) (hrI : r ∉ I0) (Zs : Finset ℤ)
    (hZ : ∀ z ∈ Zs, z ≠ t ∧ z ≠ r ∧ z ∉ I0 ∧ z ∉ C0) (hr : ℤ → ℝ) (d : ℝ) (a g : ℤ → ℝ)
    (hfA : ∀ z ∈ Zs, Feas (numA I0 C0 t z).1 (numA I0 C0 t z).2)
    (hfG : ∀ z ∈ Zs, Feas (numG I0 C0 r z).1 (numG I0 C0 r z).2)
    (hd : 0 < (-1 : ℝ) ^ seta I0 C0 * d)
    (hAid : ∀ z ∈ Zs, a z * d = (-1) ^ pA I0 C0 t z *
      sdet hr (numA I0 C0 t z).1 (numA I0 C0 t z).2)
    (hGid : ∀ z ∈ Zs, g z * d = (-1) ^ pG I0 C0 r z *
      sdet hr (numG I0 C0 r z).1 (numG I0 C0 r z).2)
    (hpA : ∀ z ∈ Zs, 0 < (-1 : ℝ) ^ seta (numA I0 C0 t z).1 (numA I0 C0 t z).2 *
      sdet hr (numA I0 C0 t z).1 (numA I0 C0 t z).2)
    (hpG : ∀ z ∈ Zs, 0 < (-1 : ℝ) ^ seta (numG I0 C0 r z).1 (numG I0 C0 r z).2 *
      sdet hr (numG I0 C0 r z).1 (numG I0 C0 r z).2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ Zs, 0 < σ * (sortSign r t z * (a z * g z)) ∧ a z ≠ 0 ∧ g z ≠ 0 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨K, hK⟩ := Eexp_mod' hCt hrI
  set cA0 : ℕ := if t ∈ I0 then I0.card else I0.card + 1 with hcA0
  set cG0 : ℕ := if r ∈ C0 then I0.card else I0.card + 1 with hcG0
  set K' : ℕ := K + tri cA0 + tri cG0 with hK'
  refine ⟨(-1) ^ K', by rcases neg_one_pow_eq_or ℝ K' with h | h <;> simp [h], fun z hz => ?_⟩
  obtain ⟨hzt, hzr, hzI, hzC⟩ := hZ z hz
  have hcore := sign_core (hAid z hz) (hGid z hz) (hpA z hz) (hpG z hz) hd0
  have eA := seta_add_tri (R := (numA I0 C0 t z).1) (C := (numA I0 C0 t z).2) rfl
    (hfA z hz).1 (hfA z hz).2
  have eG := seta_add_tri (R := (numG I0 C0 r z).1) (C := (numG I0 C0 r z).2) rfl
    (hfG z hz).1 (hfG z hz).2
  rw [card_numA_fst hzI, ← hcA0] at eA
  rw [card_numG_fst hrI, ← hcG0] at eG
  have k1 := hK z hzt hzr hzI hzC
  unfold Eexp at k1
  have hN : (pA I0 C0 t z + pG I0 C0 r z +
      seta (numA I0 C0 t z).1 (numA I0 C0 t z).2 +
      seta (numG I0 C0 r z).1 (numG I0 C0 r z).2) % 2 = (K' + sgn2 r t z) % 2 := by
    simp only [hK']
    omega
  have e : (-1 : ℝ) ^ (pA I0 C0 t z + pG I0 C0 r z +
      seta (numA I0 C0 t z).1 (numA I0 C0 t z).2 +
      seta (numG I0 C0 r z).1 (numG I0 C0 r z).2) = (-1) ^ K' * sortSign r t z := by
    rw [neg_one_pow_eq_pow_mod_two, hN, ← neg_one_pow_eq_pow_mod_two, sortSign_eq_pow, pow_add]
  obtain ⟨h1, h2, h3⟩ := hcore
  rw [e] at h1
  refine ⟨by linarith [h1], h2, h3⟩

end Uniform

end Contacts

end SkewRibbonPeriod
