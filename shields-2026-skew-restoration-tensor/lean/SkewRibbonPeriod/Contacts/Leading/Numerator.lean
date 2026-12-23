-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Numerator.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Numerator.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Numerator.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Anchor
import SkewRibbonPeriod.Contacts.Leading.Sorted

/-!
# The forcing coefficient times the anchor determinant is a signed sorted numerator

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-leading`, `eq:contact-numerator-boards`,
`eq:contact-cramer-signs`).

For the contact system with entries `h_{a-b}`, `A_z · det D` is `(-1)^{pA}` times the determinant
of the sorted board `numA`: the label `z` is inserted among the anchor rows and the contact column
among the anchor columns, or, when the contact column is itself an anchor row, `z` replaces it.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Matrix Finset

variable (hr : ℤ → ℝ) (Rw Cl : Finset ℤ) (ρ τ : ℤ) {n : ℕ}
  (hA : (anchorRows Rw Cl ρ τ).card = n) (hB : (anchorCols Rw Cl ρ τ).card = n)

include hA hB in
theorem forcing_mul_det
    (hdet : (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB).det ≠ 0) {z : ℤ}
    (hz : z ∉ anchorRows Rw Cl ρ τ) :
    labelForcing (fun a b => hr (a - b)) Rw Cl ρ τ
        (anchorDinv (fun a b => hr (a - b)) Rw Cl ρ τ hA hB) z *
        (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB).det =
      (-1) ^ pA (anchorRows Rw Cl ρ τ) (anchorCols Rw Cl ρ τ) τ z *
        sdet hr (numA (anchorRows Rw Cl ρ τ) (anchorCols Rw Cl ρ τ) τ z).1
          (numA (anchorRows Rw Cl ρ τ) (anchorCols Rw Cl ρ τ) τ z).2 := by
  classical
  have hτB : τ ∉ anchorCols Rw Cl ρ τ := fun h => (mem_anchorCols.mp h).2.1 rfl
  by_cases hτI : τ ∈ anchorRows Rw Cl ρ τ
  · have hL : labelForcing (fun a b => hr (a - b)) Rw Cl ρ τ
        (anchorDinv (fun a b => hr (a - b)) Rw Cl ρ τ hA hB) z =
        forcingOne (fun a b => hr (a - b)) Rw Cl ρ τ
          (anchorDinv (fun a b => hr (a - b)) Rw Cl ρ τ hA hB) hτI z := by
      simp [labelForcing, hτI]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 :=
      ⟨n - 1, by have := card_pos.mpr ⟨τ, hτI⟩; omega⟩
    rw [hL, forcingOne_mul_det _ Rw Cl ρ τ hA hB hdet hτI]
    set k : Fin (n' + 1) := (descEquiv _ hA).symm ⟨τ, hτI⟩ with hkdef
    have hk : desc (anchorRows Rw Cl ρ τ) hA k = τ := by
      have := desc_descEquiv_symm _ hA ⟨τ, hτI⟩
      simpa [hkdef] using this
    rw [det_bord_unit]
    have hc : ((anchorRows Rw Cl ρ τ).erase τ).card = n' := by
      rw [card_erase_of_mem hτI, hA]; rfl
    have hu : (fun s : Fin n' => desc (anchorRows Rw Cl ρ τ) hA (k.succAbove s)) =
        desc ((anchorRows Rw Cl ρ τ).erase τ) hc := by
      refine desc_unique hc ((desc_strictAnti hA).comp_strictMono (Fin.strictMono_succAbove k))
        fun i => ?_
      rw [mem_erase]
      refine ⟨fun e => Fin.succAbove_ne k i ((desc_injective hA) (e.trans hk.symm)), desc_mem hA _⟩
    have hz' : z ∉ (anchorRows Rw Cl ρ τ).erase τ := fun h => hz (mem_of_mem_erase h)
    obtain ⟨p, hpv, hp⟩ := desc_insert hc hz'
    have e : (Matrix.of (Fin.cons (fun j => (fun a b => hr (a - b)) z
        (desc (anchorCols Rw Cl ρ τ) hB j)) (fun s : Fin n' =>
          (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB) (k.succAbove s)) :
        Fin (n' + 1) → Fin (n' + 1) → ℝ)) =
        board hr (Fin.cons z (desc ((anchorRows Rw Cl ρ τ).erase τ) hc) : Fin (n' + 1) → ℤ)
          (desc (anchorCols Rw Cl ρ τ) hB) := by
      rw [← hu]
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> simp [board, anchorFin, gboard]
    rw [e, det_board_cons_left hr z _ _ p, ← hpv]
    have hc1 : (insert z ((anchorRows Rw Cl ρ τ).erase τ)).card = n' + 1 := by
      rw [card_insert_of_notMem hz', hc]
    simp only [numA, hτI, ite_true]
    rw [sdet_eq hr hc1 hB]
    have hpk : (k : ℕ) = cG (anchorRows Rw Cl ρ τ) τ := by
      have := desc_pos_eq_card hA k
      rw [hk] at this
      exact this
    have hpA : pA (anchorRows Rw Cl ρ τ) (anchorCols Rw Cl ρ τ) τ z =
        (k : ℕ) + 1 + (p : ℕ) := by
      simp only [pA, hτI, ite_true]
      rw [hpk, hp]
      rfl
    rw [hpA]
    ring
  · have hL : labelForcing (fun a b => hr (a - b)) Rw Cl ρ τ
        (anchorDinv (fun a b => hr (a - b)) Rw Cl ρ τ hA hB) z =
        forcingZero (fun a b => hr (a - b)) Rw Cl ρ τ
          (anchorDinv (fun a b => hr (a - b)) Rw Cl ρ τ hA hB) z := by
      simp [labelForcing, hτI]
    rw [hL, forcingZero_mul_det _ Rw Cl ρ τ hA hB hdet]
    obtain ⟨p, hpv, hp⟩ := desc_insert hA hz
    obtain ⟨q, hqv, hq⟩ := desc_insert hB hτB
    have e : bord (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB)
        (fun i => (fun a b => hr (a - b)) (desc (anchorRows Rw Cl ρ τ) hA i) τ)
        (fun j => (fun a b => hr (a - b)) z (desc (anchorCols Rw Cl ρ τ) hB j))
        ((fun a b => hr (a - b)) z τ) =
        board hr (Fin.cons z (desc (anchorRows Rw Cl ρ τ) hA) : Fin (n + 1) → ℤ)
          (Fin.cons τ (desc (anchorCols Rw Cl ρ τ) hB) : Fin (n + 1) → ℤ) := by
      rw [board_cons_cons]
      rfl
    rw [e, det_board_cons_cons hr z τ _ _ p q, ← hpv, ← hqv]
    have hc1 : (insert z (anchorRows Rw Cl ρ τ)).card = n + 1 := by
      rw [card_insert_of_notMem hz, hA]
    have hc2 : (insert τ (anchorCols Rw Cl ρ τ)).card = n + 1 := by
      rw [card_insert_of_notMem hτB, hB]
    simp only [numA, hτI, ite_false]
    rw [sdet_eq hr hc1 hc2]
    have hpA : pA (anchorRows Rw Cl ρ τ) (anchorCols Rw Cl ρ τ) τ z = p + q := by
      simp only [pA, hτI, ite_false, cG]
      rw [hp, hq]
    rw [hpA]

include hA hB in
/-- The transposed contact system, with entries `h_{b-a}`: the roles of the two lists swap. -/
theorem forcing_mul_det_T
    (hdet : (anchorFin (fun a b => hr (b - a)) Rw Cl ρ τ hA hB).det ≠ 0) {z : ℤ}
    (hz : z ∉ anchorRows Rw Cl ρ τ) :
    labelForcing (fun a b => hr (b - a)) Rw Cl ρ τ
        (anchorDinv (fun a b => hr (b - a)) Rw Cl ρ τ hA hB) z *
        (anchorFin (fun a b => hr (b - a)) Rw Cl ρ τ hA hB).det =
      (-1) ^ pG (anchorCols Rw Cl ρ τ) (anchorRows Rw Cl ρ τ) τ z *
        sdet hr (numG (anchorCols Rw Cl ρ τ) (anchorRows Rw Cl ρ τ) τ z).1
          (numG (anchorCols Rw Cl ρ τ) (anchorRows Rw Cl ρ τ) τ z).2 := by
  classical
  by_cases hτI : τ ∈ anchorRows Rw Cl ρ τ
  · have hL : labelForcing (fun a b => hr (b - a)) Rw Cl ρ τ
        (anchorDinv (fun a b => hr (b - a)) Rw Cl ρ τ hA hB) z =
        forcingOne (fun a b => hr (b - a)) Rw Cl ρ τ
          (anchorDinv (fun a b => hr (b - a)) Rw Cl ρ τ hA hB) hτI z := by
      simp [labelForcing, hτI]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 :=
      ⟨n - 1, by have := card_pos.mpr ⟨τ, hτI⟩; omega⟩
    rw [hL, forcingOne_mul_det _ Rw Cl ρ τ hA hB hdet hτI]
    set k : Fin (n' + 1) := (descEquiv _ hA).symm ⟨τ, hτI⟩ with hkdef
    have hk : desc (anchorRows Rw Cl ρ τ) hA k = τ := by
      have := desc_descEquiv_symm _ hA ⟨τ, hτI⟩
      simpa [hkdef] using this
    rw [det_bord_unit]
    have hc : ((anchorRows Rw Cl ρ τ).erase τ).card = n' := by
      rw [card_erase_of_mem hτI, hA]; rfl
    have hu : (fun s : Fin n' => desc (anchorRows Rw Cl ρ τ) hA (k.succAbove s)) =
        desc ((anchorRows Rw Cl ρ τ).erase τ) hc := by
      refine desc_unique hc ((desc_strictAnti hA).comp_strictMono (Fin.strictMono_succAbove k))
        fun i => ?_
      rw [mem_erase]
      refine ⟨fun e => Fin.succAbove_ne k i ((desc_injective hA) (e.trans hk.symm)), desc_mem hA _⟩
    have hz' : z ∉ (anchorRows Rw Cl ρ τ).erase τ := fun h => hz (mem_of_mem_erase h)
    obtain ⟨q, hqv, hq⟩ := desc_insert hc hz'
    have e : (Matrix.of (Fin.cons (fun j => (fun a b => hr (b - a)) z
        (desc (anchorCols Rw Cl ρ τ) hB j)) (fun s : Fin n' =>
          (anchorFin (fun a b => hr (b - a)) Rw Cl ρ τ hA hB) (k.succAbove s)) :
        Fin (n' + 1) → Fin (n' + 1) → ℝ)) =
        (board hr (desc (anchorCols Rw Cl ρ τ) hB)
          (Fin.cons z (desc ((anchorRows Rw Cl ρ τ).erase τ) hc) : Fin (n' + 1) → ℤ))ᵀ := by
      rw [← hu]
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> simp [board, anchorFin, gboard]
    rw [e, Matrix.det_transpose, det_board_cons_right hr z _ _ q, ← hqv]
    have hc1 : (insert z ((anchorRows Rw Cl ρ τ).erase τ)).card = n' + 1 := by
      rw [card_insert_of_notMem hz', hc]
    simp only [numG, hτI, ite_true]
    rw [sdet_eq hr hB hc1]
    have hpk : (k : ℕ) = cG (anchorRows Rw Cl ρ τ) τ := by
      have := desc_pos_eq_card hA k
      rw [hk] at this
      exact this
    have hpG : pG (anchorCols Rw Cl ρ τ) (anchorRows Rw Cl ρ τ) τ z =
        (k : ℕ) + 1 + (q : ℕ) := by
      simp only [pG, hτI, ite_true]
      rw [hpk, hq]
      rfl
    rw [hpG]
    ring
  · have hL : labelForcing (fun a b => hr (b - a)) Rw Cl ρ τ
        (anchorDinv (fun a b => hr (b - a)) Rw Cl ρ τ hA hB) z =
        forcingZero (fun a b => hr (b - a)) Rw Cl ρ τ
          (anchorDinv (fun a b => hr (b - a)) Rw Cl ρ τ hA hB) z := by
      simp [labelForcing, hτI]
    rw [hL, forcingZero_mul_det _ Rw Cl ρ τ hA hB hdet]
    have hτB : τ ∉ anchorCols Rw Cl ρ τ := fun h => (mem_anchorCols.mp h).2.1 rfl
    have hτC : τ ∉ anchorRows Rw Cl ρ τ := hτI
    have hrI : τ ∉ anchorCols Rw Cl ρ τ := hτB
    obtain ⟨p, hpv, hp⟩ := desc_insert hB hrI
    obtain ⟨q, hqv, hq⟩ := desc_insert hA hz
    have e : bord (anchorFin (fun a b => hr (b - a)) Rw Cl ρ τ hA hB)
        (fun i => (fun a b => hr (b - a)) (desc (anchorRows Rw Cl ρ τ) hA i) τ)
        (fun j => (fun a b => hr (b - a)) z (desc (anchorCols Rw Cl ρ τ) hB j))
        ((fun a b => hr (b - a)) z τ) =
        (board hr (Fin.cons τ (desc (anchorCols Rw Cl ρ τ) hB) : Fin (n + 1) → ℤ)
          (Fin.cons z (desc (anchorRows Rw Cl ρ τ) hA) : Fin (n + 1) → ℤ))ᵀ := by
      rw [board_cons_cons, ← Matrix.transpose_transpose (bord _ _ _ _), bord_transpose]
      congr 1
    rw [e, Matrix.det_transpose, det_board_cons_cons hr τ z _ _ p q, ← hpv, ← hqv]
    have hc1 : (insert τ (anchorCols Rw Cl ρ τ)).card = n + 1 := by
      rw [card_insert_of_notMem hrI, hB]
    have hc2 : (insert z (anchorRows Rw Cl ρ τ)).card = n + 1 := by
      rw [card_insert_of_notMem hz, hA]
    simp only [numG, hτI, ite_false]
    rw [sdet_eq hr hc1 hc2]
    have hpG : pG (anchorCols Rw Cl ρ τ) (anchorRows Rw Cl ρ τ) τ z = p + q := by
      simp only [pG, hτI, ite_false, cG]
      rw [hp, hq]
    rw [hpG]

section Rewritten

variable {hr Rw Cl ρ τ}

theorem forcing_mul_det' {hA : (anchorRows Rw Cl ρ τ).card = n}
    {hB : (anchorCols Rw Cl ρ τ).card = n} {I0 C0 : Finset ℤ}
    (hI0 : anchorRows Rw Cl ρ τ = I0) (hC0 : anchorCols Rw Cl ρ τ = C0)
    (hdet : (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB).det ≠ 0) {z : ℤ}
    (hz : z ∉ I0) :
    labelForcing (fun a b => hr (a - b)) Rw Cl ρ τ
        (anchorDinv (fun a b => hr (a - b)) Rw Cl ρ τ hA hB) z *
        (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB).det =
      (-1) ^ pA I0 C0 τ z * sdet hr (numA I0 C0 τ z).1 (numA I0 C0 τ z).2 := by
  subst hI0 hC0
  exact forcing_mul_det hr Rw Cl ρ τ hA hB hdet hz

theorem forcing_mul_det_T' {hA : (anchorRows Rw Cl ρ τ).card = n}
    {hB : (anchorCols Rw Cl ρ τ).card = n} {I0 C0 : Finset ℤ}
    (hI0 : anchorCols Rw Cl ρ τ = I0) (hC0 : anchorRows Rw Cl ρ τ = C0)
    (hdet : (anchorFin (fun a b => hr (b - a)) Rw Cl ρ τ hA hB).det ≠ 0) {z : ℤ}
    (hz : z ∉ C0) :
    labelForcing (fun a b => hr (b - a)) Rw Cl ρ τ
        (anchorDinv (fun a b => hr (b - a)) Rw Cl ρ τ hA hB) z *
        (anchorFin (fun a b => hr (b - a)) Rw Cl ρ τ hA hB).det =
      (-1) ^ pG I0 C0 τ z * sdet hr (numG I0 C0 τ z).1 (numG I0 C0 τ z).2 := by
  subst hI0 hC0
  exact forcing_mul_det_T hr Rw Cl ρ τ hA hB hdet hz

theorem anchorFin_det_eq {hA : (anchorRows Rw Cl ρ τ).card = n}
    {hB : (anchorCols Rw Cl ρ τ).card = n} {I0 C0 : Finset ℤ}
    (hI0 : anchorRows Rw Cl ρ τ = I0) (hC0 : anchorCols Rw Cl ρ τ = C0) :
    (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB).det = sdet hr I0 C0 := by
  subst hI0 hC0
  rw [sdet_eq hr hA hB]
  rfl

theorem anchorFin_det_eq_T {hA : (anchorRows Rw Cl ρ τ).card = n}
    {hB : (anchorCols Rw Cl ρ τ).card = n} {I0 C0 : Finset ℤ}
    (hI0 : anchorCols Rw Cl ρ τ = I0) (hC0 : anchorRows Rw Cl ρ τ = C0) :
    (anchorFin (fun a b => hr (b - a)) Rw Cl ρ τ hA hB).det = sdet hr I0 C0 := by
  subst hI0 hC0
  rw [sdet_eq hr hB hA, ← Matrix.det_transpose]
  congr 1

end Rewritten

end Contacts

end SkewRibbonPeriod
