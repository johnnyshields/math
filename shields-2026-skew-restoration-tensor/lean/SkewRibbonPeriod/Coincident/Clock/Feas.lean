-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Feas.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Feas.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Feas.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Sorted
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Feasibility of the band minors

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The nonzero contact proper minor is weakly feasible",
"the actual cap cofactors have smaller span and are `φ`-units".

A pair of label sets is feasible (`Contacts.Feas`) when no threshold has more columns above it than
rows.  `feas_of_le` is the entrywise criterion, `feas_insert` adds a column below a row, and the
three lemmas `port_feas`, `caprow_feas`, `capcol_feas` give the feasibility of the three minors of
a band block that `BandMinors` proves nonzero symbolically: the port cofactor, the top cap minor
(port row replaced by a row `τ`) and the bottom cap minor (port column replaced by a column `τ`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts

theorem card_filter_image_le {n : ℕ} {f g : Fin n → ℤ} (hf : Function.Injective f)
    (hg : Function.Injective g) (x : ℤ) (h : ∀ t, x ≤ g t → x ≤ f t) :
    ((univ.image g).filter fun y => x ≤ y).card ≤ ((univ.image f).filter fun y => x ≤ y).card := by
  have e : ∀ {k : Fin n → ℤ}, Function.Injective k →
      ((univ.image k).filter fun y => x ≤ y).card = (univ.filter fun t => x ≤ k t).card :=
    fun {k} hk => by
      rw [Finset.filter_image, card_image_of_injective _ hk]
  rw [e hf, e hg]
  exact card_le_card fun t ht => by
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact h t ht

/-- **Entrywise domination makes a pair feasible.** -/
theorem feas_of_le {n : ℕ} {f g : Fin n → ℤ} (hf : Function.Injective f)
    (hg : Function.Injective g) (h : ∀ t, g t ≤ f t) : Feas (univ.image f) (univ.image g) :=
  ⟨by rw [card_image_of_injective _ hf, card_image_of_injective _ hg],
    fun x => card_filter_image_le hf hg x fun t ht => ht.trans (h t)⟩

/-- A column added below a row keeps feasibility. -/
theorem feas_insert {R C : Finset ℤ} (h : Feas R C) {a b : ℤ} (hba : b ≤ a) (ha : a ∉ R)
    (hb : b ∉ C) : Feas (insert a R) (insert b C) := by
  refine ⟨by rw [card_insert_of_notMem ha, card_insert_of_notMem hb, h.1], fun x => ?_⟩
  have := h.2 x
  rw [filter_insert, filter_insert]
  by_cases hbx : x ≤ b
  · have hax : x ≤ a := hbx.trans hba
    rw [if_pos hbx, if_pos hax, card_insert_of_notMem (by simp [hb]),
      card_insert_of_notMem (by simp [ha])]
    omega
  · rw [if_neg hbx]
    split_ifs
    · rw [card_insert_of_notMem (by simp [ha])]; omega
    · omega

section Lists

variable {k : ℕ} {ξ ζ : Fin (k + 1) → ℤ}

theorem image_succ_cons (f : Fin (k + 1) → ℤ) :
    univ.image f = insert (f 0) (univ.image (f ∘ Fin.succ)) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩

theorem image_last_cons (f : Fin (k + 1) → ℤ) :
    univ.image f = insert (f (Fin.last k)) (univ.image (f ∘ Fin.castSucc)) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast i => exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last k, rfl⟩
    · exact ⟨i.castSucc, rfl⟩

/-- **The port cofactor is feasible**: rows without the port row, columns without the port
column. -/
theorem port_feas (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hov : ∀ i : Fin k, ζ i.castSucc ≤ ξ i.succ) :
    Feas (univ.image (ξ ∘ Fin.succ)) (univ.image (ζ ∘ Fin.castSucc)) :=
  feas_of_le (hξ.injective.comp (Fin.succ_injective _)) (hζ.injective.comp (Fin.castSucc_injective _))
    hov

theorem ξ_zero_notMem (hξ : StrictAnti ξ) : ξ 0 ∉ univ.image (ξ ∘ Fin.succ) := by
  simp only [mem_image, mem_univ, true_and, Function.comp_apply, not_exists]
  intro i h
  exact absurd (hξ (Fin.succ_pos i)) (by rw [h]; exact lt_irrefl _)

theorem ζ_last_notMem (hζ : StrictAnti ζ) : ζ (Fin.last k) ∉ univ.image (ζ ∘ Fin.castSucc) := by
  simp only [mem_image, mem_univ, true_and, Function.comp_apply, not_exists]
  intro i h
  exact absurd (hζ (Fin.castSucc_lt_last i)) (by rw [h]; exact lt_irrefl _)

/-- **The top cap minor is feasible**: the port row replaced by a row `τ`, `ζ_k ≤ τ`, `τ` not a
row. -/
theorem caprow_feas (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hov : ∀ i : Fin k, ζ i.castSucc ≤ ξ i.succ) {τ : ℤ}
    (hτ : τ ∉ univ.image (ξ ∘ Fin.succ)) (hτk : ζ (Fin.last k) ≤ τ) :
    Feas (insert τ (univ.image (ξ ∘ Fin.succ))) (univ.image ζ) := by
  rw [image_last_cons ζ]
  exact feas_insert (port_feas hξ hζ hov) hτk hτ (ζ_last_notMem hζ)

/-- **The bottom cap minor is feasible**: the port column replaced by a column `τ ≤ ξ_0`, `τ`
not a column. -/
theorem capcol_feas (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hov : ∀ i : Fin k, ζ i.castSucc ≤ ξ i.succ) {τ : ℤ}
    (hτ : τ ∉ univ.image (ζ ∘ Fin.castSucc)) (hτ0 : τ ≤ ξ 0) :
    Feas (univ.image ξ) (insert τ (univ.image (ζ ∘ Fin.castSucc))) := by
  rw [image_succ_cons ξ]
  exact feas_insert (port_feas hξ hζ hov) hτ0 (ξ_zero_notMem hξ) hτ

end Lists

end SkewRibbonPeriod
