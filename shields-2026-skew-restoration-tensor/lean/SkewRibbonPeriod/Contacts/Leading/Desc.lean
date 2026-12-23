-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Desc.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Desc.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Desc.lean (dependency closure of the cell admission)
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Decreasing enumerations of finite sets of labels

Supports `lem:contact-leading` in `shields-2026-skew-ribbon-period.tex` (`app:contacts`): the row
and column lists of the anchor boards are finite sets of integers read in decreasing order.
`desc S` is that enumeration; inserting a label `z ∉ S` puts it at position `#{s ∈ S : s > z}`
(`desc_insert`), and deleting the label at position `k` is `desc S ∘ k.succAbove`
(`desc_erase`).

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

/-- The elements of `S` in strictly decreasing order. -/
noncomputable def desc (S : Finset ℤ) {n : ℕ} (h : S.card = n) : Fin n → ℤ :=
  fun i => S.orderEmbOfFin h (Fin.rev i)

variable {S : Finset ℤ} {n : ℕ}

theorem desc_strictAnti (h : S.card = n) : StrictAnti (desc S h) := fun _ _ hab =>
  (S.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.mpr hab)

theorem desc_mem (h : S.card = n) (i : Fin n) : desc S h i ∈ S :=
  S.orderEmbOfFin_mem h _

theorem desc_injective (h : S.card = n) : Function.Injective (desc S h) :=
  (desc_strictAnti h).injective

theorem exists_desc_eq (h : S.card = n) {s : ℤ} (hs : s ∈ S) : ∃ i, desc S h i = s := by
  have : s ∈ Set.range (S.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]; exact hs
  obtain ⟨j, hj⟩ := this
  exact ⟨Fin.rev j, by simp [desc, hj]⟩

theorem mem_iff_desc (h : S.card = n) (s : ℤ) : s ∈ S ↔ ∃ i, desc S h i = s :=
  ⟨exists_desc_eq h, fun ⟨i, hi⟩ => hi ▸ desc_mem h i⟩

/-- A strictly decreasing list inside `S` of the right length is `desc S`. -/
theorem desc_unique (h : S.card = n) {f : Fin n → ℤ} (hf : StrictAnti f) (hm : ∀ i, f i ∈ S) :
    f = desc S h := by
  have := Finset.orderEmbOfFin_unique h (f := fun j => f (Fin.rev j)) (fun x => hm _)
    (fun a b hab => hf (Fin.rev_lt_rev.mpr hab))
  funext i
  have h2 := congrFun this (Fin.rev i)
  simpa [desc] using h2

/-- The position of an entry of a strictly decreasing list is the number of larger members. -/
theorem pos_eq_card {u : Fin n → ℤ} (hu : StrictAnti u) {T : Finset ℤ}
    (hT : ∀ s, s ∈ T ↔ ∃ j, u j = s) (p : Fin n) :
    (p : ℕ) = (T.filter (fun s => u p < s)).card := by
  have e : T.filter (fun s => u p < s) = (Finset.Iio p).image u := by
    ext s
    simp only [mem_filter, mem_image, mem_Iio, hT]
    constructor
    · rintro ⟨⟨j, rfl⟩, hlt⟩
      exact ⟨j, lt_of_not_ge fun hge => absurd (hu.antitone hge) (not_le.mpr hlt), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, hu hj⟩
  rw [e, Finset.card_image_of_injective _ hu.injective, Fin.card_Iio]

theorem desc_pos_eq_card (h : S.card = n) (p : Fin n) :
    (p : ℕ) = (S.filter (fun s => desc S h p < s)).card :=
  pos_eq_card (desc_strictAnti h) (mem_iff_desc h) p

/-- Inserting `z ∉ S` places it at position `#{s ∈ S : z < s}`. -/
theorem desc_insert (h : S.card = n) {z : ℤ} (hz : z ∉ S) :
    ∃ p : Fin (n + 1), desc (insert z S) (by rw [card_insert_of_notMem hz, h]) =
        p.insertNth z (desc S h) ∧ (p : ℕ) = (S.filter (fun s => z < s)).card := by
  have h' : (insert z S).card = n + 1 := by rw [card_insert_of_notMem hz, h]
  obtain ⟨p, hp⟩ := exists_desc_eq h' (mem_insert_self z S)
  have hf : (fun i => desc (insert z S) h' (p.succAbove i)) = desc S h := by
    refine desc_unique h ((desc_strictAnti h').comp_strictMono (Fin.strictMono_succAbove p))
      fun i => ?_
    have hm := desc_mem h' (p.succAbove i)
    rcases mem_insert.mp hm with e | e
    · exact absurd ((desc_injective h') (e.trans hp.symm)) (Fin.succAbove_ne p i)
    · exact e
  refine ⟨p, ?_, ?_⟩
  · rw [← hf]
    have := Fin.insertNth_removeNth p z (desc (insert z S) h')
    rw [show (fun i => desc (insert z S) h' (p.succAbove i)) =
      Fin.removeNth p (desc (insert z S) h') from rfl, this]
    have hu : Function.update (desc (insert z S) h') p z = desc (insert z S) h' := by
      exact Function.update_eq_self_iff.mpr hp.symm
    rw [hu]
  · have := desc_pos_eq_card h' p
    rw [this, hp]
    congr 1
    ext s
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hs | hs, hlt⟩
      · exact absurd hlt (by rw [hs]; exact lt_irrefl _)
      · exact ⟨hs, hlt⟩
    · rintro ⟨hs, hlt⟩
      exact ⟨Or.inr hs, hlt⟩

/-- Deleting the entry at position `k` is composing with `k.succAbove`. -/
theorem desc_erase (h : S.card = n + 1) (k : Fin (n + 1)) :
    desc (S.erase (desc S h k)) (by rw [card_erase_of_mem (desc_mem h k), h]; rfl) =
      fun i => desc S h (k.succAbove i) := by
  symm
  refine desc_unique _ ((desc_strictAnti h).comp_strictMono (Fin.strictMono_succAbove k))
    fun i => ?_
  rw [mem_erase]
  exact ⟨fun e => Fin.succAbove_ne k i ((desc_injective h) e), desc_mem h _⟩

end Contacts

end SkewRibbonPeriod
