/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ConjCount.lean (prime occurrences)
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Common

/-!
# Decreasing enumerations and counting functions

For a finite set `S` of naturals, `cntGe S t` is the number of elements `≥ t` and `decEnum S h` its
decreasing enumeration by `Fin k`.  `le_decEnum_iff`: the `j`-th largest element is `≥ t` exactly
when `j < cntGe S t`.  `cntGe_compl`: for `S ⊆ [0, m]`, the elements of the complement in `[0, m]`
that are `≥ t` number `m + 1 - t - cntGe S t`.  These are the counting tools for the conjugate
beta lists (`ConjProfile`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset

/-- The number of elements of `S` that are `≥ t`. -/
def cntGe (S : Finset ℕ) (t : ℕ) : ℕ := (S.filter fun x => t ≤ x).card

/-- The decreasing enumeration of `S` (`k = #S`). -/
def decEnum (S : Finset ℕ) {k : ℕ} (h : S.card = k) (j : Fin k) : ℕ :=
  S.orderEmbOfFin h j.rev

theorem decEnum_mem (S : Finset ℕ) {k : ℕ} (h : S.card = k) (j : Fin k) : decEnum S h j ∈ S :=
  S.orderEmbOfFin_mem h _

theorem decEnum_strictAnti (S : Finset ℕ) {k : ℕ} (h : S.card = k) :
    StrictAnti (decEnum S h) := fun i j hij =>
  (S.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.mpr hij)

theorem exists_decEnum (S : Finset ℕ) {k : ℕ} (h : S.card = k) {x : ℕ} (hx : x ∈ S) :
    ∃ j, decEnum S h j = x := by
  have : x ∈ Set.range (S.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := this
  exact ⟨i.rev, by simp [decEnum, hi]⟩

theorem le_decEnum_iff (S : Finset ℕ) {k : ℕ} (h : S.card = k) (t : ℕ) (j : Fin k) :
    t ≤ decEnum S h j ↔ j.val < cntGe S t := by
  set e := S.orderEmbOfFin h with he
  set U : Finset (Fin k) := univ.filter fun i => t ≤ e i with hU
  have hcard : cntGe S t = U.card := by
    unfold cntGe
    have : S = univ.image e := (Finset.image_orderEmbOfFin_univ S h).symm
    conv_lhs => rw [this]
    rw [Finset.filter_image, Finset.card_image_of_injective _ e.injective]
  have hup : ∀ i i' : Fin k, i ≤ i' → i ∈ U → i' ∈ U := fun i i' hii hi => by
    simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (e.monotone hii)
  rw [hcard]
  have hmem : t ≤ decEnum S h j ↔ j.rev ∈ U := by simp [decEnum, hU, he]
  rw [hmem]
  constructor
  · intro hj
    have hsub : (Finset.Ici j.rev) ⊆ U := fun i hi => hup _ _ (Finset.mem_Ici.mp hi) hj
    have := Finset.card_le_card hsub
    rw [Fin.card_Ici] at this
    have hr : (j.rev : Fin k).val = k - 1 - j.val := by simp [Fin.val_rev]; omega
    have := j.2
    omega
  · intro hj
    by_contra hn
    have hsub : U ⊆ Finset.Ioi j.rev := fun i hi => by
      rw [Finset.mem_Ioi]
      by_contra hle
      exact hn (hup _ _ (not_lt.mp hle) hi)
    have := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at this
    have hr : (j.rev : Fin k).val = k - 1 - j.val := by simp [Fin.val_rev]; omega
    have := j.2
    omega

theorem cntGe_compl {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (m + 1)) {t : ℕ} (ht : t ≤ m + 1) :
    cntGe (range (m + 1) \ S) t = (m + 1 - t) - cntGe S t := by
  unfold cntGe
  have h1 : (range (m + 1)).filter (fun x => t ≤ x) = Finset.Ico t (m + 1) := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  have h2 : ((range (m + 1) \ S).filter fun x => t ≤ x) =
      ((range (m + 1)).filter fun x => t ≤ x) \ (S.filter fun x => t ≤ x) := by
    ext x
    simp only [mem_filter, mem_sdiff, mem_range]
    constructor
    · rintro ⟨⟨h, hn⟩, h'⟩; exact ⟨⟨h, h'⟩, fun hh => hn hh.1⟩
    · rintro ⟨⟨h, h'⟩, hn⟩; exact ⟨⟨h, fun hs => hn ⟨hs, h'⟩⟩, h'⟩
  have h3 : (S.filter fun x => t ≤ x) ⊆ (range (m + 1)).filter fun x => t ≤ x := fun x hx => by
    simp only [mem_filter] at hx ⊢; exact ⟨hS hx.1, hx.2⟩
  rw [h2, Finset.card_sdiff_of_subset h3, h1, Nat.card_Ico]

end SkewRestorationClock.Operators
