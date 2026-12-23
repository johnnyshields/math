-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockIndex.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockIndex.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockIndex.lean (dependency closure of the cell admission)
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The top entries of a strictly decreasing list

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:gradient-product`).

For a strictly decreasing list `f : Fin a → ℤ` and a threshold `A`, the indices `i` with
`A ≤ f i` form an initial segment (`lt_card_iff`).  If a second strictly decreasing list `g` has,
above `A + t`, exactly the values of `f` above `A` shifted by `t`, then `g i = f i + t` for the
initial indices of `f` above `A` (`top_match`), and the two initial segments have the same length
(`card_top_eq`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

variable {a b : ℕ}

/-- In a strictly decreasing list, exactly `i` values exceed the `i`th. -/
theorem card_gt_image {f : Fin a → ℤ} (hf : StrictAnti f) (i : Fin a) :
    ((univ.image f).filter (fun u => f i < u)).card = i.val := by
  have : (univ.image f).filter (fun u => f i < u) = (Finset.Iio i).image f := by
    ext u
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨⟨k, rfl⟩, h⟩
      exact ⟨k, hf.lt_iff_gt.1 h, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, hf hk⟩
  rw [this, card_image_of_injective _ hf.injective, Fin.card_Iio]

/-- **The indices above a threshold are an initial segment.** -/
theorem lt_card_iff {f : Fin a → ℤ} (hf : StrictAnti f) (A : ℤ) (i : Fin a) :
    i.val < ((univ.image f).filter (fun u => A ≤ u)).card ↔ A ≤ f i := by
  have hc : ((univ.image f).filter (fun u => A ≤ u)).card =
      (univ.filter (fun k : Fin a => A ≤ f k)).card := by
    have : (univ.image f).filter (fun u => A ≤ u) =
        (univ.filter (fun k : Fin a => A ≤ f k)).image f := by
      ext u
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨k, rfl⟩, h⟩; exact ⟨k, h, rfl⟩
      · rintro ⟨k, h, rfl⟩; exact ⟨⟨k, rfl⟩, h⟩
    rw [this, card_image_of_injective _ hf.injective]
  rw [hc]
  constructor
  · intro hlt
    by_contra hA
    push Not at hA
    have hsub : univ.filter (fun k : Fin a => A ≤ f k) ⊆ Finset.Iio i := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and, mem_Iio] at hk ⊢
      by_contra hki
      push Not at hki
      have := hf.antitone hki
      omega
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro hA
    have hsub : Finset.Iic i ⊆ univ.filter (fun k : Fin a => A ≤ f k) := by
      intro k hk
      simp only [mem_Iic] at hk
      simp only [mem_filter, mem_univ, true_and]
      have := hf.antitone hk
      omega
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

section Match

variable {f : Fin a → ℤ} {g : Fin b → ℤ} {t A : ℤ}

/-- The hypothesis of `top_match`: above the thresholds the values of `g` are those of `f`, shifted
by `t`. -/
def TopCorr (f : Fin a → ℤ) (g : Fin b → ℤ) (A t : ℤ) : Prop :=
  ∀ x : ℤ, (x ∈ univ.image g ∧ A + t ≤ x) ↔ (x - t ∈ univ.image f ∧ A ≤ x - t)

/-- **The shifted top entries agree index by index.** -/
theorem top_match (hf : StrictAnti f) (hg : StrictAnti g) (hcorr : TopCorr f g A t)
    {i : Fin a} (hi : A ≤ f i) : ∃ k : Fin b, k.val = i.val ∧ g k = f i + t := by
  have hx : f i + t ∈ univ.image g ∧ A + t ≤ f i + t :=
    (hcorr _).2 ⟨by simpa using mem_image_of_mem f (mem_univ i), by omega⟩
  obtain ⟨k, -, hk⟩ := mem_image.1 hx.1
  refine ⟨k, ?_, hk⟩
  have hset : (univ.image g).filter (fun u => g k < u) =
      ((univ.image f).filter (fun u => f i < u)).image (fun v => v + t) := by
    ext u
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hlt⟩
      have h2 := (hcorr u).1 ⟨by simpa using hu, by omega⟩
      refine ⟨u - t, ⟨by simpa using h2.1, by omega⟩, by ring⟩
    · rintro ⟨v, ⟨hv, hlt⟩, rfl⟩
      have h2 := (hcorr (v + t)).2 ⟨by simpa using hv, by omega⟩
      exact ⟨by simpa using h2.1, by omega⟩
  have h1 := card_gt_image hg k
  have h2 := card_gt_image hf i
  rw [hset, card_image_of_injective _ (add_left_injective t)] at h1
  omega

/-- The two initial segments have the same length. -/
theorem card_top_eq (hcorr : TopCorr f g A t) :
    ((univ.image g).filter (fun u => A + t ≤ u)).card =
      ((univ.image f).filter (fun u => A ≤ u)).card := by
  have : (univ.image g).filter (fun u => A + t ≤ u) =
      ((univ.image f).filter (fun u => A ≤ u)).image (fun v => v + t) := by
    ext u
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hlt⟩
      have h2 := (hcorr u).1 ⟨by simpa using hu, hlt⟩
      exact ⟨u - t, ⟨by simpa using h2.1, h2.2⟩, by ring⟩
    · rintro ⟨v, ⟨hv, hlt⟩, rfl⟩
      have h2 := (hcorr (v + t)).2 ⟨by simpa using hv, by omega⟩
      exact ⟨by simpa using h2.1, by omega⟩
  rw [this, card_image_of_injective _ (add_left_injective t)]

/-- **The shifted top block, index by index.**  If `f` has `n` entries at least `A`, then `g` has
`n` entries at least `A + t`, they are the first `n`, and `g i = f i' + t` for matching indices
below `n`. -/
theorem top_block (hf : StrictAnti f) (hg : StrictAnti g) (hcorr : TopCorr f g A t) {n : ℕ}
    (hn : ((univ.image f).filter (fun u => A ≤ u)).card = n) :
    ((univ.image g).filter (fun u => A + t ≤ u)).card = n ∧
      (∀ i : Fin b, i.val < n ↔ A + t ≤ g i) ∧
      ∀ (i : Fin b) (i' : Fin a), i.val = i'.val → i.val < n → g i = f i' + t := by
  have hng := card_top_eq hcorr
  rw [hn] at hng
  refine ⟨hng, fun i => ?_, fun i i' hii hlt => ?_⟩
  · rw [← lt_card_iff hg (A + t) i, hng]
  · have hA : A ≤ f i' := by
      rw [← lt_card_iff hf A i', hn]; omega
    obtain ⟨k, hk, hgk⟩ := top_match hf hg hcorr hA
    have : k = i := Fin.ext (by omega)
    rw [← this]; exact hgk

end Match

end SkewRibbonPeriod
