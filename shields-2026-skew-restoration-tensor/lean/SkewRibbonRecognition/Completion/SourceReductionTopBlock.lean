-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTopBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTopBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTopBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTopLab

/-!
# Block triangular reduction of a sorted determinant

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): "within the balanced private sector, a strictly forward block entry cannot close
a permutation; each of its `k` diagonal blocks therefore contributes its entire determinant `C`".
The general statement is `jtDetGen_blocks`: if the labels of `I` and `C` carry a key `kf` such that
each key class has the same size in `I` as in `C`, and the entry from a row `x` to a column `y`
vanishes when `kf y < kf x`, then the sorted determinant is, up to a sign, the product over keys of
the sorted determinants of the key classes.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {R : Type*} [CommRing R]

theorem card_fiber_subtype {I : Finset ℤ} (kf : ℤ → ℕ) (c : ℕ) :
    Fintype.card {i : ↥I // kf i = c} = (I.filter (kf · = c)).card := by
  classical
  rw [← Fintype.card_coe (I.filter (kf · = c))]
  exact Fintype.card_congr
    { toFun := fun i => ⟨i.1.1, Finset.mem_filter.2 ⟨i.1.2, i.2⟩⟩
      invFun := fun x => ⟨⟨x.1, (Finset.mem_filter.1 x.2).1⟩, (Finset.mem_filter.1 x.2).2⟩
      left_inv := fun i => rfl
      right_inv := fun x => rfl }

/-- **Block triangular reduction.** -/
theorem jtDetGen_blocks (g : ℤ → ℤ → R) (I C : Finset ℤ) (kf : ℤ → ℕ) (K : ℕ)
    (hIK : ∀ x ∈ I, kf x < K) (hCK : ∀ y ∈ C, kf y < K) (hcard : I.card = C.card)
    (hfib : ∀ c, c < K → c ≠ 0 → (I.filter (kf · = c)).card = (C.filter (kf · = c)).card)
    (hz : ∀ x ∈ I, ∀ y ∈ C, kf y < kf x → g x y = 0) :
    ∃ u : R, u * u = 1 ∧
      jtDetGen g I C = u * ∏ c ∈ Finset.range K,
        jtDetGen g (I.filter (kf · = c)) (C.filter (kf · = c)) := by
  classical
  have hfib0 : ∀ c, (I.filter (kf · = c)).card = (C.filter (kf · = c)).card := by
    intro c
    by_cases hcK : K ≤ c
    · have e1 : I.filter (kf · = c) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx h => by
        have := hIK x hx; omega
      have e2 : C.filter (kf · = c) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx h => by
        have := hCK x hx; omega
      rw [e1, e2]
    push Not at hcK
    by_cases hc : c = 0
    · subst hc
      have h1 := Finset.card_eq_sum_card_fiberwise (f := kf) (s := I) (t := Finset.range K)
        (fun x hx => Finset.mem_range.2 (hIK x hx))
      have h2 := Finset.card_eq_sum_card_fiberwise (f := kf) (s := C) (t := Finset.range K)
        (fun x hx => Finset.mem_range.2 (hCK x hx))
      by_cases hK : 0 ∈ Finset.range K
      · rw [← Finset.add_sum_erase _ _ hK] at h1 h2
        have : ∑ c ∈ (Finset.range K).erase 0, (I.filter (kf · = c)).card =
            ∑ c ∈ (Finset.range K).erase 0, (C.filter (kf · = c)).card :=
          Finset.sum_congr rfl fun c hc => hfib c (Finset.mem_range.1 (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)
        omega
      · have e1 : I.filter (kf · = 0) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx h => hK
          (Finset.mem_range.2 (h ▸ hIK x hx))
        have e2 : C.filter (kf · = 0) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx h => hK
          (Finset.mem_range.2 (h ▸ hCK x hx))
        rw [e1, e2]
    · exact hfib c hcK hc
  let fi : ↥I → ℕ := fun i => kf i
  let fc : ↥C → ℕ := fun j => kf j
  have hfe : ∀ c, Nonempty ({i : ↥I // fi i = c} ≃ {j : ↥C // fc j = c}) := fun c =>
    ⟨Fintype.equivOfCardEq (by
      rw [show Fintype.card {i : ↥I // fi i = c} = _ from card_fiber_subtype kf c,
        show Fintype.card {j : ↥C // fc j = c} = _ from card_fiber_subtype kf c]
      exact hfib0 c)⟩
  let σ : ↥I ≃ ↥C := Equiv.ofFiberEquiv (fun c => (hfe c).some)
  have hσ : ∀ i, kf (σ i) = kf i := fun i => Equiv.ofFiberEquiv_map (fun c => (hfe c).some) i
  set M : Matrix ↥I ↥I R := Matrix.of fun i j => g i (σ j) with hM
  have hbt : M.BlockTriangular fun i => kf i := by
    intro i j hij
    simp only [hM, Matrix.of_apply]
    exact hz i i.2 (σ j) (σ j).2 (by rw [hσ]; exact hij)
  have hdet := hbt.det
  -- the whole determinant
  obtain ⟨e0, he0, hM0⟩ := det_lab g (fun i : ↥I => (i : ℤ)) (fun j : ↥I => ((σ j : ↥C) : ℤ))
    Subtype.val_injective (fun a b h => σ.injective (Subtype.ext h))
  have hIim : Finset.univ.image (fun i : ↥I => (i : ℤ)) = I := by ext x; simp
  have hCim : Finset.univ.image (fun j : ↥I => ((σ j : ↥C) : ℤ)) = C := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact (σ j).2
    · intro hy; obtain ⟨j, hj⟩ := σ.surjective ⟨y, hy⟩; exact ⟨j, by rw [hj]⟩
  rw [hIim, hCim] at hM0
  -- the blocks
  have hblk : ∀ a, ∃ ε : R, ε * ε = 1 ∧ (M.toSquareBlock (fun i => kf i) a).det =
      ε * jtDetGen g (I.filter (kf · = a)) (C.filter (kf · = a)) := by
    intro a
    obtain ⟨ε, hε, h⟩ := det_lab g (fun i : {i : ↥I // kf i = a} => ((i : ↥I) : ℤ))
      (fun j : {i : ↥I // kf i = a} => ((σ j : ↥C) : ℤ))
      (fun x y h => Subtype.ext (Subtype.ext h))
      (fun x y h => Subtype.ext (σ.injective (Subtype.ext h)))
    refine ⟨ε, hε, ?_⟩
    have e1 : Finset.univ.image (fun i : {i : ↥I // kf i = a} => ((i : ↥I) : ℤ)) =
        I.filter (kf · = a) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.1.2, i.2⟩
      · rintro ⟨hx, h⟩; exact ⟨⟨⟨x, hx⟩, h⟩, rfl⟩
    have e2 : Finset.univ.image (fun j : {i : ↥I // kf i = a} => ((σ j : ↥C) : ℤ)) =
        C.filter (kf · = a) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨(σ j).2, by rw [hσ]; exact j.2⟩
      · rintro ⟨hy, h⟩
        obtain ⟨j, hj⟩ := σ.surjective ⟨y, hy⟩
        refine ⟨⟨j, ?_⟩, by rw [hj]⟩
        rw [← hσ j, hj]; exact h
    rw [← e1, ← e2]
    exact h
  choose ε hε hεb using hblk
  have himg : Finset.univ.image (fun i : ↥I => kf i) ⊆ Finset.range K := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact Finset.mem_range.2 (hIK i i.2)
  have hone : ∀ a ∈ Finset.range K, a ∉ Finset.univ.image (fun i : ↥I => kf i) →
      (M.toSquareBlock (fun i => kf i) a).det = 1 := by
    intro a _ ha
    have : IsEmpty {i : ↥I // kf i = a} := ⟨fun ⟨i, hi⟩ =>
      ha (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)⟩
    exact Matrix.det_isEmpty
  have hprod : ∏ a ∈ Finset.univ.image (fun i : ↥I => kf i),
      (M.toSquareBlock (fun i => kf i) a).det =
        ∏ a ∈ Finset.range K, (M.toSquareBlock (fun i => kf i) a).det :=
    Finset.prod_subset himg hone
  have hMdet : M.det = (∏ a ∈ Finset.range K, ε a) *
      ∏ a ∈ Finset.range K, jtDetGen g (I.filter (kf · = a)) (C.filter (kf · = a)) := by
    rw [hdet, hprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => hεb a
  have hεsq : (∏ a ∈ Finset.range K, ε a) * (∏ a ∈ Finset.range K, ε a) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => hε a
  refine ⟨e0 * ∏ a ∈ Finset.range K, ε a, ?_, ?_⟩
  · calc e0 * (∏ a ∈ Finset.range K, ε a) * (e0 * ∏ a ∈ Finset.range K, ε a)
        = (e0 * e0) * ((∏ a ∈ Finset.range K, ε a) * (∏ a ∈ Finset.range K, ε a)) := by ring
      _ = 1 := by rw [he0, hεsq, one_mul]
  · have : jtDetGen g I C = e0 * M.det := by
      rw [show M.det = _ from hM0, ← mul_assoc, he0, one_mul]
    rw [this, hMdet]; ring

end SkewRibbonRecognition
