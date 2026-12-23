/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PaddedCount.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.HeadFlags

/-!
# The flags of a padded inverse of a lower triangular Toeplitz matrix

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (existence of the neutral choices from
the initial cap): if `L` is a padded inverse of `M_H` with columns `C` and rows `I`, then `|C| = |I|` and every prefix
of the rows is no larger than the same prefix of the columns (the selected minor `M[I, C]` is invertible and `M_H` is
lower triangular).

`padded_card_prefix`: the two counts.  `initialCap_counts_of_padded`: for the initial cap
`(I, insert 0 C)` (with `0 ∉ C`) the column list has one more element than the row list and each prefix of the column
list exceeds that of the row list by at least one.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators PowerSeries Matrix

/-- **Counts of the flags of a padded inverse of `M_H`.** -/
theorem padded_card_prefix {K : Type*} [Field K] {w : ℕ} {H : K⟦X⟧}
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {C I : Finset (Fin (w + 1))}
    (h : IsPaddedInverse (mulMat w H) L C I) :
    C.card = I.card ∧ ∀ x : ℕ, (I.filter fun i : Fin (w + 1) => (i : ℕ) ≤ x).card ≤
      (C.filter fun c : Fin (w + 1) => (c : ℕ) ≤ x).card := by
  classical
  have tri : ∀ i c : Fin (w + 1), (i : ℕ) < c → mulMat w H i c = 0 := fun i c hic => by
    rw [mulMat_apply, if_neg (by omega)]
  have hpre : ∀ x : ℕ, (I.filter fun i : Fin (w + 1) => (i : ℕ) ≤ x).card ≤ (C.filter fun c : Fin (w + 1) => (c : ℕ) ≤ x).card := by
    intro x
    set Ix := I.filter fun i : Fin (w + 1) => (i : ℕ) ≤ x with hIx
    set Cx := C.filter fun c : Fin (w + 1) => (c : ℕ) ≤ x with hCx
    let A : Matrix Ix Cx K := fun i c => mulMat w H i c
    let B : Matrix Cx Ix K := fun c i => L c i
    have hAB : A * B = 1 := by
      ext i i'
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hiI : (i : Fin (w + 1)) ∈ I := (Finset.mem_filter.mp i.2).1
      have hi'I : (i' : Fin (w + 1)) ∈ I := (Finset.mem_filter.mp i'.2).1
      have hr := h.right _ hiI _ hi'I
      have e : ∑ c : Cx, A i c * B c i' = ∑ c ∈ Cx, mulMat w H i c * L c i' := by
        exact Finset.sum_coe_sort Cx (fun c => mulMat w H i c * L c i')
      rw [e]
      have e2 : ∑ c ∈ Cx, mulMat w H i c * L c i' = ∑ c ∈ C, mulMat w H i c * L c i' := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hcx => ?_
        have : ¬ (c : ℕ) ≤ x := fun hle => hcx (Finset.mem_filter.mpr ⟨hc, hle⟩)
        have hix := (Finset.mem_filter.mp i.2).2
        rw [tri i c (by omega), zero_mul]
      rw [e2, hr]
      exact if_congr Subtype.ext_iff.symm rfl rfl
    have h1 := Matrix.rank_mul_le_left A B
    rw [hAB, Matrix.rank_one] at h1
    have h2 := Matrix.rank_le_card_width A
    simp only [Fintype.card_coe] at h1 h2
    exact h1.trans h2
  refine ⟨le_antisymm ?_ ?_, hpre⟩
  · -- `|C| ≤ |I|` from the left inverse
    let A : Matrix C I K := fun c i => L c i
    let B : Matrix I C K := fun i c => mulMat w H i c
    have hAB : A * B = 1 := by
      ext c c'
      rw [Matrix.mul_apply, Matrix.one_apply]
      have e : ∑ i : I, A c i * B i c' = ∑ i ∈ I, L c i * mulMat w H i c' :=
        Finset.sum_coe_sort I (fun i => L c i * mulMat w H i c')
      rw [e, h.left _ c.2 _ c'.2]
      exact if_congr Subtype.ext_iff.symm rfl rfl
    have h1 := Matrix.rank_mul_le_left A B
    rw [hAB, Matrix.rank_one] at h1
    have h2 := Matrix.rank_le_card_width A
    simp only [Fintype.card_coe] at h1 h2
    exact h1.trans h2
  · have := hpre w
    have e1 : (I.filter fun i : Fin (w + 1) => (i : ℕ) ≤ w) = I := Finset.filter_true_of_mem fun i _ => by have := i.2; omega
    have e2 : (C.filter fun c : Fin (w + 1) => (c : ℕ) ≤ w) = C :=
      Finset.filter_true_of_mem fun i _ => by have := i.2; omega
    rwa [e1, e2] at this

/-- **The counts of the initial cap** `(I, insert 0 C)` of a padded inverse with `0 ∉ C`, as counts of the lists
of naturals. -/
theorem initialCap_counts_of_padded {K : Type*} [Field K] {w : ℕ} {H : K⟦X⟧}
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {C I : Finset (Fin (w + 1))}
    (h : IsPaddedInverse (mulMat w H) L C I) (h0 : (0 : Fin (w + 1)) ∉ C) :
    (insert 0 (C.image Fin.val)).card = (I.image Fin.val).card + 1 ∧
      ∀ x : ℕ, ((I.image Fin.val).filter fun r => r ≤ x).card + 1 ≤
        ((insert 0 (C.image Fin.val)).filter fun r => r ≤ x).card := by
  obtain ⟨hc, hp⟩ := padded_card_prefix h
  have h0' : (0 : ℕ) ∉ C.image Fin.val := fun hh => by
    obtain ⟨a, ha, hav⟩ := Finset.mem_image.mp hh
    have : a = 0 := Fin.ext (by simpa using hav)
    exact h0 (this ▸ ha)
  have hfi : ∀ (S : Finset (Fin (w + 1))) (x : ℕ),
      ((S.image Fin.val).filter fun r => r ≤ x) =
        (S.filter fun i : Fin (w + 1) => (i : ℕ) ≤ x).image Fin.val := by
    intro S x
    ext r
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hr⟩; exact ⟨a, ⟨ha, hr⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hr⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hr⟩
  refine ⟨?_, fun x => ?_⟩
  · rw [Finset.card_insert_of_notMem h0', Finset.card_image_of_injective C Fin.val_injective,
      Finset.card_image_of_injective I Fin.val_injective, hc]
  · have e2 : ((insert 0 (C.image Fin.val)).filter fun r => r ≤ x).card =
        (C.filter fun c : Fin (w + 1) => (c : ℕ) ≤ x).card + 1 := by
      rw [Finset.filter_insert, if_pos (Nat.zero_le x),
        Finset.card_insert_of_notMem (fun hh => h0' (Finset.mem_filter.mp hh).1), hfi,
        Finset.card_image_of_injective (C.filter fun c : Fin (w + 1) => (c : ℕ) ≤ x) Fin.val_injective]
    rw [hfi, Finset.card_image_of_injective (I.filter fun i : Fin (w + 1) => (i : ℕ) ≤ x) Fin.val_injective, e2]
    have := hp x
    omega

end SkewRestorationClock.Grid
