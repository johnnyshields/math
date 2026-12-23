-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosAssembleF.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosAssembleF.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosAssembleF.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosLetters
import SkewRibbonRecognition.Completion.SelfEmptyInj
import SkewRibbonRecognition.Completion.PosAssembleBase

/-!
# Membership in the fixed field

Elements of the subring `lowLetters m` map into any field `F` containing the images of the letters
`h_1, …, h_m` (`algHom_lowLetters_mem`); the coordinates in the row `s` lie in the field of the fixed
coordinates (`posQ_row_mem`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

theorem algHom_lowLetters_mem {K : Type*} [Field K] [Algebra ℚ K] (F : IntermediateField ℚ K)
    (ψ : Lambda →ₐ[ℚ] K) {m : ℕ} (hψ : ∀ n : ℕ, 1 ≤ n → n ≤ m → ψ (hh n) ∈ F) {p : Lambda}
    (hp : p ∈ lowLetters m) : ψ p ∈ F := by
  have hle : lowLetters m ≤ F.toSubalgebra.comap ψ := by
    unfold lowLetters
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    exact hψ (k + 1) (by omega) (by have := k.2; omega)
  exact hle hp

variable {K : Type} [Field K] [Algebra ℚ K] {r L : ℕ} {C0 B0 : Finset ℕ}

/-- The coordinate `q_{s,j}` of the row `s`, `j ≤ L`, is not a free coordinate. -/
theorem posQ_row_mem {F0 : Finset ℕ} {s : ℕ} (h0F : 0 ∉ F0) (g q : ℕ → ℕ → K) (hs : s < r)
    (hsB : s ∉ B0) (hs0 : s ≠ 0) {j : ℕ} (hj : j ≤ L) :
    q s j ∈ IntermediateField.adjoin ℚ (posCoords r L C0 B0 g q ''
      (Set.range (freeIdx (s := s) (r := r) (L := L) (C0 := C0) (B0 := B0) h0F))ᶜ) := by
  classical
  have hsD : s ∈ posD r B0 := Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hs, hsB⟩
  let p : PosIdx r L C0 B0 := ⟨(Sum.inr ⟨s, hsD⟩, ⟨j, by omega⟩), fun h' hh => by
    simp only [Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq] at hh
    exact hs0 hh.1⟩
  refine IntermediateField.subset_adjoin ℚ _ ⟨p, ?_, rfl⟩
  rintro ⟨x, hx⟩
  rcases x with ⟨⟨d, ℓ⟩, hq⟩ | ⟨⟨c, ℓ⟩, hg⟩
  · simp only [freeIdx, p, Subtype.mk.injEq, Prod.mk.injEq, Sum.inr.injEq] at hx
    obtain ⟨h1, -⟩ := hx
    have h1' : d = s := h1
    exact hq.2.2 (Or.inr (Or.inl h1'))
  · simp [freeIdx, p] at hx

/-- A coordinate at a position that is not free lies in the field of the fixed coordinates. -/
theorem posCoord_mem_of_not_free {F0 : Finset ℕ} {s : ℕ} (h0F : 0 ∉ F0) (g q : ℕ → ℕ → K)
    (p : PosIdx r L C0 B0)
    (hp : p ∉ Set.range (freeIdx (s := s) (r := r) (L := L) (C0 := C0) (B0 := B0) h0F)) :
    posCoords r L C0 B0 g q p ∈ IntermediateField.adjoin ℚ (posCoords r L C0 B0 g q ''
      (Set.range (freeIdx (s := s) (r := r) (L := L) (C0 := C0) (B0 := B0) h0F))ᶜ) :=
  IntermediateField.subset_adjoin ℚ _ ⟨p, hp, rfl⟩

/-- `g_{c,0}` lies in the fixed field. -/
theorem posG_zero_mem {F0 : Finset ℕ} {s : ℕ} (h0F : 0 ∉ F0) (g q : ℕ → ℕ → K) {c : ℕ}
    (hc : c ∈ C0) :
    g c 0 ∈ IntermediateField.adjoin ℚ (posCoords r L C0 B0 g q ''
      (Set.range (freeIdx (s := s) (r := r) (L := L) (C0 := C0) (B0 := B0) h0F))ᶜ) := by
  refine posCoord_mem_of_not_free h0F g q
    ⟨(Sum.inl ⟨c, hc⟩, ⟨0, Nat.succ_pos _⟩), fun _ => by simp⟩ ?_
  rintro ⟨x, hx⟩
  revert hx
  rcases x with ⟨⟨d', ℓ'⟩, hq'⟩ | ⟨⟨c', ℓ'⟩, hg'⟩
  · intro hx; simp [freeIdx] at hx
  · intro hx
    have h2 := congrArg (fun z : PosIdx r L C0 B0 => (z.1.2 : ℕ)) hx
    have : ℓ' = 0 := by simpa [freeIdx] using h2
    exact hg'.2 (Or.inl this)

/-- `P(0)` lies in the fixed field. -/
theorem posPi_mem_fixed {F0 : Finset ℕ} {s t : ℕ} (h0F : 0 ∉ F0) (g q : ℕ → ℕ → K) :
    posPi C0 t g ∈ IntermediateField.adjoin ℚ (posCoords r L C0 B0 g q ''
      (Set.range (freeIdx (s := s) (r := r) (L := L) (C0 := C0) (B0 := B0) h0F))ᶜ) := by
  unfold posPi
  refine IntermediateField.sub_mem _ ?_ ?_
  · split_ifs
    · exact IntermediateField.one_mem _
    · exact IntermediateField.zero_mem _
  · split_ifs with h0C
    · exact posG_zero_mem h0F g q h0C
    · exact IntermediateField.zero_mem _

/-- `q_{0,0} = P(0)`. -/
theorem posQ00_eq {t : ℕ} {h : ℕ → K} {g q : ℕ → ℕ → K} (hr : 0 < r)
    (hrec : ChartRecurrenceP r L t C0 B0 h g q) (h0 : h 0 = 1) (hB0 : ∀ b ∈ B0, 0 < b) :
    q 0 0 = posPi C0 t g := by
  have h00 := hrec 0 (by omega)
  have hnB : (0 : ℕ) ∉ B0 := fun hh => absurd (hB0 0 hh) (lt_irrefl 0)
  rw [Nat.zero_mod, if_neg hnB, Nat.zero_div] at h00
  rw [← h00, posS_decomp, h0]
  have hsum : ∑ c ∈ C0, ∑ j ∈ Finset.range (0 / r + 1),
      (if c + j * r ≤ 0 ∧ ¬ (c = 0 ∧ j = 0) then g c j * h (0 - (c + j * r)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply h2
    have hc : c = 0 := by omega
    refine ⟨hc, ?_⟩
    have : j * r = 0 := by omega
    rcases Nat.mul_eq_zero.1 this with h | h
    · exact h
    · omega
  rw [hsum]
  by_cases ht : t = 0
  · subst ht; simp [Hl, h0]
  · simp [Hl, ht, show ¬ ((0 : ℤ) - t ≥ 0) from by omega]

/-- **`q_{d,ℓ}` at a fixed position lies in the fixed field.** -/
theorem posQ_fixed_mem {t : ℕ} {h : ℕ → K} {F0 : Finset ℕ} {s : ℕ} (h0F : 0 ∉ F0)
    (g q : ℕ → ℕ → K) (hr : 0 < r) (hrec : ChartRecurrenceP r L t C0 B0 h g q) (h0 : h 0 = 1)
    (hB0 : ∀ b ∈ B0, 0 < b) {d ℓ : ℕ} (hd : d < r) (hdB : d ∉ B0) (hℓ : ℓ ≤ L)
    (hf : PosFixed F0 s L d ℓ) :
    q d ℓ ∈ IntermediateField.adjoin ℚ (posCoords r L C0 B0 g q ''
      (Set.range (freeIdx (s := s) (r := r) (L := L) (C0 := C0) (B0 := B0) h0F))ᶜ) := by
  classical
  by_cases hdℓ : d = 0 ∧ ℓ = 0
  · obtain ⟨rfl, rfl⟩ := hdℓ
    rw [posQ00_eq hr hrec h0 hB0]
    exact posPi_mem_fixed h0F g q
  · have hdD : d ∈ posD r B0 := Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hd, hdB⟩
    refine posCoord_mem_of_not_free h0F g q
      ⟨(Sum.inr ⟨d, hdD⟩, ⟨ℓ, by omega⟩), fun _ hh => ?_⟩ ?_
    · simp only [Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq] at hh
      exact hdℓ ⟨hh.1, by simpa using congrArg Fin.val hh.2⟩
    · rintro ⟨x, hx⟩
      revert hx
      rcases x with ⟨⟨d', ℓ'⟩, hq'⟩ | ⟨⟨c', ℓ'⟩, hg'⟩
      · intro hx
        simp only [freeIdx, Subtype.mk.injEq, Prod.mk.injEq, Sum.inr.injEq] at hx
        obtain ⟨h1, h2⟩ := hx
        have hℓ' : ℓ' = ℓ := by simpa using congrArg Fin.val h2
        have hd' : d' = d := h1
        subst hℓ' hd'
        exact hq'.2.2 hf
      · intro hx; simp [freeIdx] at hx

end SkewRibbonRecognition
