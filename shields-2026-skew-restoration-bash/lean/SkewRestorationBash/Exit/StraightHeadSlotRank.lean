/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadSlotCount

/-!
# The rank of the proper square split over the grid windows

The number of rows of the proper square is the sum of the row counts of the windows between the
surviving grid boundaries; the counts split into children, vacant centrals and free heads exactly as
the determinant does.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The number of rows of a window of the proper square. -/
noncomputable def properWindowRank {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b : ℕ) : ℕ := (properWindowRows P hT a b).card

open scoped Classical in
theorem properWindowRank_eq_windowSet {r n : ℕ} (P : Profile r)
    (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (a b : ℕ) :
    properWindowRank P hT a b =
      (windowSet (fun i => (wholeProperRows P hT i).val) a b).card := by
  unfold properWindowRank properWindowRows windowSet
  exact Finset.card_image_of_injective _ (wholeProperRows P hT).injective

theorem properWindowRank_empty {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    {a b : ℕ} (h : ∀ i, ¬ (a ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < b)) :
    properWindowRank P hT a b = 0 := by
  classical
  rw [properWindowRank_eq_windowSet]
  simp only [windowSet, Finset.card_eq_zero]
  ext i
  simpa using h i

theorem properWindowRank_add {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    properWindowRank P hT a c = properWindowRank P hT a b + properWindowRank P hT b c := by
  classical
  simp only [properWindowRank_eq_windowSet, windowSet]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega

open scoped Classical in
/-- The window rank at boundary `s`, between `s` and the next surviving boundary. -/
noncomputable def slotRank (H : Diagram) {r n : ℕ} (P : Profile r)
    (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w₀ : ℕ) (s : ℕ) : ℕ :=
  properWindowRank P hT (headCutSeq p w₀ s) (headCutSeq p w₀ (slotNext
    (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))) s))

open scoped Classical in
/-- The number of rows of the proper square is `ρ_child` times the number of occupied slots plus
the vacant central ranks plus the free-head ranks. -/
theorem rank_proper_split {H : Diagram} (hH : IsConnectedSkew H) {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (ρc : ℕ)
    (hf : ∀ j, j < M → PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)) →
      properWindowRank (cellProfile H).2 hT (j * p) ((j + 1) * p + w₀ + 1) = ρc) :
    (cellProfile H).1 =
      ((Finset.range M).filter
          (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)))).card * ρc +
        (∑ j ∈ (Finset.range M).filter
          (fun j => ¬ PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))),
          properWindowRank (cellProfile H).2 hT (headCutSeq p w₀ (2 * j + 1))
            (headCutSeq p w₀ (2 * j + 2))) +
        ∑ s ∈ (Finset.range (2 * M + 1)).filter
          (fun s => ¬ slotSkipped (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
            (j * p + (p + w₀))) s ∧ s % 2 = 0 ∧
            ¬ PlacedPositiveComponent (chartBeta H) ((s / 2) * p) ((s / 2) * p + (p + w₀))),
          slotRank H (cellProfile H).2 hT p w₀ s := by
  have hspan : span H = n + 1 := by
    have := SkewRibbonPeriod.span_eq_xi_zero hH
    rw [hT] at this
    exact_mod_cast this
  set occ : ℕ → Prop := fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))
    with hocc
  have hd : ∀ j, occ j → ¬ occ (j + 1) := by
    intro j h1 h2
    refine cells_placed_disjoint h1 h2 ?_ ?_ <;>
      · have : (j + 1) * p = j * p + p := by ring
        omega
  have hlt : ∀ j, occ j → j < M := by
    intro j hj
    have h := placed_end_lt hH hspan hj
    by_contra hge
    have : M * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
    omega
  -- total rows as the sum over windows
  have htot : (cellProfile H).1 = ∑ u ∈ Finset.range (2 * M + 1),
      slotRank H (cellProfile H).2 hT p w₀ (slotIdx occ u) := by
    have hsum := card_windowSet_sum (fun i => (wholeProperRows (cellProfile H).2 hT i).val)
      (fun u => headCutSeq p w₀ (slotIdx occ u))
      (fun u v huv => headCutSeq_monotone p w₀ hw (slotIdx_monotone occ huv)) (2 * M + 1)
    have h0 : headCutSeq p w₀ (slotIdx occ 0) = 0 := by simp [slotIdx, headCutSeq]
    have hall : windowSet (fun i => (wholeProperRows (cellProfile H).2 hT i).val)
        (headCutSeq p w₀ (slotIdx occ 0)) (headCutSeq p w₀ (slotIdx occ (2 * M + 1))) =
        Finset.univ := by
      ext i
      simp only [windowSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨by rw [h0]; exact Nat.zero_le _, ?_⟩
      have h1 : 2 * M + 1 ≤ slotIdx occ (2 * M + 1) := slotIdx_ge occ _
      have h2 := headCutSeq_monotone p w₀ hw h1
      rw [headCutSeq_odd] at h2
      have := (wholeProperRows (cellProfile H).2 hT i).isLt
      omega
    rw [hall, Finset.card_univ, Fintype.card_fin] at hsum
    refine hsum.trans (Finset.sum_congr rfl fun u _ => ?_)
    rw [← properWindowRank_eq_windowSet]
    rfl
  have hW : ∀ s, 2 * M + 1 ≤ s →
      Multiplicative.ofAdd (slotRank H (cellProfile H).2 hT p w₀ s) = 1 := by
    intro s hs
    unfold slotRank
    rw [properWindowRank_empty]
    · rfl
    · intro i ⟨h1, _⟩
      have h2 := headCutSeq_monotone p w₀ hw hs
      rw [headCutSeq_odd] at h2
      have := (wholeProperRows (cellProfile H).2 hT i).isLt
      omega
  have hmult := prod_slotIdx_eq (K := Multiplicative ℕ) occ hd M
    (fun s => Multiplicative.ofAdd (slotRank H (cellProfile H).2 hT p w₀ s)) hW
  have hsplit := prod_surviving_split (K := Multiplicative ℕ) occ hd M hlt
    (fun s => Multiplicative.ofAdd (slotRank H (cellProfile H).2 hT p w₀ s))
    (Multiplicative.ofAdd ρc)
    (fun j => Multiplicative.ofAdd (properWindowRank (cellProfile H).2 hT
      (headCutSeq p w₀ (2 * j + 1)) (headCutSeq p w₀ (2 * j + 2))))
    (by
      intro j hj ho
      show Multiplicative.ofAdd (slotRank H (cellProfile H).2 hT p w₀ (2 * j)) = _
      unfold slotRank
      rw [slotNext_occ occ j ho, headCutSeq_even, show 2 * j + 3 = 2 * (j + 1) + 1 by ring,
        headCutSeq_odd]
      rw [hf j hj ho])
    (by
      intro j hj ho
      show Multiplicative.ofAdd (slotRank H (cellProfile H).2 hT p w₀ (2 * j + 1)) = _
      unfold slotRank
      rw [slotNext_odd])
  have e := hmult.trans hsplit
  have e' := congrArg Multiplicative.toAdd e
  simp only [toAdd_prod, toAdd_mul, toAdd_pow, toAdd_ofAdd, smul_eq_mul] at e'
  exact htot.trans e'

end SkewRestorationBash
