/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedLocalEnergy
import SkewRestorationBash.BalancedPlacedCounts

/-!
# The signed count of a changing selected prime, in the selected local ring

If the cleared stride-one connection coefficient has a positive integer residue `μ` at the selected
prime, and some placed-prime indicator changes between adjacent private windows, then the first
window carries more placed copies than the last, and more than the common source count
`n = (first + last) / 2`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The number of placed-prime corners at offset `B` in the private window starting at `a`. -/
noncomputable def windowCount {N : ℕ} (R : NoTailRead N) (π : Lambda) (a B w' : ℕ) : ℤ :=
  ∑ i : Fin (w' + 1), windowBit R π a B i.val

theorem windowBit_bin {N : ℕ} (R : NoTailRead N) (π : Lambda) (a B i : ℕ) :
    windowBit R π a B i = 0 ∨ windowBit R π a B i = 1 := by
  unfold windowBit
  by_cases h : B ≤ i ∧ a + i < N + 1
  · simp only [h, and_self, ↓reduceDIte]
    unfold placedBit
    by_cases hp : OrdinaryPlacedPrivatePrime R ⟨a + (i - B), by omega⟩ ⟨a + i, h.2⟩ π <;> simp [hp]
  · rw [dite_eq_right_iff.mpr (fun hh => absurd hh h)]
    exact Or.inl rfl

/-- **The signed count in the local ring.**  Under the hypotheses of the adjacent double residue,
an integer residue `μ` of the cleared stride-one coefficient and one changing indicator, either
`μ > 0` and the first count exceeds the last and exceeds `n`, or `μ < 0` and the last count exceeds
the first and exceeds `n`, when `first + last = 2 n`. -/
theorem local_signed_count {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {N M w' : ℕ} (R : NoTailRead N)
    (hR : IsConnectedSkew R.diagram) (a : ℕ → ℕ)
    (ha : ∀ j < M, a j + (w' + 1) ≤ N + 1) (ha0 : ∀ j < M, 0 < a j)
    (hc0 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j))
    (hc1 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j + (w' + 1)))
    (hB : CornerGluing.span D < w' + 1) {w : ℕ} (cc : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces (fun j => noTailWindow R (a j) (w' + 1)) cc M w)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut (CornerGluing.span D)
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)))
    (zc : c.RegularRing)
    (hzc : privatePhysicalLocal c zc =
      privatePhysicalLocal c (selectedBirthMonic c) * cc 1 (CornerGluing.span D))
    (μ : ℤ) (hz : c.regularResidue zc = (μ : OtherField c.top))
    (hChange : ∃ (j : Fin (M - 1)) (i : Fin (w' + 1)),
      windowBit R (CornerGluing.cellSchur D hD.1) (a j.val) (CornerGluing.span D) i.val ≠
        windowBit R (CornerGluing.cellSchur D hD.1) (a (j.val + 1)) (CornerGluing.span D) i.val)
    (n : ℤ) (hPair : windowCount R (CornerGluing.cellSchur D hD.1) (a 0) (CornerGluing.span D) w' +
      windowCount R (CornerGluing.cellSchur D hD.1) (a (M - 1)) (CornerGluing.span D) w' = 2 * n) :
    (0 < μ ∧
      windowCount R (CornerGluing.cellSchur D hD.1) (a (M - 1)) (CornerGluing.span D) w' <
        windowCount R (CornerGluing.cellSchur D hD.1) (a 0) (CornerGluing.span D) w' ∧
      n < windowCount R (CornerGluing.cellSchur D hD.1) (a 0) (CornerGluing.span D) w') ∨
    (μ < 0 ∧
      windowCount R (CornerGluing.cellSchur D hD.1) (a 0) (CornerGluing.span D) w' <
        windowCount R (CornerGluing.cellSchur D hD.1) (a (M - 1)) (CornerGluing.span D) w' ∧
      n < windowCount R (CornerGluing.cellSchur D hD.1) (a (M - 1)) (CornerGluing.span D) w') := by
  classical
  set B := CornerGluing.span D with hBdef
  set π := CornerGluing.cellSchur D hD.1 with hπ
  have he := private_local_double_residue c R hR a ha ha0 hc0 hc1 hB cc obs hUpper zc hzc
  rw [hz] at he
  have he' : ∑ j : Fin (M - 1), ∑ i : Fin (w' + 1),
      (windowBit R π (a j.val) B i.val - windowBit R π (a (j.val + 1)) B i.val) ^ 2 =
      μ * ∑ j : Fin (M - 1), ∑ i : Fin (w' + 1),
        (windowBit R π (a j.val) B i.val - windowBit R π (a (j.val + 1)) B i.val) := by
    exact_mod_cast he
  have htel : ∑ j : Fin (M - 1), ∑ i : Fin (w' + 1),
      (windowBit R π (a j.val) B i.val - windowBit R π (a (j.val + 1)) B i.val) =
        windowCount R π (a 0) B w' - windowCount R π (a (M - 1)) B w' := by
    have h1 : ∀ j : ℕ, ∑ i : Fin (w' + 1),
        (windowBit R π (a j) B i.val - windowBit R π (a (j + 1)) B i.val) =
          windowCount R π (a j) B w' - windowCount R π (a (j + 1)) B w' := fun j => by
      unfold windowCount
      rw [Finset.sum_sub_distrib]
    simp only [h1]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => windowCount R π (a j) B w' - windowCount R π (a (j + 1)) B w') (M - 1)]
    exact Finset.sum_range_sub' (fun j => windowCount R π (a j) B w') (M - 1)
  rw [htel] at he'
  obtain ⟨j, i, hji⟩ := hChange
  have hsq : 0 < ∑ j : Fin (M - 1), ∑ i : Fin (w' + 1),
      (windowBit R π (a j.val) B i.val - windowBit R π (a (j.val + 1)) B i.val) ^ 2 := by
    apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
    refine ⟨j, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos' (fun k _ => sq_nonneg _)
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have hne := sub_ne_zero.mpr hji
    positivity
  rw [he'] at hsq
  rcases mul_pos_iff.mp hsq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1, ?_, ?_⟩ <;> linarith
  · right
    refine ⟨h1, ?_, ?_⟩ <;> linarith

/-- **The corners of a private window are placed copies with starts in the window.**  The number of
offset-`B` placed-prime corners of the private window starting at `a > 0` is at most the number of
positions in `[a, a + w' - B]` carrying a placed copy of `π`: the corner at position `i` has
start `a + (i - B)`. -/
theorem windowCount_le_privatePlaced {N : ℕ} (R : NoTailRead N) (π : Lambda) (a B w' : ℕ)
    (ha0 : 0 < a) :
    windowCount R π a B w' ≤ (privatePlacedCount R π a (a + w' - B) : ℤ) := by
  classical
  let S : Finset (Fin (w' + 1)) := Finset.univ.filter fun i => windowBit R π a B i.val = 1
  have hcount : windowCount R π a B w' = (S.card : ℤ) := by
    unfold windowCount
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases windowBit_bin R π a B i.val with h | h <;> simp [h]
  rw [hcount]
  have hle : S.card ≤ privatePlacedCount R π a (a + w' - B) := by
    unfold privatePlacedCount
    refine Finset.card_le_card_of_injOn (fun i => a + (i.val - B)) ?_ ?_
    · intro i hi
      have hi' : windowBit R π a B i.val = 1 := (Finset.mem_filter.mp hi).2
      have hh : B ≤ i.val ∧ a + i.val < N + 1 := by
        by_contra hn
        unfold windowBit at hi'
        rw [dite_eq_right_iff.mpr (fun hh => absurd hh hn)] at hi'
        exact absurd hi' (by norm_num)
      unfold windowBit at hi'
      simp only [hh, and_self, ↓reduceDIte] at hi'
      have hp : OrdinaryPlacedPrivatePrime R ⟨a + (i.val - B), by omega⟩ ⟨a + i.val, hh.2⟩ π := by
        by_contra hn
        unfold placedBit at hi'
        simp [hn] at hi'
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by have := i.isLt; omega⟩, by omega, ⟨a + i.val, hh.2⟩, by omega, ?_⟩
      exact hp
    · intro i hi j hj hij
      have hi' : windowBit R π a B i.val = 1 := (Finset.mem_filter.mp hi).2
      have hj' : windowBit R π a B j.val = 1 := (Finset.mem_filter.mp hj).2
      have hBi : B ≤ i.val := by
        by_contra hn
        unfold windowBit at hi'
        rw [dite_eq_right_iff.mpr (fun hh => absurd hh.1 hn)] at hi'
        exact absurd hi' (by norm_num)
      have hBj : B ≤ j.val := by
        by_contra hn
        unfold windowBit at hj'
        rw [dite_eq_right_iff.mpr (fun hh => absurd hh.1 hn)] at hj'
        exact absurd hj' (by norm_num)
      apply Fin.ext
      change a + (i.val - B) = a + (j.val - B) at hij
      omega
  exact_mod_cast hle

end SkewRestorationBash
