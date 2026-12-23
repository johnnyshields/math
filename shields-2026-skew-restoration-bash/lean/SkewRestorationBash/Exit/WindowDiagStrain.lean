/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.WindowEntryForm
import SkewRestorationBash.Exit.PoleOfEntries

/-!
# A diagonal strain with no pole vanishes

For the adjacent private windows of a read, with upper support at most `B > 0`, and the adjacent
energy identity `∑ x² = cc ∑ x` on the offset-`B` diagonal for a coefficient `cc` that is the image
of an element `ccA` of the original rational field: if at every selected prime of a connected
diagram either `ccA` is regular or every offset-`B` entry is regular, then every offset-`B` entry
of every adjacent change is zero.  This is the "no pole" step of the repeated-board argument: the
entries are numerators over the proper determinant of weight `properWeight - B`, below that of the
determinant, so a polynomial remainder with no pole is zero.

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
  SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

-- TODO-COPIED: `shift_diagonal`, `shift_diagonal_zero` and `sum_trace` of `BalancedLocalEnergy.lean`.
private theorem shift_diagonal'' {d : ℕ} (q : ℕ) (X : Matrix (Fin d) (Fin d) CohField) (i j : Fin d)
    (h : j.val = i.val + q) : (ordinaryStrideShift CohField d q * X) j j = X i j := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [ordinaryStrideShift, h]
  · intro k _ hk
    have hk' : j.val ≠ k.val + q := by
      intro h'
      apply hk
      exact Fin.ext (by omega)
    simp [ordinaryStrideShift, hk']
  · simp

private theorem shift_diagonal_zero'' {d : ℕ} (q : ℕ) (X : Matrix (Fin d) (Fin d) CohField)
    (j : Fin d) (h : j.val < q) : (ordinaryStrideShift CohField d q * X) j j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk' : j.val ≠ k.val + q := by omega
  simp [ordinaryStrideShift, hk']

private theorem sum_trace'' {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) CohField) (q L : ℕ) :
    (∑ j : Fin L, Matrix.trace (ordinaryStrideShift CohField d q * (A (j.val + 1) - A j.val))) =
      Matrix.trace (ordinaryStrideShift CohField d q * (A L - A 0)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => Matrix.trace (ordinaryStrideShift CohField d q * (A (j + 1) - A j))) L]
  simpa only [mul_sub, Matrix.trace_sub] using
    Finset.sum_range_sub (fun j => Matrix.trace (ordinaryStrideShift CohField d q * A j)) L

/-- **A diagonal strain with no pole vanishes.** -/
theorem window_diag_strain_zero {N M w' w B : ℕ} (R : NoTailRead N) (a : ℕ → ℕ)
    (ha : ∀ j < M, a j + (w' + 1) ≤ N + 1)
    (hc0 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j))
    (hc1 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j + (w' + 1)))
    (hB0 : 0 < B) (hBd : B < w' + 1) (cc : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces (fun j => noTailWindow R (a j) (w' + 1)) cc M w)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut B
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)))
    (ccA : actualField) (hccA : positiveRawEmbedding ccA = cc 1 B)
    (hreg : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (c : SelectedCoordinate P hP),
      (∃ z, c.regularEmbedding z = ccA) ∨
        ∀ j, j + 1 < M → ∀ i k : Fin (w' + 1), k.val = i.val + B →
          ∃ z, positiveRawEmbedding (c.regularEmbedding z) =
            (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)) i k) :
    ∀ j, j + 1 < M → ∀ i k : Fin (w' + 1), k.val = i.val + B →
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)) i k = 0 := by
  classical
  set T := ordinaryStrideShift CohField (w' + 1) B with hT
  let A : ℕ → Matrix (Fin (w' + 1)) (Fin (w' + 1)) CohField :=
    fun j => noTailWindow R (a j) (w' + 1)
  let det := (properJT R).det
  have hent : ∀ (j : Fin (M - 1)) (i : Fin (w' + 1)), ∃ Num : Lambda,
      (T * (A (j.val + 1) - A j.val)) i i =
        positiveRawEmbedding (originalMap Num / originalMap det) ∧
      (∀ d : ℕ, (d : ℤ) = properWeight R - B → IsWeightedHomogeneous rawWeight Num d) ∧
      (properWeight R - B < 0 → Num = 0) := by
    intro j i
    have hj : j.val + 1 < M := by have := j.isLt; omega
    by_cases hi : B ≤ i.val
    · have hisz : i.val - B < w' + 1 := by omega
      obtain ⟨Num, h1, h2, h3⟩ := window_entry_form R (ha j.val (by omega)) (ha (j.val + 1) hj)
        (hc0 j.val (by omega)) (hc1 j.val (by omega)) (hc0 _ hj) (hc1 _ hj) (hUpper j.val hj)
        ⟨i.val - B, hisz⟩ i (by simp only; omega)
      refine ⟨Num, ?_, h2, h3⟩
      rw [shift_diagonal'' B _ ⟨i.val - B, hisz⟩ i (by simp only; omega)]
      exact h1
    · refine ⟨0, ?_, fun d _ => isWeightedHomogeneous_zero _ _ _, fun _ => rfl⟩
      rw [shift_diagonal_zero'' B _ i (by omega)]
      simp
  choose Xn hXe hXh hXneg using hent
  let x : Fin (M - 1) × Fin (w' + 1) → actualField :=
    fun q => originalMap (Xn q.1 q.2) / originalMap det
  have hid : ∑ q : Fin (M - 1) × Fin (w' + 1), x q ^ 2 = ccA * ∑ q, x q := by
    have hE := ordinary_balanced_adjacent_private_energy (d := w' + 1) A cc obs B hBd hUpper
    have htr : Matrix.trace (T * (A (M - 1) - A 0)) =
        ∑ j : Fin (M - 1), ∑ i : Fin (w' + 1), (T * (A (j.val + 1) - A j.val)) i i := by
      rw [← sum_trace'' A B (M - 1)]
      simp only [Matrix.trace, Matrix.diag_apply]
      rfl
    rw [htr] at hE
    apply positiveRawEmbedding.injective
    have hq : ∀ q : Fin (M - 1) × Fin (w' + 1), positiveRawEmbedding (x q) =
        (T * (A (q.1.val + 1) - A q.1.val)) q.2 q.2 := fun q => (hXe q.1 q.2).symm
    simp only [map_sum, map_pow, map_mul, hccA, hq, Fintype.sum_prod_type]
    exact hE
  -- every numerator vanishes
  have hX0 : ∀ q : Fin (M - 1) × Fin (w' + 1), Xn q.1 q.2 = 0 := by
    by_cases hneg : properWeight R - B < 0
    · exact fun q => hXneg q.1 q.2 hneg
    push Not at hneg
    obtain ⟨comps, p, hdetp, hprime, hsel, hdet0⟩ := properDet_factor R
    have hpw : 0 ≤ properWeight R := by omega
    have hn : (((properWeight R - B).toNat : ℕ) : ℤ) = properWeight R - B :=
      Int.toNat_of_nonneg hneg
    have hm : (((properWeight R).toNat : ℕ) : ℤ) = properWeight R := Int.toNat_of_nonneg hpw
    have hnm : (properWeight R - B).toNat < (properWeight R).toNat := by omega
    have hdetW : IsWeightedHomogeneous rawWeight det (properWeight R).toNat :=
      det_hh_weighted (wholeProperRowFlags (cellProfile R.diagram).2)
        (wholeProperColFlags (cellProfile R.diagram).2) _ hm
    have hX : ∀ q ∈ (Finset.univ : Finset (Fin (M - 1) × Fin (w' + 1))),
        IsWeightedHomogeneous rawWeight (Xn q.1 q.2) (properWeight R - B).toNat :=
      fun q _ => hXh q.1 q.2 _ hn
    have key := strain_vanishes Finset.univ (fun q : Fin (M - 1) × Fin (w' + 1) => Xn q.1 q.2) det
      hdetW hX hnm comps p hprime hdetp hsel ccA hid (by
        intro C hC D hD c hcD
        rcases hreg D hD c with h | h
        · exact Or.inl h
        · right
          intro q _
          have hj : q.1.val + 1 < M := by have := q.1.isLt; omega
          by_cases hk : B ≤ q.2.val
          · have hisz : q.2.val - B < w' + 1 := by omega
            obtain ⟨z, hz⟩ := h q.1.val hj ⟨q.2.val - B, hisz⟩ q.2 (by simp only; omega)
            refine ⟨z, ?_⟩
            apply positiveRawEmbedding.injective
            rw [hz]
            have := hXe q.1 q.2
            rw [shift_diagonal'' B _ ⟨q.2.val - B, hisz⟩ q.2 (by simp only; omega)] at this
            exact this
          · refine ⟨0, ?_⟩
            apply positiveRawEmbedding.injective
            have := hXe q.1 q.2
            rw [shift_diagonal_zero'' B _ q.2 (by omega)] at this
            rw [map_zero, map_zero]
            exact this)
    exact fun q => key q (Finset.mem_univ q)
  intro j hj i k hik
  have hjM : j < M - 1 := by omega
  have h1 := hXe ⟨j, hjM⟩ k
  rw [hX0 (⟨j, hjM⟩, k), map_zero, zero_div, map_zero,
    shift_diagonal'' B _ i k hik] at h1
  exact h1

end SkewRestorationBash
