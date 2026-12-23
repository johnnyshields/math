/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsHeadBlock
import SkewRestorationBash.Exit.CellsBoardTurn
import SkewRestorationBash.OrdinaryZeroGap

/-!
# The head block of a board with a square cut is the inverse of a board

The head block of the embedded negative inverse of a board with a square cut at `w + 1` is the
physical inverse of an ordinary board of the physical raw matrix on `Fin (w + 1)`, whose flags are
the retained head flags.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

theorem head_block_board {m N w : ℕ} (rows cols : Fin m ↪ Fin (N + 1))
    (B : Matrix (Fin m) (Fin m) CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (w + 1))
    (hw : w + 1 ≤ N + 1) :
    ∃ Ib : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      Ib.physicalInverse = (embeddedNegativeInverse rows cols B).submatrix
        (strideWindow (a := 0) (by omega : 0 + (w + 1) ≤ N + 1))
        (strideWindow (a := 0) (by omega : 0 + (w + 1) ≤ N + 1)) ∧
      (∀ x : Fin (w + 1), x ∈ Ib.rows ↔ ∃ i, (rows i).val = x.val) ∧
      (∀ x : Fin (w + 1), x ∈ Ib.cols ↔ ∃ j, (cols j).val = x.val) := by
  classical
  obtain ⟨s₁, e₁, f₁⟩ := head_block_props rows cols B hAB hBA hcut hw
  set Q := (embeddedNegativeInverse rows cols B).submatrix
    (strideWindow (a := 0) (by omega : 0 + (w + 1) ≤ N + 1))
    (strideWindow (a := 0) (by omega : 0 + (w + 1) ≤ N + 1)) with hQ
  let R : Finset (Fin (w + 1)) := Finset.univ.filter fun x => ∃ i, (rows i).val = x.val
  let C : Finset (Fin (w + 1)) := Finset.univ.filter fun x => ∃ j, (cols j).val = x.val
  have hRm : ∀ x, x ∈ R ↔ ∃ i, (rows i).val = x.val := by simp [R]
  have hCm : ∀ x, x ∈ C ↔ ∃ j, (cols j).val = x.val := by simp [C]
  have hsC : ∀ c r, c ∉ C → Q c r = 0 := fun c r hc => by
    by_contra h; exact hc ((hCm c).mpr (s₁ c r h).1)
  have hsR : ∀ c r, r ∉ R → Q c r = 0 := fun c r hr => by
    by_contra h; exact hr ((hRm r).mpr (s₁ c r h).2)
  let inv : Matrix C R CohField := Matrix.of fun c r => -Q c r
  have hraw : (physicalRawMatrix (w + 1)).submatrix (Function.Embedding.subtype (· ∈ R))
      (Function.Embedding.subtype (· ∈ C)) * inv = 1 := by
    ext x x'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Function.Embedding.coe_subtype, inv,
      Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
    have h := e₁ x x' ((hRm x).mp x.2) ((hRm x').mp x'.2)
    have hs : ∑ c : C, physicalRawMatrix (w + 1) (x : Fin (w + 1)) c * Q c x' =
        ∑ c, physicalRawMatrix (w + 1) (x : Fin (w + 1)) c * Q c x' := by
      rw [Finset.sum_coe_sort C (fun c => physicalRawMatrix (w + 1) (x : Fin (w + 1)) c * Q c x')]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      rw [hsC c x' hc, mul_zero]
    rw [hs, h, neg_neg]
    by_cases hxx : x = x'
    · subst hxx; simp
    · have : (x : Fin (w + 1)) ≠ x' := fun h' => hxx (Subtype.ext h')
      simp [Matrix.one_apply, hxx, this]
  have hinvraw : inv * (physicalRawMatrix (w + 1)).submatrix
      (Function.Embedding.subtype (· ∈ R)) (Function.Embedding.subtype (· ∈ C)) = 1 := by
    ext c c'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Function.Embedding.coe_subtype, inv,
      Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    have h := f₁ c c' ((hCm c).mp c.2) ((hCm c').mp c'.2)
    have hs : ∑ r : R, Q c r * physicalRawMatrix (w + 1) (r : Fin (w + 1)) c' =
        ∑ r, Q c r * physicalRawMatrix (w + 1) r c' := by
      rw [Finset.sum_coe_sort R (fun r => Q c r * physicalRawMatrix (w + 1) r c')]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      rw [hsR c r hr, zero_mul]
    rw [hs, h, neg_neg]
    by_cases hcc : c = c'
    · subst hcc; simp
    · have : (c : Fin (w + 1)) ≠ c' := fun h' => hcc (Subtype.ext h')
      simp [Matrix.one_apply, hcc, this]
  refine ⟨⟨R, C, inv, hraw, hinvraw⟩, ?_, hRm, hCm⟩
  apply Matrix.ext
  intro x y
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ R
    · change embeddedNegativeInverse (Function.Embedding.subtype (· ∈ R))
        (Function.Embedding.subtype (· ∈ C)) inv x y = Q x y
      have := embedded_entry_at_flags (Function.Embedding.subtype (· ∈ R))
        (Function.Embedding.subtype (· ∈ C)) inv ⟨x, hx⟩ ⟨y, hy⟩
      change embeddedNegativeInverse _ _ inv x y = _ at this
      rw [this]; simp [inv]
    · rw [OrdinaryGapBoard.input_absent _ hy, hsR x y hy]
  · rw [OrdinaryGapBoard.output_absent _ hx, hsC x y hx]

/-- The initial block of a first-start read is the physical inverse of a board of its head flags. -/
theorem firstStart_initial_board {D : SkewGluing.Diagram} {n p w : ℕ}
    {ht : (SkewGluing.cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w}
    {T : PowerSeries CohField} (B : FirstH8Start D (p := p) ht N T) :
    ∃ Ib : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      Ib.physicalInverse = N.initial ∧
      (∀ x : Fin (w + 1), x ∈ Ib.rows ↔ ∃ i, (B.rows i).val = x.val) ∧
      (∀ x : Fin (w + 1), x ∈ Ib.cols ↔ ∃ j, (B.cols j).val = x.val) := by
  obtain ⟨Ib, hIb, hr, hc⟩ := head_block_board (N := p + w) (w := w) B.rows B.cols B.inverse
    B.raw_mul_inv B.inv_mul_raw B.proper_cut (by omega)
  refine ⟨Ib, ?_, hr, hc⟩
  rw [hIb]
  have h := B.initial_read
  dsimp only at h
  rw [B.proper_read] at h
  exact h

end SkewRestorationBash
