/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsAffine
import SkewRestorationBash.OrdinaryNoTailsMoving

/-!
# The proper panel keeps both endpoint zeros in the original gauge

The genuine deletion is a zero output row and a zero input column. Both stay
zero under the actual lower conjugation. In particular the regular part of
the column used for the original moving connection has zero constant.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section EndSupport

variable {K I : Type*} [Field K] [Fintype I] {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1)) K

private theorem no_tail_proper_end_support (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (B : Matrix I I K) (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) :
    let P := embeddedNegativeInverse (Function.Embedding.inl.trans rows)
      (Function.Embedding.inl.trans cols) B
    (∀ j, P 0 j = 0) ∧ ∀ i, P i (Fin.last w) = 0 := by
  intro P
  let E := ((1 : Mat).submatrix (cols ∘ Sum.inl) id).transpose
  let F := (1 : Mat).submatrix (rows ∘ Sum.inl) id
  have e0 (k : I) : E 0 k = 0 := by
    change (1 : Mat) (cols (Sum.inl k)) 0 = 0
    apply Matrix.one_apply_ne
    intro h
    have he := cols.injective (h.trans hc.symm)
    cases he
  have f0 (k : I) : F k (Fin.last w) = 0 := by
    change (1 : Mat) (rows (Sum.inl k)) (Fin.last w) = 0
    apply Matrix.one_apply_ne
    intro h
    have he := rows.injective (h.trans hr.symm)
    cases he
  constructor
  · intro j
    change (-(E * B * F)) 0 j = 0
    rw [Matrix.neg_apply, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [e0, zero_mul, Finset.sum_const_zero, neg_zero]
  · intro i
    change (-(E * B * F)) i (Fin.last w) = 0
    rw [Matrix.neg_apply, Matrix.mul_apply]
    simp only [f0, mul_zero, Finset.sum_const_zero, neg_zero]

private theorem no_tail_gauge_preserves_end_support (g : ℕ → K) (h : g 0 = 1) (P : Mat)
    (hr : ∀ j, P 0 j = 0) (hc : ∀ i, P i (Fin.last w) = 0) :
    (∀ j, normalizedInverse (toeplitzGaugeUnit (w + 1) h) P 0 j = 0) ∧
      ∀ i, normalizedInverse (toeplitzGaugeUnit (w + 1) h) P i (Fin.last w) = 0 := by
  let A := Shields.toeplitzLower (Shields.recipCoeff g) (w + 1)
  let B := Shields.toeplitzLower g (w + 1)
  have hAP (j : Fin (w + 1)) : (A * P) 0 j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : i = 0
    · rw [h0, hr, mul_zero]
    · have he : ¬ i.val ≤ 0 := fun hi => h0 (Fin.ext (Nat.le_zero.mp hi))
      change Shields.toeplitzLower (Shields.recipCoeff g) (w + 1) 0 i * P i j = 0
      rw [Shields.toeplitzLower_apply, Fin.val_zero, ite_eq_right he, zero_mul]
  have hPB (i : Fin (w + 1)) : (P * B) i (Fin.last w) = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hl : j = Fin.last w
    · rw [hl, hc, zero_mul]
    · have he : ¬ w ≤ j.val := by
        intro h'
        have := j.isLt
        exact hl (Fin.ext (by change j.val = w; omega))
      change P i j * Shields.toeplitzLower g (w + 1) j (Fin.last w) = 0
      rw [Shields.toeplitzLower_apply, Fin.val_last, ite_eq_right he, mul_zero]
  constructor
  · intro j
    change (A * P * B) 0 j = 0
    rw [Matrix.mul_apply]
    simp only [hAP, zero_mul, Finset.sum_const_zero]
  · intro i
    change (A * P * B) i (Fin.last w) = 0
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hPB, mul_zero, Finset.sum_const_zero]

/-- The regular panel has zero first output row and zero last input column
with both original cap factors retained. Consequently every regular moving
multiplier read from this panel has zero main diagonal. -/
theorem ordinary_no_tail_regular_ends (a g : ℕ → K) (hg : g 0 = 1)
    (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (B : Matrix I I K)
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) :
    let P := (noTailBorderParts a rows cols B (toeplitzGaugeUnit (w + 1) hg)).1
    (∀ j, P 0 j = 0) ∧ (∀ i, P i (Fin.last w) = 0) ∧
      ∀ q i, noTailColumnMultiplier P q i i = 0 := by
  intro P
  obtain ⟨hR, hC⟩ := no_tail_proper_end_support rows cols B hr hc
  obtain ⟨h₁, h₂⟩ := no_tail_gauge_preserves_end_support g hg _ hR hC
  change (∀ j, P 0 j = 0) at h₁
  change (∀ i, P i (Fin.last w) = 0) at h₂
  refine ⟨h₁, h₂, fun q i => ?_⟩
  simp only [noTailColumnMultiplier, Matrix.of_apply, le_refl, ite_true, Nat.sub_self]
  exact h₁ q

end EndSupport

end SkewRestorationBash
