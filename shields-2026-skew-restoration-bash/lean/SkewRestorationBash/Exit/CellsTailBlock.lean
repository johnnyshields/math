/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsHeadBoard

/-!
# The terminal block of an embedded negative inverse depends only on the terminal flags

If a board on `[0, p + w]` has a square cut before `p`, the block of its embedded negative inverse on
`[p, p + w]` is supported on the retained rows and columns inside `[p, p + w]` and is the two-sided
inverse, up to sign, of the raw terminal matrix restricted to them.  It is the physical inverse of an
ordinary board of the physical raw matrix on `Fin (w + 1)`.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Tail

variable {m N w p : ℕ}

theorem tail_block_props (rows cols : Fin m ↪ Fin (N + 1)) (B : Matrix (Fin m) (Fin m) CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) p)
    (hN : p + w = N) :
    let f : Fin (w + 1) → Fin (N + 1) := strideWindow (a := p) (by omega : p + (w + 1) ≤ N + 1)
    let Q := (embeddedNegativeInverse rows cols B).submatrix f f
    (∀ x y, Q x y ≠ 0 → (∃ j, (cols j).val = p + x.val) ∧ (∃ i, (rows i).val = p + y.val)) ∧
    (∀ x x', (∃ i, (rows i).val = p + x.val) → (∃ i, (rows i).val = p + x'.val) →
      ∑ c, physicalRawMatrix (w + 1) x c * Q c x' = -(if x = x' then 1 else 0)) ∧
    (∀ x x', (∃ j, (cols j).val = p + x.val) → (∃ j, (cols j).val = p + x'.val) →
      ∑ r, Q x r * physicalRawMatrix (w + 1) r x' = -(if x = x' then 1 else 0)) := by
  classical
  intro f Q
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have := congrArg Fin.val hab
    simpa [f, strideWindow] using this
  have hfv (x : Fin (w + 1)) : (f x).val = p + x.val := by simp [f, strideWindow]
  have hvan : ∀ x y : Fin (N + 1), x.val < p → p ≤ y.val →
      embeddedNegativeInverse rows cols B x y = 0 := by
    intro x y hx hy
    exact cells_cuts_inverse_label_vanishes rows cols (fun i => (rows i).val)
      (fun i => (cols i).val) (fun _ => rfl) (fun _ => rfl) {p}
      (fun L hL i => by simp only [Finset.mem_singleton] at hL; subst hL; exact hcut i) B hAB hBA
      x y (cutLabel_lt_of_cut {p} x y (c := p) (by simp) hx hy)
  have hRm (x c : Fin (w + 1)) :
      physicalRawMatrix (w + 1) x c = physicalRawMatrix (N + 1) (f x) (f c) := by
    rw [physical_raw_matrix_apply, physical_raw_matrix_apply, hfv, hfv]
    congr 1
    push_cast
    ring
  have hout (c : Fin (N + 1)) (hc : c ∉ Set.range f) : c.val < p := by
    by_contra hlt
    exact hc ⟨⟨c.val - p, by omega⟩, Fin.ext (by simp only [hfv]; omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    constructor
    · by_contra hn
      apply hxy
      have : f x ∉ Set.range cols := by
        rintro ⟨j, hj⟩
        exact hn ⟨j, by rw [hj, hfv]⟩
      exact embedded_entry_zero rows cols B (f x) (f y) (Or.inl this)
    · by_contra hn
      apply hxy
      have : f y ∉ Set.range rows := by
        rintro ⟨i, hi⟩
        exact hn ⟨i, by rw [hi, hfv]⟩
      exact embedded_entry_zero rows cols B (f x) (f y) (Or.inr this)
  · rintro x x' ⟨i, hi⟩ ⟨i', hi'⟩
    have hxi : rows i = f x := Fin.ext (by rw [hfv]; exact hi)
    have hxi' : rows i' = f x' := Fin.ext (by rw [hfv]; exact hi')
    have hL := embedded_left_relation rows cols B hAB i i'
    rw [hxi, hxi'] at hL
    have hδ : (if i = i' then (1 : CohField) else 0) = if x = x' then 1 else 0 := by
      by_cases h : x = x'
      · have : i = i' := rows.injective (by rw [hxi, hxi', h])
        simp [h, this]
      · have : ¬ i = i' := fun e => h (hfinj (by rw [← hxi, ← hxi', e]))
        simp [h, this]
    rw [← hδ, ← hL]
    symm
    rw [← Fintype.sum_of_injective f hfinj
      (fun c => physicalRawMatrix (w + 1) x c * Q c x')
      (fun c => physicalRawMatrix (N + 1) (f x) c * embeddedNegativeInverse rows cols B c (f x'))
      (fun c hc => by
        rw [hvan c (f x') (hout c hc) (by rw [hfv]; omega), mul_zero])
      (fun c => by simp only [Q, Matrix.submatrix_apply]; rw [hRm])]
  · rintro x x' ⟨j, hj⟩ ⟨j', hj'⟩
    have hxj : cols j = f x := Fin.ext (by rw [hfv]; exact hj)
    have hxj' : cols j' = f x' := Fin.ext (by rw [hfv]; exact hj')
    have hR := embedded_right_relation rows cols B hBA j j'
    rw [hxj, hxj'] at hR
    have hδ : (if j = j' then (1 : CohField) else 0) = if x = x' then 1 else 0 := by
      by_cases h : x = x'
      · have : j = j' := cols.injective (by rw [hxj, hxj', h])
        simp [h, this]
      · have : ¬ j = j' := fun e => h (hfinj (by rw [← hxj, ← hxj', e]))
        simp [h, this]
    rw [← hδ, ← hR]
    symm
    rw [← Fintype.sum_of_injective f hfinj
      (fun r => Q x r * physicalRawMatrix (w + 1) r x')
      (fun r => embeddedNegativeInverse rows cols B (f x) r * physicalRawMatrix (N + 1) r (f x'))
      (fun r hr => by
        rw [physical_raw_neg_zero r (f x') (by have := hout r hr; rw [hfv]; omega), mul_zero])
      (fun r => by simp only [Q, Matrix.submatrix_apply]; rw [hRm])]

/-- Two boards with square cuts before `p` and the same retained rows and columns on `[p, p + w]` have
the same terminal block. -/
theorem tail_block_eq {m m' N w p : ℕ} (hN : p + w = N)
    (rows cols : Fin m ↪ Fin (N + 1)) (B : Matrix (Fin m) (Fin m) CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) p)
    (rows' cols' : Fin m' ↪ Fin (N + 1)) (B' : Matrix (Fin m') (Fin m') CohField)
    (hAB' : (physicalRawMatrix (N + 1)).submatrix rows' cols' * B' = 1)
    (hBA' : B' * (physicalRawMatrix (N + 1)).submatrix rows' cols' = 1)
    (hcut' : HasSquareCutBefore (fun i => (rows' i).val) (fun i => (cols' i).val) p)
    (hr : ∀ x : Fin (w + 1), (∃ i, (rows i).val = p + x.val) ↔ (∃ i, (rows' i).val = p + x.val))
    (hc : ∀ x : Fin (w + 1), (∃ j, (cols j).val = p + x.val) ↔ (∃ j, (cols' j).val = p + x.val)) :
    (embeddedNegativeInverse rows cols B).submatrix
        (strideWindow (a := p) (by omega : p + (w + 1) ≤ N + 1))
        (strideWindow (a := p) (by omega : p + (w + 1) ≤ N + 1)) =
      (embeddedNegativeInverse rows' cols' B').submatrix
        (strideWindow (a := p) (by omega : p + (w + 1) ≤ N + 1))
        (strideWindow (a := p) (by omega : p + (w + 1) ≤ N + 1)) := by
  obtain ⟨s₁, e₁, f₁⟩ := tail_block_props rows cols B hAB hBA hcut hN
  obtain ⟨s₂, e₂, f₂⟩ := tail_block_props rows' cols' B' hAB' hBA' hcut' hN
  refine head_inverse_unique (fun x => ∃ i, (rows i).val = p + x.val)
    (fun x => ∃ j, (cols j).val = p + x.val) (physicalRawMatrix (w + 1)) _ _ s₁
    (fun x y h => ⟨(hc x).mpr (s₂ x y h).1, (hr y).mpr (s₂ x y h).2⟩)
    e₁ (fun r r' h h' => e₂ r r' ((hr r).mp h) ((hr r').mp h')) f₁

end Tail

end SkewRestorationBash
