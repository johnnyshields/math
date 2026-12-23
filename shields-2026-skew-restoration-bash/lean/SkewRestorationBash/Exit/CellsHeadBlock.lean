/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsCutLabel
import SkewRestorationBash.Exit.CellsFirstStartData
import SkewRestorationBash.Exit.CellsQCutLower

/-!
# The head block of an embedded negative inverse depends only on the head flags

If a board has a square cut at `w + 1`, the block of its embedded negative inverse on
`[0, w]` is determined by the sets of retained rows and columns inside `[0, w]`: it is supported on
them and is the two-sided inverse, up to sign, of the raw head matrix restricted to them.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField letterOf)

section Unique

variable {w : ℕ}

/-- Two supported two-sided inverses of the same restriction of a matrix agree. -/
theorem head_inverse_unique (Er Ec : Fin (w + 1) → Prop) (Rm Q₁ Q₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (s₁ : ∀ x y, Q₁ x y ≠ 0 → Ec x ∧ Er y) (s₂ : ∀ x y, Q₂ x y ≠ 0 → Ec x ∧ Er y)
    (e₁ : ∀ r r', Er r → Er r' → ∑ c, Rm r c * Q₁ c r' = -(if r = r' then 1 else 0))
    (e₂ : ∀ r r', Er r → Er r' → ∑ c, Rm r c * Q₂ c r' = -(if r = r' then 1 else 0))
    (f₁ : ∀ c c', Ec c → Ec c' → ∑ r, Q₁ c r * Rm r c' = -(if c = c' then 1 else 0)) :
    Q₁ = Q₂ := by
  classical
  ext x y
  by_cases hx : Ec x
  · by_cases hy : Er y
    · -- Q₁ x y = Q₂ x y via the double sum
      have h1 : ∑ c', (∑ r, Q₁ x r * Rm r c') * Q₂ c' y = -Q₂ x y := by
        have : ∀ c', (∑ r, Q₁ x r * Rm r c') * Q₂ c' y =
            if c' = x then -Q₂ x y else 0 := by
          intro c'
          by_cases hc : Ec c'
          · rw [f₁ x c' hx hc]
            by_cases hxc : x = c'
            · subst hxc; simp
            · simp [hxc, Ne.symm hxc]
          · have : Q₂ c' y = 0 := by
              by_contra hne; exact hc (s₂ c' y hne).1
            simp [this, show c' ≠ x from fun h => hc (h ▸ hx)]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have h2 : ∑ c', (∑ r, Q₁ x r * Rm r c') * Q₂ c' y = -Q₁ x y := by
        have : ∑ c', (∑ r, Q₁ x r * Rm r c') * Q₂ c' y =
            ∑ r, Q₁ x r * ∑ c', Rm r c' * Q₂ c' y := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c' _ => by ring
        rw [this]
        have : ∀ r, Q₁ x r * ∑ c', Rm r c' * Q₂ c' y = if r = y then -Q₁ x y else 0 := by
          intro r
          by_cases hr : Er r
          · rw [e₂ r y hr hy]
            by_cases hry : r = y
            · subst hry; simp
            · simp [hry]
          · have : Q₁ x r = 0 := by
              by_contra hne; exact hr (s₁ x r hne).2
            simp [this, show r ≠ y from fun h => hr (h ▸ hy)]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have := h1.symm.trans h2
      exact (neg_inj.mp this).symm
    · have a : Q₁ x y = 0 := by by_contra h; exact hy (s₁ x y h).2
      have b : Q₂ x y = 0 := by by_contra h; exact hy (s₂ x y h).2
      rw [a, b]
  · have a : Q₁ x y = 0 := by by_contra h; exact hx (s₁ x y h).1
    have b : Q₂ x y = 0 := by by_contra h; exact hx (s₂ x y h).1
    rw [a, b]

end Unique


section Board

variable {m N w : ℕ}

/-- Row-side position-level inverse relation of an embedded negative inverse. -/
theorem embedded_left_relation (rows cols : Fin m ↪ Fin (N + 1)) (B : Matrix (Fin m) (Fin m) CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1) (i i' : Fin m) :
    ∑ c : Fin (N + 1), physicalRawMatrix (N + 1) (rows i) c *
        embeddedNegativeInverse rows cols B c (rows i') = -(if i = i' then 1 else 0) := by
  classical
  have h := congrFun (congrFun hAB i) i'
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply] at h
  rw [← Fintype.sum_of_injective cols cols.injective
    (fun j => physicalRawMatrix (N + 1) (rows i) (cols j) * (-B j i'))
    (fun c => physicalRawMatrix (N + 1) (rows i) c *
      embeddedNegativeInverse rows cols B c (rows i'))
    (fun c hc => by
      rw [embedded_entry_zero rows cols B c (rows i') (Or.inl hc), mul_zero])
    (fun j => by rw [embedded_inverse_apply_embed])]
  simp only [mul_neg, Finset.sum_neg_distrib, h]

/-- Column-side position-level inverse relation of an embedded negative inverse. -/
theorem embedded_right_relation (rows cols : Fin m ↪ Fin (N + 1)) (B : Matrix (Fin m) (Fin m) CohField)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1) (j j' : Fin m) :
    ∑ r : Fin (N + 1), embeddedNegativeInverse rows cols B (cols j) r *
        physicalRawMatrix (N + 1) r (cols j') = -(if j = j' then 1 else 0) := by
  classical
  have h := congrFun (congrFun hBA j) j'
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply] at h
  rw [← Fintype.sum_of_injective rows rows.injective
    (fun i => (-B j i) * physicalRawMatrix (N + 1) (rows i) (cols j'))
    (fun r => embeddedNegativeInverse rows cols B (cols j) r * physicalRawMatrix (N + 1) r (cols j'))
    (fun r hr => by
      rw [embedded_entry_zero rows cols B (cols j) r (Or.inr hr), zero_mul])
    (fun i => by rw [embedded_inverse_apply_embed])]
  simp only [neg_mul, Finset.sum_neg_distrib, h]


theorem physical_raw_neg_zero {K : ℕ} (a b : Fin K) (h : a.val < b.val) : physicalRawMatrix K a b = 0 := by
  rw [physical_raw_matrix_apply]
  have : ((a.val : ℤ) - (b.val : ℤ)) < 0 := by omega
  simp [letterOf, this]

/-- Properties of the head block of a board with a square cut at `w + 1`. -/
theorem head_block_props (rows cols : Fin m ↪ Fin (N + 1)) (B : Matrix (Fin m) (Fin m) CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (w + 1))
    (hw : w + 1 ≤ N + 1) :
    let f : Fin (w + 1) → Fin (N + 1) := strideWindow (a := 0) (by omega : 0 + (w + 1) ≤ N + 1)
    let Q := (embeddedNegativeInverse rows cols B).submatrix f f
    (∀ x y, Q x y ≠ 0 → (∃ j, (cols j).val = x.val) ∧ (∃ i, (rows i).val = y.val)) ∧
    (∀ x x', (∃ i, (rows i).val = x.val) → (∃ i, (rows i).val = x'.val) →
      ∑ c, physicalRawMatrix (w + 1) x c * Q c x' = -(if x = x' then 1 else 0)) ∧
    (∀ x x', (∃ j, (cols j).val = x.val) → (∃ j, (cols j).val = x'.val) →
      ∑ r, Q x r * physicalRawMatrix (w + 1) r x' = -(if x = x' then 1 else 0)) := by
  classical
  intro f Q
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have := congrArg Fin.val hab
    simpa [f, strideWindow] using this
  have hfv (x : Fin (w + 1)) : (f x).val = x.val := by simp [f, strideWindow]
  have hvan : ∀ x y : Fin (N + 1), x.val < w + 1 → w + 1 ≤ y.val →
      embeddedNegativeInverse rows cols B x y = 0 := by
    intro x y hx hy
    have h := cells_cuts_inverse_label_vanishes rows cols (fun i => (rows i).val)
      (fun i => (cols i).val) (fun _ => rfl) (fun _ => rfl) {w + 1}
      (fun L hL i => by simp only [Finset.mem_singleton] at hL; subst hL; exact hcut i) B hAB hBA
      x y (cutLabel_lt_of_cut {w + 1} x y (c := w + 1) (by simp) hx hy)
    exact h
  have hRm (x c : Fin (w + 1)) :
      physicalRawMatrix (w + 1) x c = physicalRawMatrix (N + 1) (f x) (f c) := by
    rw [physical_raw_matrix_apply, physical_raw_matrix_apply, hfv, hfv]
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
        have : w + 1 ≤ c.val := by
          by_contra hlt
          exact hc ⟨⟨c.val, by omega⟩, Fin.ext (by simp [f, strideWindow])⟩
        rw [physical_raw_neg_zero (f x) c (by rw [hfv]; omega), zero_mul])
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
        have : w + 1 ≤ r.val := by
          by_contra hlt
          exact hr ⟨⟨r.val, by omega⟩, Fin.ext (by simp [f, strideWindow])⟩
        rw [hvan (f x) r (by rw [hfv]; omega) this, zero_mul])
      (fun r => by simp only [Q, Matrix.submatrix_apply]; rw [hRm])]

end Board


section Compare

variable {m m' N w : ℕ}

/-- Two boards with square cuts at `w + 1` and the same retained rows and columns inside `[0, w]` have
the same head block. -/
theorem head_block_eq (hw : w + 1 ≤ N + 1)
    (rows cols : Fin m ↪ Fin (N + 1)) (B : Matrix (Fin m) (Fin m) CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (w + 1))
    (rows' cols' : Fin m' ↪ Fin (N + 1)) (B' : Matrix (Fin m') (Fin m') CohField)
    (hAB' : (physicalRawMatrix (N + 1)).submatrix rows' cols' * B' = 1)
    (hBA' : B' * (physicalRawMatrix (N + 1)).submatrix rows' cols' = 1)
    (hcut' : HasSquareCutBefore (fun i => (rows' i).val) (fun i => (cols' i).val) (w + 1))
    (hr : ∀ x : Fin (w + 1), (∃ i, (rows i).val = x.val) ↔ (∃ i, (rows' i).val = x.val))
    (hc : ∀ x : Fin (w + 1), (∃ j, (cols j).val = x.val) ↔ (∃ j, (cols' j).val = x.val)) :
    (embeddedNegativeInverse rows cols B).submatrix
        (strideWindow (a := 0) (by omega : 0 + (w + 1) ≤ N + 1))
        (strideWindow (a := 0) (by omega : 0 + (w + 1) ≤ N + 1)) =
      (embeddedNegativeInverse rows' cols' B').submatrix
        (strideWindow (a := 0) (by omega : 0 + (w + 1) ≤ N + 1))
        (strideWindow (a := 0) (by omega : 0 + (w + 1) ≤ N + 1)) := by
  obtain ⟨s₁, e₁, f₁⟩ := head_block_props rows cols B hAB hBA hcut hw
  obtain ⟨s₂, e₂, f₂⟩ := head_block_props rows' cols' B' hAB' hBA' hcut' hw
  refine head_inverse_unique (fun x => ∃ i, (rows i).val = x.val)
    (fun x => ∃ j, (cols j).val = x.val) (physicalRawMatrix (w + 1)) _ _ s₁
    (fun x y h => ⟨(hc x).mpr (s₂ x y h).1, (hr y).mpr (s₂ x y h).2⟩)
    e₁ (fun r r' h h' => e₂ r r' ((hr r).mp h) ((hr r').mp h')) f₁

/-- The initial head blocks of the proper boards of two first-start cells with the same retained
head flags agree. -/
theorem firstStart_initial_eq {D D' : SkewGluing.Diagram} {n p w : ℕ}
    {ht : (SkewGluing.cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {ht' : (SkewGluing.cellProfile D').2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {N₁ N₂ : H8NativeRead w} {T T' : PowerSeries CohField}
    (B₁ : FirstH8Start D (p := p) ht N₁ T) (B₂ : FirstH8Start D' (p := p) ht' N₂ T')
    (hr : ∀ x : Fin (w + 1), (∃ i, (B₁.rows i).val = x.val) ↔ (∃ i, (B₂.rows i).val = x.val))
    (hc : ∀ x : Fin (w + 1), (∃ j, (B₁.cols j).val = x.val) ↔ (∃ j, (B₂.cols j).val = x.val)) :
    N₁.initial = N₂.initial := by
  have h1 := B₁.initial_read
  have h2 := B₂.initial_read
  dsimp only at h1 h2
  rw [← h1, ← h2, B₁.proper_read, B₂.proper_read]
  exact head_block_eq (N := p + w) (by omega) B₁.rows B₁.cols B₁.inverse B₁.raw_mul_inv B₁.inv_mul_raw
    B₁.proper_cut B₂.rows B₂.cols B₂.inverse B₂.raw_mul_inv B₂.inv_mul_raw B₂.proper_cut hr hc

end Compare

end SkewRestorationBash
