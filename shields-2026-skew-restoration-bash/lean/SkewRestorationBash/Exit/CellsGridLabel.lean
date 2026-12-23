/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsCutLabel
import SkewRestorationBash.Exit.CellsThreeBand
import SkewRestorationBash.Exit.StraightHeadProperWindows

/-!
# The label of the grid cut sequence

The cut sequence `headCutSeq p w t = (t/2) p + (t%2)(w+1)` cuts before and after each head
interval.  The number of cuts `c_t ≤ x` with `t ≥ 1` is `2 (x / p) + [w + 1 ≤ x % p]`.  A shift by
`s p + a` raises this label by at least `2 s`.
-/

namespace SkewRestorationBash

/-- The block label of a position for the grid cut sequence. -/
def gridLabel (p w x : ℕ) : ℕ := 2 * (x / p) + if w + 1 ≤ x % p then 1 else 0

theorem gridLabel_add_mul {p : ℕ} (hp : 0 < p) (w x s : ℕ) :
    gridLabel p w (x + s * p) = gridLabel p w x + 2 * s := by
  unfold gridLabel
  rw [Nat.add_mul_div_right _ _ hp, Nat.add_mul_mod_self_right]
  omega

theorem gridLabel_mono {p : ℕ} (hp : 0 < p) (w : ℕ) {x z : ℕ} (h : x ≤ z) :
    gridLabel p w x ≤ gridLabel p w z := by
  unfold gridLabel
  have hq : x / p ≤ z / p := Nat.div_le_div_right h
  rcases Nat.eq_or_lt_of_le hq with heq | hlt
  · have hm : x % p ≤ z % p := by
      have h1 := Nat.div_add_mod x p
      have h2 := Nat.div_add_mod z p
      rw [← heq] at h2
      nlinarith
    split_ifs <;> omega
  · split_ifs <;> omega

/-- A shift by `s p + a` raises the label by at least `2 s`. -/
theorem gridLabel_shift {p : ℕ} (hp : 0 < p) (w x s a : ℕ) :
    gridLabel p w x + 2 * s ≤ gridLabel p w (x + (s * p + a)) := by
  rw [← gridLabel_add_mul hp w x s]
  exact gridLabel_mono hp w (by omega)

/-- The derivative pattern of the physical raw matrix in `h_{s p + a}` raises the grid label of
the position by at least `2 s`. -/
theorem physical_derivative_label {p : ℕ} (hp : 0 < p) (wl : ℕ) {N : ℕ} (s a : ℕ)
    (hu : 0 < s * p + a) (z w : Fin N)
    (hne : matrixDerivative (rawLetterDerivation (s * p + a)) (physicalRawMatrix N) z w ≠ 0) :
    gridLabel p wl w.val + 2 * s ≤ gridLabel p wl z.val := by
  rw [physical_raw_matrix_derivative_apply _ hu] at hne
  have hz : (z : ℤ) - w = ((s * p + a : ℕ) : ℤ) := by
    by_contra h
    exact hne (if_neg h)
  have hzw : z.val = w.val + (s * p + a) := by omega
  rw [hzw]
  exact gridLabel_shift hp wl w.val s a

open SkewCoframeRigidity.Coframe (CohField) in
/-- A larger grid label means a cut of the grid sequence lies between the two positions. -/
theorem gridLabel_lt_cut {p : ℕ} (hp : 0 < p) {wl : ℕ} (hw : wl < p) {x z : ℕ}
    (h : gridLabel p wl x < gridLabel p wl z) :
    ∃ t, 1 ≤ t ∧ x < headCutSeq p wl t ∧ headCutSeq p wl t ≤ z := by
  have hxz : x ≤ z := by
    by_contra hlt
    exact absurd (gridLabel_mono hp wl (le_of_lt (not_le.mp hlt))) (not_le.mpr h)
  have hzd := Nat.div_add_mod z p
  have hxd := Nat.div_add_mod x p
  have hzm := Nat.mod_lt z hp
  have hxm := Nat.mod_lt x hp
  unfold gridLabel at h
  by_cases hzw : wl + 1 ≤ z % p
  · refine ⟨2 * (z / p) + 1, by omega, ?_, ?_⟩
    · rw [headCutSeq_odd]
      by_contra hx
      have hx' : z / p * p + wl + 1 ≤ x := by omega
      have hq : z / p ≤ x / p := by
        by_contra hlt
        have : x / p + 1 ≤ z / p := by omega
        nlinarith
      by_cases hq2 : z / p = x / p
      · have : wl + 1 ≤ x % p := by rw [← hq2] at hxd; nlinarith
        simp only [if_pos this, if_pos hzw] at h
        omega
      · have : z / p + 1 ≤ x / p := by omega
        split_ifs at h <;> omega
    · rw [headCutSeq_odd]
      nlinarith
  · refine ⟨2 * (z / p), by split_ifs at h <;> omega, ?_, ?_⟩
    · rw [headCutSeq_even]
      by_contra hx
      have hx' : z / p * p ≤ x := by omega
      have hq : z / p ≤ x / p := by
        by_contra hlt
        have : x / p + 1 ≤ z / p := by omega
        nlinarith
      simp only [if_neg hzw] at h
      split_ifs at h <;> omega
    · rw [headCutSeq_even]
      exact Nat.div_mul_le_self z p

open SkewCoframeRigidity.Coframe (CohField) in
/-- With square cuts at every cut of the grid sequence, the embedded negative inverse of the board
is block lower triangular for the grid labels. -/
theorem cells_grid_inverse_label_vanishes {n N p wl : ℕ} (hp : 0 < p) (hw : wl < p)
    (rows cols : Fin n ↪ Fin (N + 1)) (ρ γ : Fin n → ℕ)
    (hr : ∀ i, (rows i).val = ρ i) (hc : ∀ i, (cols i).val = γ i)
    (hcut : ∀ t, 1 ≤ t → ∀ i, ρ i < headCutSeq p wl t ↔ γ i < headCutSeq p wl t)
    (B : Matrix (Fin n) (Fin n) CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1) :
    ∀ x z : Fin (N + 1), gridLabel p wl x.val < gridLabel p wl z.val →
      embeddedNegativeInverse rows cols B x z = 0 := by
  intro x z hxz
  obtain ⟨t, ht, hxL, hLz⟩ := gridLabel_lt_cut hp hw hxz
  by_cases hx : x ∈ Set.range cols
  · by_cases hz : z ∈ Set.range rows
    · obtain ⟨j, rfl⟩ := hx
      obtain ⟨i, rfl⟩ := hz
      rw [embedded_inverse_apply_embed, neg_eq_zero]
      refine cells_cut_inverse_vanishes rows cols ρ γ hr hc (hcut t ht) B hAB hBA j i
        (by rw [← hc]; exact hxL) ?_
      have h1 : headCutSeq p wl t ≤ ρ i := by rw [← hr]; exact hLz
      by_contra hlt
      exact absurd ((hcut t ht i).mpr (not_le.mp hlt)) (not_lt.mpr h1)
    · exact embedded_entry_zero rows cols B x z (Or.inr hz)
  · exact embedded_entry_zero rows cols B x z (Or.inl hx)

end SkewRestorationBash
