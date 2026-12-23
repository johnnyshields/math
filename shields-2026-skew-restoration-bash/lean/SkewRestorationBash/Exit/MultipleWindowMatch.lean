/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePeriodicWindow
import SkewRestorationBash.Exit.MultipleWindowOfCuts

/-!
# The normalized blocks of two windows of retained boards related by an index shift

Two retained boards `(rows, cols, B)` and `(rows', cols', B')` with windows `[a, a+len)` and
`[a', a'+len)`, each between two square cuts.  If the labels of the first window are carried
bijectively by the index shift `i ↦ i + Δ` to those of the second, with the same local row and
column positions, the two windows have the same labels in the sense of `ResidueChildWindow`, so the
normalized blocks of the two boards in Toeplitz gauges of the same series agree
(`normalized_window_block_eq_of_equiv`).  Applied to one board with two starts it is the constancy
of the reference block of a periodic native probe along the run; applied to an actual and a
reference board it is a zero end.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix Shields

section Match

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- **Windows related by an index shift have the same normalized block.** -/
theorem window_blocks_eq_of_shift {N N' n n' d : ℕ} {J J' : Type*} [Fintype J] [Fintype J']
    [DecidableEq J] [DecidableEq J'] {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}
    (W : ResidueChildWindow c N (d + 1) (Fin n) J r s) (W' : ResidueChildWindow c N' (d + 1) (Fin n') J' r' s')
    (Δ : ℕ)
    (hfwd : ∀ i : Fin n, W.start ≤ (W.rows i).val → (W.rows i).val < W.start + (d + 1) →
      ∃ i' : Fin n', i'.val = i.val + Δ ∧ W'.start ≤ (W'.rows i').val ∧
        (W'.rows i').val < W'.start + (d + 1) ∧
        (W'.rows i').val + W.start = (W.rows i).val + W'.start ∧
        (W'.cols i').val + W.start = (W.cols i).val + W'.start)
    (hbwd : ∀ i' : Fin n', W'.start ≤ (W'.rows i').val → (W'.rows i').val < W'.start + (d + 1) →
      ∃ i : Fin n, i'.val = i.val + Δ ∧ W.start ≤ (W.rows i).val ∧
        (W.rows i).val < W.start + (d + 1))
    (g : ℕ → OtherField c.top) (g0 : g 0 = 1) :
    (normalizedInverse (toeplitzGaugeUnit N g0) W.negative).submatrix
        (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse (toeplitzGaugeUnit N' g0) W'.negative).submatrix
        (strideWindow W'.fits) (strideWindow W'.fits) := by
  classical
  have hin : ∀ j : J, W.start ≤ (W.rows (W.index j)).val ∧
      (W.rows (W.index j)).val < W.start + (d + 1) := by
    intro j
    have := congrArg Fin.val (W.row_at j)
    change W.start + (r j).val = (W.rows (W.index j)).val at this
    have := (r j).isLt
    omega
  have hin' : ∀ j : J', W'.start ≤ (W'.rows (W'.index j)).val ∧
      (W'.rows (W'.index j)).val < W'.start + (d + 1) := by
    intro j
    have := congrArg Fin.val (W'.row_at j)
    change W'.start + (r' j).val = (W'.rows (W'.index j)).val at this
    have := (r' j).isLt
    omega
  have hex : ∀ j : J, ∃ j' : J', (W'.index j').val = (W.index j).val + Δ ∧
      (W'.rows (W'.index j')).val + W.start = (W.rows (W.index j)).val + W'.start ∧
      (W'.cols (W'.index j')).val + W.start = (W.cols (W.index j)).val + W'.start := by
    intro j
    obtain ⟨i', hi', h1, h2, h3, h4⟩ := hfwd (W.index j) (hin j).1 (hin j).2
    obtain ⟨j', hj'⟩ := (W'.index_range i').mp ⟨h1, h2⟩
    exact ⟨j', by rw [hj']; exact hi', by rw [hj']; exact h3, by rw [hj']; exact h4⟩
  choose f hf hfr hfc using hex
  have hinj : Function.Injective f := by
    intro j k hjk
    have h1 := hf j
    have h2 := hf k
    rw [hjk] at h1
    exact W.index.injective (Fin.ext (by omega))
  have hsurj : Function.Surjective f := by
    intro j'
    obtain ⟨i, hi, h1, h2⟩ := hbwd (W'.index j') (hin' j').1 (hin' j').2
    obtain ⟨j, hj⟩ := (W.index_range i).mp ⟨h1, h2⟩
    refine ⟨j, ?_⟩
    apply W'.index.injective
    apply Fin.ext
    rw [hf j, hj]
    exact hi.symm
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hr : ∀ j, r j = r' (e j) := by
    intro j
    apply Fin.ext
    have h1 := congrArg Fin.val (W.row_at j)
    have h2 := congrArg Fin.val (W'.row_at (f j))
    have h3 := hfr j
    simp only [strideWindow] at h1 h2
    have e1 : (r j).val + W.start = (W.rows (W.index j)).val := by omega
    have e2 : (r' (f j)).val + W'.start = (W'.rows (W'.index (f j))).val := by omega
    show (r j).val = (r' (f j)).val
    omega
  have hs : ∀ j, s j = s' (e j) := by
    intro j
    apply Fin.ext
    have h1 := congrArg Fin.val (W.col_at j)
    have h2 := congrArg Fin.val (W'.col_at (f j))
    have h3 := hfc j
    simp only [strideWindow] at h1 h2
    have e1 : (s j).val + W.start = (W.cols (W.index j)).val := by omega
    have e2 : (s' (f j)).val + W'.start = (W'.cols (W'.index (f j))).val := by omega
    show (s j).val = (s' (f j)).val
    omega
  exact normalized_window_block_eq_of_equiv c W W' e hr hs g g0

end Match

end SkewRestorationBash
