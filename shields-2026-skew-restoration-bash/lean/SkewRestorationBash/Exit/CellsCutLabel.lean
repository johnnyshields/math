/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBlockSandwich

/-!
# Block labels from a set of cuts

Label a position by the number of cuts at or before it.  If the embedded negative inverse has no
entry from a position at or after a cut to a position before it, in the sense of
`cells_cut_inverse_vanishes`, then it is block lower triangular for these labels.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- The block label of a position: the number of cuts at or before it. -/
def cutLabel {N : ℕ} (Cs : Finset ℕ) (x : Fin N) : ℕ := (Cs.filter (fun L => L ≤ x.val)).card

/-- A larger label means a cut lies between the two positions. -/
theorem cutLabel_lt_iff {N : ℕ} (Cs : Finset ℕ) (x z : Fin N) (h : cutLabel Cs x < cutLabel Cs z) :
    ∃ L ∈ Cs, x.val < L ∧ L ≤ z.val := by
  by_contra hno
  push Not at hno
  have hsub : Cs.filter (fun L => L ≤ z.val) ⊆ Cs.filter (fun L => L ≤ x.val) := by
    intro L hL
    obtain ⟨hLC, hLz⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_filter.mpr ⟨hLC, by
      by_contra hx
      exact absurd hLz (not_le.mpr (hno L hLC (not_le.mp hx)))⟩
  exact absurd (Finset.card_le_card hsub) (not_le.mpr h)

/-- The entry of the embedded negative inverse at embedded flags. -/
theorem embedded_inverse_apply_embed {n N : ℕ} (rows cols : Fin n ↪ Fin (N + 1))
    (B : Matrix (Fin n) (Fin n) CohField) (j i : Fin n) :
    embeddedNegativeInverse rows cols B (cols j) (rows i) = - B j i := by
  change (-(((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField).submatrix cols id).transpose * B *
    (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField).submatrix rows id)) (cols j) (rows i) = _
  rw [Matrix.neg_apply, neg_inj]
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp [Matrix.one_apply, cols.injective.ne hk]
    · simp
  · intro k _ hk
    simp [Matrix.one_apply, rows.injective.ne hk.symm |>.symm]
  · simp

/-- With a set of square cuts, the embedded negative inverse of the board is block lower
triangular for the cut labels. -/
theorem cells_cuts_inverse_label_vanishes {n N : ℕ} (rows cols : Fin n ↪ Fin (N + 1))
    (ρ γ : Fin n → ℕ) (hr : ∀ i, (rows i).val = ρ i) (hc : ∀ i, (cols i).val = γ i)
    (Cs : Finset ℕ) (hcut : ∀ L ∈ Cs, ∀ i, ρ i < L ↔ γ i < L)
    (B : Matrix (Fin n) (Fin n) CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1) :
    ∀ x z : Fin (N + 1), cutLabel Cs x < cutLabel Cs z →
      embeddedNegativeInverse rows cols B x z = 0 := by
  intro x z hxz
  obtain ⟨L, hL, hxL, hLz⟩ := cutLabel_lt_iff Cs x z hxz
  by_cases hx : x ∈ Set.range cols
  · by_cases hz : z ∈ Set.range rows
    · obtain ⟨j, rfl⟩ := hx
      obtain ⟨i, rfl⟩ := hz
      rw [embedded_inverse_apply_embed, neg_eq_zero]
      refine cells_cut_inverse_vanishes rows cols ρ γ hr hc (hcut L hL) B hAB hBA j i
        (by rw [← hc]; exact hxL) ?_
      have h1 : L ≤ ρ i := by rw [← hr]; exact hLz
      by_contra hlt
      exact absurd ((hcut L hL i).mpr (not_le.mp hlt)) (not_lt.mpr h1)
    · exact embedded_entry_zero rows cols B x z (Or.inr hz)
  · exact embedded_entry_zero rows cols B x z (Or.inl hx)

end SkewRestorationBash
