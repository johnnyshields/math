/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.PostRows
import SkewExistenceAyb.LagMarker.Witness

/-!
# An instance of the short-width hypotheses

A word of span `7` and its turn satisfy `ShortStep` with `t = 2`, `e = 1`, `b = 2`, `l = 1` and
the identity change of variable, with a nonzero visible pivot.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewGluing SkewExistenceAyb
open PowerSeries (coeff)

private theorem substXY_id {K : Type*} [Field K] (M : ℕ → ℕ → K) (a b : ℕ) :
    substXY PowerSeries.X M a b = M a b := by
  have pw : ∀ i p : ℕ, powC (PowerSeries.X : PowerSeries K) i p = if i = p then 1 else 0 :=
    fun i p => PowerSeries.coeff_X_pow i p
  rw [substXY, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [pw, pw, ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
  · intro q _ q0
    rw [pw b q, ite_eq_right q0.symm, mul_zero, zero_mul]
  · exact fun c => absurd (Finset.self_mem_range_succ b) c
  · intro p _ p0
    exact Finset.sum_eq_zero fun q _ => by
      rw [pw a p, ite_eq_right p0.symm, zero_mul, zero_mul]
  · exact fun c => absurd (Finset.self_mem_range_succ a) c

/-- **`ShortStep` is satisfiable**, with nonzero visible pivot. -/
theorem shortStep_instance : ∃ (F : Diagram) (h : Coequal F (SkewGluing.rotate F) 7),
    ShortStep h PowerSeries.X 2 1 2 1 := by
  obtain ⟨F, h, low, ne, -, visible, input, last, vertical, transverse⟩ := LagMarker.Witness.data
  have skew := h.ent_skew
  have diag : ∀ i, ent h.xM i i = 0 := fun i => by
    have s := skew i i
    have two : (2 : HField) * ent h.xM i i = 0 := by linear_combination s
    exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  have flip : ∀ i j, ent h.xM j i = 0 → ent h.xM i j = 0 := fun i j z => by
    rw [skew, z, neg_zero]
  have low_rows : ∀ i < 2, ∀ a ≤ 7, ent h.xM i a = 0 := fun i hi =>
    Coefficient.rows_below_lag h two_pos low hi (by omega)
  -- entries with first exponent at most the second
  have below : ∀ i j, i ≤ j → i + j < 6 → ent h.xM i j = 0 := by
    intro i j ij s
    rcases Nat.lt_or_ge i 2 with c | c
    · exact low_rows i c j (by omega)
    · obtain rfl : i = 2 := by omega
      exact last j (by omega)
  have lead : ∀ i j, i ≤ j → i + j = 6 → ent h.xM i j ≠ 0 → 2 ∣ i := by
    intro i j ij s nz
    rcases Nat.lt_or_ge i 2 with c | c
    · exact absurd (low_rows i c j (by omega)) nz
    rcases Nat.lt_or_ge i 3 with c' | c'
    · exact ⟨1, by omega⟩
    · obtain rfl : i = j := by omega
      exact absurd (diag i) nz
  have seven : ∀ i j, i ≤ j → i + j = 7 → ent h.xM i j = 0 := by
    intro i j ij s
    rcases Nat.lt_or_ge i 2 with c | c
    · exact low_rows i c j (by omega)
    rcases Nat.lt_or_ge i 3 with c' | c'
    · obtain rfl : i = 2 := by omega
      obtain rfl : j = 5 := by omega
      have v := transverse 1 one_pos le_rfl
      rwa [substXY_id] at v
    · obtain rfl : i = 3 := by omega
      obtain rfl : j = 4 := by omega
      exact visible 3 3 (by omega) (by omega) le_rfl (by omega)
  refine ⟨F, h, ⟨low, ne, PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X, le_rfl,
    one_lt_two, le_rfl, dvd_rfl, by omega, ?_, ?_, ?_, ?_⟩⟩
  · intro i j s
    rw [substXY_id]
    rcases le_total i j with c | c
    · exact below i j c (by omega)
    · exact flip _ _ (below j i c (by omega))
  · intro i j s nz
    rw [substXY_id] at nz
    rcases le_total i j with c | c
    · exact lead i j c (by omega) nz
    rcases c.eq_or_lt with q | q
    · exact absurd (q ▸ diag j) nz
    have nz' : ent h.xM j i ≠ 0 := fun z => nz (flip _ _ z)
    have := lead j i c (by omega) nz'
    omega
  · intro g i j g0 g1 s
    obtain rfl : g = 1 := by omega
    rw [substXY_id]
    rcases le_total i j with c | c
    · exact seven i j c (by omega)
    · exact flip _ _ (seven j i c (by omega))
  · rw [substXY_id]
    exact input

end SkewExistenceAyb.FirstGrid
