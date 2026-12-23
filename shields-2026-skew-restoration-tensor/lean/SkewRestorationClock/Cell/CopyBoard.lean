/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyBoard.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyRow

/-!
# The mate board, its turn and the intrinsic cell input

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`) and «The two readings of the Jacobi--Trudi determinant»
(`sec:clock`, `eq:operators`, `eq:border`).

For the Toeplitz square `toep n H` and a padded inverse `L` of a selection of it:

* `uSer H L` is the input `U = 1 - L H` (`borderU` at the column `0`) as a series; `bigP H L` is the
  projection `P = M_{1/U} L M_{H U}` and `properP` the same with the proper inverse `compInv` of a
  component;
* `antiT_toep`: the Toeplitz square is invariant under the antidiagonal transpose, so the turned
  board has the padded inverse `antiT L` (`IsPaddedInverse.antiT`) and a component `[g, y]` of `L`
  is the component `[rev y, rev g]` of `antiT L` (`CompData.rev`);
* `coeff_compU`: the coefficients of the intrinsic cell input `U_A`;
* `coeff_compU_rev`: the row `g` of `L` is the reversed cell input of the turned read;
* `sum_vec_toep`: the right Toeplitz gauge acts on a reversed series by multiplication.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

theorem antiT_toep (H : K⟦X⟧) : antiT (toep n H) = toep n H := by
  ext i j
  rw [antiT_apply, toep_apply, toep_apply]
  have hi := i.2
  have hj := j.2
  simp only [Fin.val_rev]
  by_cases h : (j : ℕ) ≤ i
  · rw [if_pos (by omega), if_pos h]
    have e : n - ((j : ℕ) + 1) - (n - ((i : ℕ) + 1)) = (i : ℕ) - j := by omega
    rw [e]
  · rw [if_neg (by omega), if_neg h]

theorem antiT_antiT (L : Matrix (Fin n) (Fin n) K) : antiT (antiT L) = L := by
  ext i j; simp [antiT_apply]

/-- A component of `L` is the reflected component of the turned read. -/
theorem compData_rev {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) :
    CompData (toep n H) (antiT L) (I.map Fin.revPerm.toEmbedding) (C.map Fin.revPerm.toEmbedding)
      y.rev g.rev := by
  refine ⟨h.lower, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.inv.antiT
    rwa [antiT_toep] at this
  · intro x k hxk hk
    rw [antiT_apply]
    have := x.2; have := k.2; have := y.2; have := g.2
    refine h.cutR _ _ ?_ ?_
    · rw [Fin.le_def] at hk ⊢; simp only [Fin.val_rev] at hk ⊢; omega
    · rw [Fin.lt_def] at hxk ⊢; simp only [Fin.val_rev] at hxk ⊢; omega
  · intro x k hxk hk
    rw [antiT_apply]
    have := x.2; have := k.2; have := y.2; have := g.2
    refine h.cutL _ _ ?_ ?_
    · rw [Fin.lt_def] at hk ⊢; simp only [Fin.val_rev] at hk ⊢; omega
    · rw [Fin.le_def] at hxk ⊢; simp only [Fin.val_rev] at hxk ⊢; omega
  · exact Finset.mem_map.mpr ⟨y, h.hy, rfl⟩
  · exact Finset.mem_map.mpr ⟨g, h.hg, rfl⟩
  · rw [Fin.le_def]; simp only [Fin.val_rev]; have := Fin.le_def.mp h.hgy; omega
  · rw [antiT_apply]; simpa using h.ne

theorem coeff_compU {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)} {g y : Fin n}
    (h : CompData (toep n H) L C I g y) {m : ℕ} (hm : (g : ℕ) + m ≤ y) :
    coeff m (compU H L g y) = L ⟨g + m, by have := y.2; omega⟩ y / L g y := by
  have hlt : (g : ℕ) + m < n := by have := y.2; omega
  rw [compU, coeff_vecSeries _ _ hlt]
  have hmem : (⟨g + m, hlt⟩ : Fin n) ∈ Icc g y :=
    Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr hm⟩
  exact h.compInv_borderU hmem

/-- The row `g` of `L` is the reversed cell input of the turned read. -/
theorem coeff_compU_rev {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) {m : ℕ} (hm : m ≤ (y : ℕ) - g) :
    coeff m (compU H (antiT L) y.rev g.rev) = L g ⟨(y : ℕ) - m, by have := y.2; omega⟩ / L g y := by
  have h' := compData_rev h
  have hy := y.2
  have hg := Fin.le_def.mp h.hgy
  have hm' : ((y.rev : Fin n) : ℕ) + m ≤ (g.rev : Fin n) := by
    simp only [Fin.val_rev]; omega
  rw [coeff_compU h' hm', antiT_apply]
  have e1 : (g.rev.rev : Fin n) = g := Fin.rev_rev g
  have e2 : ((⟨(y.rev : Fin n) + m, by omega⟩ : Fin n).rev) =
      ⟨(y : ℕ) - m, by omega⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [e1, e2]
  have e3 : (antiT L) y.rev g.rev = L g y := by rw [antiT_apply]; simp
  rw [e3]

/-- **The right Toeplitz gauge acts on a reversed series by multiplication.** -/
theorem sum_vec_toep (c u : K⟦X⟧) (y z : Fin n) (hzy : z ≤ y) :
    ∑ z' ∈ Icc z y, coeff ((y : ℕ) - z') c * toep n u z' z = coeff ((y : ℕ) - z) (c * u) := by
  have hzy' := Fin.le_def.mp hzy
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_bij
    (fun z' hz' => (y : ℕ) - z') ?_ ?_ ?_ ?_
  · intro z' hz'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hz'
    have := Fin.le_def.mp h1
    have := Fin.le_def.mp h2
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    have := Fin.le_def.mp (Finset.mem_Icc.mp ha).2
    have := Fin.le_def.mp (Finset.mem_Icc.mp hb).2
    exact Fin.ext (by omega)
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨⟨(y : ℕ) - k, by have := y.2; omega⟩, Finset.mem_Icc.mpr
      ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩, by simp only; omega⟩
  · intro z' hz'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hz'
    have := Fin.le_def.mp h1
    have := Fin.le_def.mp h2
    have e : (z' : ℕ) - z = (y : ℕ) - z - ((y : ℕ) - z') := by omega
    rw [toep_apply, if_pos (Fin.le_def.mp h1), e]

end SkewRestorationClock.Cell
