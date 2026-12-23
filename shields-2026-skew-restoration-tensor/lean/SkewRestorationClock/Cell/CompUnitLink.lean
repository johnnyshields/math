/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CompUnitLink.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CompDataGeneral
import SkewRestorationClock.Strip.WordsTurn

/-!
# The input `U_A` of a component is the unit of its own proper board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): "The first-window equality gives the indicated quotient" (tex l. 621).

For a component `[g, y]` of a padded inverse `L` (`CompData`), `S = y - g`, the diagonal block of
`compInv L g y` at the window `[g, y]` is a padded inverse of the Toeplitz square of length `S + 1`
whose selection is the shifted `(C ∩ [g, y]) \ {g}`, `(I ∩ [g, y]) \ {y}`: the proper board of the
component (the local column `0` and the local last row are dropped).  `compU_eq_unitU_block` says
that the cell input `compU` is the unit of that board:
`[z^k] compU = [z^k] unitU S (blk (compInv L g y) g g (S + 1))` for `k <= S`.

`compU_low_eq`: with the cut of `L` at `p` (`p <= S`) and the flags of the positions
`0, …, p - 1` equal to those of `g, …, g + p - 1`, `compU` and the unit `uSer` of `L` agree below
degree `p` (`unitU_low_eq`: the unit of a board through degree `p - 1` is that of its first window).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Strip SkewRestorationClock.Windows
  Matrix PowerSeries Finset

/-- **`compU` is the unit of the proper board of the component** (coefficients `0, …, S`). -/
theorem compU_eq_unitU_block {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}
    (h : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {S : ℕ}
    (hS : (y : ℕ) = g + S) (k : ℕ) (hk : k ≤ S) :
    coeff k (compU jtSeries L g y) =
      coeff k (unitU S (Operators.blk (compInv L g y) g g (S + 1)) jtSeries) := by
  have hy := y.2
  have hgk : (g : ℕ) + k < m + 1 := by omega
  rw [coeff_compU h (m := k) (by omega)]
  have hb := h.compInv_borderU (c := ⟨g + k, hgk⟩) (by
    simp only [Finset.mem_Icc, Fin.le_def]; omega)
  rw [← hb, unitU_coeff_gen _ k (by omega)]
  simp only [borderU, Pi.sub_apply, Pi.single_apply, Matrix.mulVec, dotProduct]
  have e1 : (if (⟨g + k, hgk⟩ : Fin (m + 1)) = g then (1 : LambdaField) else 0) =
      if k = 0 then 1 else 0 := by
    have : ((⟨g + k, hgk⟩ : Fin (m + 1)) = g) ↔ k = 0 := by
      rw [Fin.ext_iff]; simp
    simp only [this]
  rw [e1]
  congr 1
  -- reindex the sum over the window
  have hf : ∀ c : Fin (m + 1), c ∉ Finset.univ.image
      (fun j : Fin (S + 1) => (⟨g + j, by have := j.2; omega⟩ : Fin (m + 1))) →
      compInv L g y ⟨g + k, hgk⟩ c * toep (m + 1) (jtSeries : LambdaField⟦X⟧) c g = 0 := by
    intro c hc
    by_cases hcg : (c : ℕ) < g
    · rw [toep_eq_mulMat_gen]
      simp only [mulMat, Matrix.of_apply]
      rw [if_neg (by omega), mul_zero]
    · have hcy : y < c := by
        by_contra hle
        refine hc (Finset.mem_image.mpr ⟨⟨c - g, by have := Fin.le_def.mp (not_lt.mp hle); omega⟩,
          Finset.mem_univ _, Fin.ext ?_⟩)
        simp only; omega
      rw [compInv_apply_of_not_mem_right (by simp [Finset.mem_Icc, not_le.mpr hcy]), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun c _ hc => hf c hc), Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [toep_eq_mulMat_gen]
    simp only [mulMat, Matrix.of_apply, Operators.blk, Operators.ext]
    rw [dif_pos ⟨by simp; omega, by simp; omega⟩]
    rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · intro a _ b _ hab
    exact Fin.ext (by have := congrArg Fin.val hab; simpa using this)

/-- The cuts of `compInv` at `g` and `y + 1`. -/
theorem compInv_isCut_left {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (g y : Fin (m + 1)) : IsCut (compInv L g y) (g : ℕ) := by
  intro k l hk hl
  unfold Operators.ext
  split_ifs with hkl
  · exact compInv_apply_of_not_mem_left (by simp [Finset.mem_Icc, Fin.le_def]; omega) _
  · rfl

theorem compInv_isCut_right {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (g y : Fin (m + 1)) : IsCut (compInv L g y) ((y : ℕ) + 1) := by
  intro k l hk hl
  unfold Operators.ext
  split_ifs with hkl
  · exact compInv_apply_of_not_mem_right (by simp [Finset.mem_Icc, Fin.le_def]; omega) _
  · rfl

/-- **The cell input below `p` is the unit of the board (`fw`).**  For a component `[g, y]`,
`y = g + S`, of a padded inverse `L` of the Toeplitz square of `jtSeries`, with the cut of `L` at
`p` (`p <= S`), the first column `0` of `L` not selected, and the flags of the positions
`0, …, p - 1` of the board equal to those of `g, …, g + p - 1` (the column `0` and the column `g`
excluded): `[z^k] compU = [z^k] uSer` for `k < p`. -/
theorem compU_low_eq {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}
    (h : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {S p : ℕ}
    (hS : (y : ℕ) = g + S) (hp1 : 1 ≤ p) (hpS : p ≤ S) (hcut : IsCut L p)
    (h0C : (0 : Fin (m + 1)) ∉ C)
    (hC : ∀ (c : ℕ) (hc : c < p), 1 ≤ c →
      ((⟨c, by have := y.2; omega⟩ : Fin (m + 1)) ∈ C ↔
        (⟨g + c, by have := y.2; omega⟩ : Fin (m + 1)) ∈ C))
    (hI : ∀ (c : ℕ) (hc : c < p),
      ((⟨c, by have := y.2; omega⟩ : Fin (m + 1)) ∈ I ↔
        (⟨g + c, by have := y.2; omega⟩ : Fin (m + 1)) ∈ I)) :
    ∀ k, k < p → coeff k (compU jtSeries L g y) = coeff k (uSer jtSeries L) := by
  obtain ⟨w, rfl⟩ : ∃ w, p = w + 1 := ⟨p - 1, by omega⟩
  intro k hk
  have hy := y.2
  rw [compU_eq_unitU_block h hS k (by omega), uSer_eq_unitU]
  have hL₂ : IsPaddedInverse (mulMat m jtSeries) L C I := by
    rw [← toep_eq_mulMat_gen]; exact h.inv
  have hcomp : IsPaddedInverse (mulMat m jtSeries) (compInv L g y)
      ((C ∩ Icc g y).erase g) ((I ∩ Icc g y).erase y) := by
    rw [← toep_eq_mulMat_gen]; exact h.compInv_isPaddedInverse
  have hw : (g : ℕ) + (S + 1) ≤ m + 1 := by omega
  have hL₁ := isPaddedInverse_blk hcomp hw (compInv_isCut_left L g y)
    (by have := compInv_isCut_right L g y; rwa [show (g : ℕ) + (S + 1) = (y : ℕ) + 1 by omega])
  refine unitU_low_eq (w := w) hL₁ ?_ hL₂ h0C (by omega) (by omega) (by simpa using hcut) ?_ ?_
    k (by omega)
  · intro hmem
    simp [winEmb, Finset.mem_erase] at hmem
  · intro c hc
    simp only [posSet, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, winEmb,
      Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, Fin.ext_iff]
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · constructor
      · rintro ⟨_, hne, -⟩
        exact absurd (Fin.ext (by simp)) hne
      · rintro ⟨h', hm⟩
        exact absurd hm (by simpa [Fin.ext_iff] using h0C)
    · have hh := hC c hc hc0
      constructor
      · rintro ⟨hcS, -, hm, -⟩
        exact ⟨by omega, hh.mpr hm⟩
      · rintro ⟨h', hm⟩
        exact ⟨by omega, fun e => by have := congrArg Fin.val e; simp at this; omega, hh.mp hm,
          by omega, by omega⟩
  · intro c hc
    simp only [posSet, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, winEmb,
      Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, Fin.ext_iff]
    have hh := hI c hc
    constructor
    · rintro ⟨hcS, -, hm, -⟩
      exact ⟨by omega, hh.mpr hm⟩
    · rintro ⟨h', hm⟩
      exact ⟨by omega, fun e => by have := congrArg Fin.val e; simp at this; omega, hh.mp hm,
        by omega, by omega⟩

end SkewRestorationClock.Cell
