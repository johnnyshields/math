/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CellBlocksCross
import SkewRestorationClock.Cell.CompDataGeneral
import SkewRestorationClock.Cell.CrossB20
import SkewRestorationClock.Cell.StartsCount

/-!
# The corner `L(g, y)` of a positive component is `1 / χ` of its profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, proof): "Each full cell corner contributes `1/χ` per occurrence."

For a positive component `[g, y]` of the flags of a profile `P` (`s = y - g > 0`), the entry
`L(g, y)` of the proper board is nonzero and its inverse is the terminal value
`[z^s] V` of the proper board of the profile `compProfile` of the component
(`corner_inv_eq`): `(L g y)⁻¹ = borderChi (compInv L g y)` (`compInv_borderChi`), the block of
`compInv` is the board of the component (`compInv_shift_inv`, the selections by
`compProfile_flags_iff`), and `borderChi = [z^s] V` (`borderChi_eq_coeff`).  Hence
`L(g, y)` depends only on the Schur function of the component and on `s`
(`corner_eq_of_schur_eq`, `chi_value_window`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Grid Matrix PowerSeries

/-- **`1 / L(g, y)` is the terminal value of the board of the component.** -/
theorem corner_inv_eq {n : ℕ} (P : Profile n) {g y : ℕ}
    (h : IsPosComp (profRows P, profCols P) g y) :
    ∃ hs : Prof.span (compProfile h) = y - g,
      Operators.ext (Prof.properPaddedInverse P) g y ≠ 0 ∧
      (Operators.ext (Prof.properPaddedInverse P) g y)⁻¹ =
        coeff (y - g) (valueV (y - g) (castBoard (compProfile h) hs) jtSeries) := by
  have hyl := rows_lt_span P (posComp_b h).1
  have hgy := h.1
  have hg1 : 1 ≤ g := by have := cols_pos _ (posComp_a h).1; omega
  have c1 : IsCut (Prof.properPaddedInverse P) g := isCut_of_hAt_zero P hg1 (by omega) h.2.1
  have c2 : IsCut (Prof.properPaddedInverse P) (y + 1) :=
    isCut_of_hAt_zero P (by omega) (by omega) h.2.2.2
  have hCD := compData_of_posComp P hgy hyl.le h c1 c2
  have hs : Prof.span (compProfile h) = y - g := by rw [span_compProfile]
  refine ⟨hs, ?_, ?_⟩
  · have e : Operators.ext (Prof.properPaddedInverse P) g y =
        Prof.properPaddedInverse P ⟨g, by omega⟩ ⟨y, by omega⟩ := by
      simp [Operators.ext, show g < Prof.span P + 1 by omega, show y < Prof.span P + 1 by omega]
    rw [e]; exact hCD.ne
  · have hs' : y - g + g = y := by omega
    set s := y - g with hsdef
    have hy' : (((⟨y, by omega⟩ : Fin (Prof.span P + 1)) : ℕ)) =
        ((⟨g, by omega⟩ : Fin (Prof.span P + 1)) : ℕ) + s := by simp only; omega
    have e1 := hCD.compInv_borderChi
    have e2 := borderChi_block (H := jtSeries) (L := Prof.properPaddedInverse P) hy'
    -- the block of `compInv` is the board of the component
    obtain ⟨hR, hC⟩ := compProfile_flags_iff P h
    have hCY : ∀ x : Fin (s + 1), x ∈ (Finset.univ.filter fun j : Fin (s + 1) =>
          (j : ℕ) ∈ profCols (compProfile h)) ↔
        (⟨g + x, by omega⟩ : Fin (Prof.span P + 1)) ∈
          ((Finset.univ.image (Prof.properCol P)) ∩ Finset.Icc
            (⟨g, by omega⟩ : Fin (Prof.span P + 1)) ⟨y, by omega⟩).erase ⟨g, by omega⟩ := by
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_inter,
        Finset.mem_Icc, Fin.le_def, mem_imageCol_iff, ne_eq, Fin.ext_iff]
      have hxs := x.2
      by_cases hxe : (x : ℕ) = s
      · have h1 : (x : ℕ) ∉ profCols (compProfile h) := fun hh => by
          have := cols_lt_span (compProfile h) hh
          omega
        have h2 : g + (x : ℕ) ∉ profCols P := by
          rw [hxe, hsdef, show g + (y - g) = y by omega]; exact (posComp_b h).2
        simp only [h1, false_iff]
        intro hh
        exact h2 hh.2.1
      · rw [hC x (by omega)]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h2, by omega, by omega⟩
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨by omega, h2⟩
    have hIY : ∀ x : Fin (s + 1), x ∈ (Finset.univ.filter fun j : Fin (s + 1) =>
          (j : ℕ) ∈ profRows (compProfile h)) ↔
        (⟨g + x, by omega⟩ : Fin (Prof.span P + 1)) ∈
          ((Finset.univ.image (Prof.properRow P)) ∩ Finset.Icc
            (⟨g, by omega⟩ : Fin (Prof.span P + 1)) ⟨y, by omega⟩).erase ⟨y, by omega⟩ := by
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_inter,
        Finset.mem_Icc, Fin.le_def, mem_imageRow_iff, ne_eq, Fin.ext_iff]
      have hxs := x.2
      by_cases hxe : (x : ℕ) = s
      · have h1 : (x : ℕ) ∉ profRows (compProfile h) := fun hh => by
          have := rows_lt_span (compProfile h) hh
          omega
        simp only [h1, false_iff]
        intro hh
        exact hh.1 (by omega)
      · rw [hR x (by omega)]
        constructor
        · intro h1
          exact ⟨by omega, h1, by omega, by omega⟩
        · rintro ⟨h1, h2, h3, h4⟩
          exact h2
    have hY := compInv_shift_inv hCD hy' hCY hIY
    have hB := castBoard_padded (compProfile h) hs
    rw [toep_eq_mulMat_gen] at hY
    have hEq := hB.unique hY
    have hbl : blockOf (Prof.properPaddedInverse P) (⟨g, by omega⟩ : Fin (Prof.span P + 1))
        ⟨y, by omega⟩ hy' = castBoard (compProfile h) hs := hEq.symm
    have e3 : Operators.ext (Prof.properPaddedInverse P) g y =
        Prof.properPaddedInverse P ⟨g, by omega⟩ ⟨y, by omega⟩ := by
      simp [Operators.ext, show g < Prof.span P + 1 by omega, show y < Prof.span P + 1 by omega]
    rw [e3, ← e1, e2, hbl, ← borderChi_eq_coeff (H := jtSeries)]
    unfold borderChi
    simp [toep_eq_mulMat_gen, Matrix.mulVec, dotProduct]
    rfl

/-- **The corner of a component depends only on its Schur function and span.** -/
theorem corner_eq_of_schur_eq {n n' : ℕ} (P : Profile n) (P' : Profile n') {g y g' y' : ℕ}
    (h : IsPosComp (profRows P, profCols P) g y) (h' : IsPosComp (profRows P', profCols P') g' y')
    (hs : y - g = y' - g') (hw0 : 0 < y - g)
    (hschur : (compProfile h).schur = (compProfile h').schur) :
    Operators.ext (Prof.properPaddedInverse P) g y =
      Operators.ext (Prof.properPaddedInverse P') g' y' := by
  obtain ⟨e1, -, e2⟩ := corner_inv_eq P h
  obtain ⟨e1', -, e2'⟩ := corner_inv_eq P' h'
  have hs'' : Prof.span (compProfile h') = y - g := by rw [e1', hs]
  have key := Operators.chi_eq_of_schur_eq (compProfile h) (compProfile h') e1 hs'' hschur hw0
  have gen : ∀ (w : ℕ) (hw : y' - g' = w) (e : Prof.span (compProfile h') = y' - g')
      (e'' : Prof.span (compProfile h') = w),
      coeff (y' - g') (valueV (y' - g') (castBoard (compProfile h') e) jtSeries) =
        coeff w (valueV w (castBoard (compProfile h') e'') jtSeries) := by
    intro w hw e e''; subst hw; rfl
  have e4 := gen (y - g) hs.symm e1' hs''
  refine inv_injective ?_
  rw [e2, e2', e4]
  exact key

end SkewRestorationClock.Cell
