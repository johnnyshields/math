-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Faithful/TopVariable.lean (faithfulness of the modified composition (fixed-mark faithfulness))
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Irreducibility
import SkewGluing.AntitransposeMixed
import SkewGluing.RowInvariants
import SkewGluing.CellProfile
import SkewMarkedFactor.GeneratorSpan

/-!
# The top generator of a connected Schur function

Supports `lem:faithful` in `shields-2026-skew-ribbon-period.tex`, section "Marked charts, boundary
words, and Jacobi-Trudi data" (`sec:charts`).

The Schur function of a connected diagram of span `L` is affine in the generator `h_L` with a
nonzero coefficient free of `h_L`: the top-right entry of the Jacobi-Trudi matrix is the only one
of index `L`, and its cofactor is a weakly feasible Jacobi-Trudi determinant.  Every generator of
larger index is absent.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- **Top-generator decomposition.**  A connected profile of span `L` has Schur function
`c h_L + r` with `c ≠ 0` and `c`, `r` free of `h_L`. -/
theorem profile_schur_top_decomp {n : ℕ} (P : Profile n) (L : ℕ+)
    (hL : ((L : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last n)) :
    ∃ c r : Lambda, c ∈ supported ℚ {k : ℕ+ | k ≠ L} ∧ r ∈ supported ℚ {k : ℕ+ | k ≠ L} ∧
      c ≠ 0 ∧ P.schur = c * X L + r := by
  rcases n with _ | m
  · refine ⟨1, 0, Subalgebra.one_mem _, Subalgebra.zero_mem _, one_ne_zero, ?_⟩
    rw [schur_eq_det_jtMatrix, Matrix.det_fin_one]
    simp only [jtMatrix, Matrix.of_apply]
    have h0 : P.xi 0 - P.zeta 0 = ((L : ℕ) : ℤ) := by simpa using hL.symm
    rw [h0, hh_pnat]
    ring
  · obtain ⟨r, hr, hdet⟩ := det_jtMatrix_decomp (m := m) (ξ := P.xi) (ζ := P.zeta)
      P.xi_strictAnti P.zeta_strictAnti L hL
    have hM : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ∈
        supported ℚ {k : ℕ+ | k ≠ L} := by
      refine det_mem_subalgebra _ _ fun i j => ?_
      refine hh_mem_supported _ L ?_
      simp only [Function.comp_apply]
      have h1 : P.xi (Fin.succ i) < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
      have h2 := P.zeta_strictAnti.antitone (Fin.le_last (Fin.castSucc j))
      omega
    have hne : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ≠ 0 :=
      det_jtMatrix_ne_zero P.minor_strictAnti.1 P.minor_strictAnti.2
        (fun i => P.zeta_le_xi_succ i)
    refine ⟨(-1) ^ (m + 1) * (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det, r,
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
        hM, hr, mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne, ?_⟩
    rw [schur_eq_det_jtMatrix, hdet]

/-- **Top-generator decomposition for a connected diagram.**  If `L` is the span of a connected
diagram `D`, then `s_D = c h_L + r` with `c ≠ 0` and `c`, `r` free of `h_L`. -/
theorem cellSchur_top_decomp {D : Diagram} (hD : IsConnectedSkew D) (L : ℕ+)
    (hL : (L : ℕ) = span D) :
    ∃ c r : Lambda, c ∈ supported ℚ {k : ℕ+ | k ≠ L} ∧ r ∈ supported ℚ {k : ℕ+ | k ≠ L} ∧
      c ≠ 0 ∧ cellSchur D = c * X L + r := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  obtain ⟨n, P, hv⟩ : ∃ (n : ℕ) (P : Profile n) (v : ℤ × ℤ), D = translate v P.cells :=
    ⟨_, (cellProfile D).2, v, hv⟩
  obtain ⟨v, rfl⟩ := hv
  rw [cellSchur_translate, cellSchur_cells]
  refine profile_schur_top_decomp P L ?_
  rw [P.zeta_last]
  have := Profile.span_cells P
  rw [span_translate] at hL
  rw [← this, ← hL]
  simp

/-- A connected diagram of span `L` has degree exactly one in `h_L`. -/
theorem degreeOf_cellSchur_span {D : Diagram} (hD : IsConnectedSkew D) (L : ℕ+)
    (hL : (L : ℕ) = span D) : degreeOf L (cellSchur D) = 1 := by
  obtain ⟨c, r, hc, hr, hc0, hs⟩ := cellSchur_top_decomp hD L hL
  have hcL : degreeOf L c = 0 := by
    by_contra h
    exact SkewGluing.notMem_vars_of_mem_supported hc (mem_vars_iff_degreeOf_ne_zero.mpr h)
  have hrL : degreeOf L r = 0 := by
    by_contra h
    exact SkewGluing.notMem_vars_of_mem_supported hr (mem_vars_iff_degreeOf_ne_zero.mpr h)
  have hprod : degreeOf L (c * X L) = 1 := by
    rw [degreeOf_mul_eq hc0 (X_ne_zero _), hcL, degreeOf_X_self, zero_add]
  rw [hs, degreeOf_add_eq_of_degreeOf_lt (by rw [hrL, hprod]; decide), hprod]

/-- A skew diagram involves no generator of index above its span. -/
theorem degreeOf_cellSchur_gt {D : Diagram} (hD : IsSkew D) (k : ℕ+) (hk : span D < (k : ℕ)) :
    degreeOf k (cellSchur D) = 0 := by
  have hmem := SkewMarkedFactor.cellSchur_mem_smallGens hD
  by_contra h
  have h1 : k ∈ (cellSchur D).vars := mem_vars_iff_degreeOf_ne_zero.mpr h
  have h2 := (mem_supported.mp hmem) (Finset.mem_coe.mpr h1)
  have : (k : ℕ) ≤ span D := h2
  omega

end SkewRibbonPeriod
