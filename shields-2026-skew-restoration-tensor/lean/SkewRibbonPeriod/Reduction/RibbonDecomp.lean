-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RibbonDecomp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RibbonDecomp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RibbonDecomp.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonRows

/-!
# A ribbon with all rows divisible by `B` is `D₁ ∘_∅ V_B`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:line-entry`(iii)): "divide those lengths by `B` and retain its zero gaps.
This explicitly constructs the ribbon `D₁` ... The identity is the actual empty row action".

`ribbon_row_decomp`: a connected ribbon with at least two rows, all of whose row lengths are
divisible by `B ≥ 2`, is a translate of `(V_B ∘_∅ D₁)` for the row `V_B` of `B` cells and a
connected ribbon `D₁` with at least two cells.  `ribbon_col_decomp` is the column version.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem interior_empty_of_gaps_zero {n : ℕ} (P : Profile n) (hg : ∀ j, P.g j = 0) :
    interior P.cells = ∅ := by
  rw [interior_eq_empty_iff_card_eq_span P.isConnectedSkew_cells.1]
  have h1 : (span P.cells : ℤ) = P.xi 0 := Profile.span_cells P
  rw [profile_xi_zero_eq] at h1
  have h2 : ((P.cells.card : ℕ) : ℤ) = ∑ i, (P.r i : ℤ) := by
    rw [Profile.card_cells]; push_cast; rfl
  have h3 : ∑ j, (P.g j : ℤ) = 0 := by simp [hg]
  have : ((P.cells.card : ℕ) : ℤ) = ((span P.cells : ℕ) : ℤ) := by omega
  exact_mod_cast this

theorem interior_empty_of_profile_gaps_zero {D : Diagram} (hD : IsConnectedSkew D) {n : ℕ}
    {P : Profile n} (hP : cellProfile D = ⟨n, P⟩) (hg : ∀ j, P.g j = 0) : interior D = ∅ := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  rw [hP] at hv
  simp only at hv
  rw [hv]
  exact (interior_translate_eq_empty v).2 (interior_empty_of_gaps_zero P hg)

theorem ribbon_row_decomp {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅)
    {B : ℕ} (hB : 2 ≤ B) {n : ℕ} {P : Profile n} (hP : cellProfile D = ⟨n, P⟩) (hn : 1 ≤ n)
    (hdiv : ∀ i, B ∣ P.r i) :
    ∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
      D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose D₁) := by
  obtain ⟨n0, P0, hP0, hg⟩ := ribbon_profile hD hI
  have hsig : (⟨n0, P0⟩ : AnyProfile) = ⟨n, P⟩ := hP0.symm.trans hP
  obtain ⟨rfl, hPP⟩ : n0 = n ∧ HEq P0 P := by
    have := congrArg Sigma.fst hsig
    simp only at this
    subst this
    exact ⟨rfl, heq_of_eq (eq_of_heq (Sigma.mk.inj hsig).2)⟩
  have hPP' : P0 = P := eq_of_heq hPP
  subst hPP'
  let s : RowShift := ⟨B, 0, hB, by omega⟩
  have hres : (cellProfile D).2.HasResidue s := by
    rw [hP]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · obtain ⟨k, hk⟩ := hdiv i
      simp [s, hk]
    · simp [s, hg j]
  obtain ⟨D₁, hD₁, v, hv⟩ := exists_rowMark_compose_of_hasResidue s hD (by rw [hP]; exact hn) hres
  have hmark : rowMark s = emptyMarkH (rowCells 0 (B : ℤ)) := by
    have h0 : (0 : ℤ) < (B : ℤ) := by omega
    have e : vH (rowCells 0 (B : ℤ)) = (0, (B : ℤ)) := by
      have := rowMark_vH (s := s) rfl
      simpa [rowMark, s] using this
    unfold emptyMarkH
    rw [e]
    simp [rowMark, s, rowCells]
  rw [hmark] at hv
  have hprof := cellProfile_rowMark_compose s hD₁
  rw [← hmark] at hv
  have hcp : cellProfile D = ⟨(cellProfile D₁).1, ((cellProfile D₁).2).lift s⟩ := by
    rw [hv, cellProfile_translate (isConnectedSkew_rowMark_compose s hD₁), hprof]
  refine ⟨D₁, v, hD₁, ?_, ?_, by rw [hmark] at hv; exact hv⟩
  · obtain ⟨m, Q, hQ⟩ : ∃ (m : ℕ) (Q : Profile m), cellProfile D₁ = ⟨m, Q⟩ :=
      ⟨_, (cellProfile D₁).2, rfl⟩
    rw [hQ] at hcp
    have hsig2 : (⟨n0, P0⟩ : AnyProfile) = ⟨m, Q.lift s⟩ := hP.symm.trans hcp
    obtain ⟨hmn, hPQh⟩ := Sigma.mk.inj hsig2
    subst hmn
    have hPQ : P0 = Q.lift s := eq_of_heq hPQh
    refine interior_empty_of_profile_gaps_zero hD₁ hQ (fun j => ?_)
    have := hg j
    rw [hPQ] at this
    simp [s] at this
    rcases this with h | h
    · omega
    · exact h
  · have h2 : 2 ≤ (cellProfile D₁).1 + 1 := by
      have := hcp
      have hn1 : (cellProfile D).1 = (cellProfile D₁).1 := by rw [hcp]
      rw [hP] at hn1
      simp only at hn1
      omega
    obtain ⟨v', hv'⟩ := hD₁.exists_translate_cells
    rw [hv', SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _),
      Profile.card_cells]
    have : ∀ i, 1 ≤ (cellProfile D₁).2.r i := fun i => (cellProfile D₁).2.r_pos i
    calc 2 ≤ (cellProfile D₁).1 + 1 := h2
      _ = ∑ _i : Fin ((cellProfile D₁).1 + 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => this i

theorem interior_antitranspose_eq_empty {X : Diagram} (hX : IsSkew X) :
    interior (antitranspose X) = ∅ ↔ interior X = ∅ := by
  rw [interior_eq_empty_iff_card_eq_span (isSkew_antitranspose hX),
    interior_eq_empty_iff_card_eq_span hX, card_antitranspose, span_antitranspose]

theorem ribbon_col_decomp {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅)
    {B : ℕ} (hB : 2 ≤ B) {n : ℕ} {P : Profile n} (hP : cellProfile (antitranspose D) = ⟨n, P⟩)
    (hn : 1 ≤ n) (hdiv : ∀ i, B ∣ P.r i) :
    ∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
      D = translate v ((emptyMarkH (antitranspose (rowCells 0 (B : ℤ)))).compose D₁) := by
  have hDa := isConnectedSkew_antitranspose hD
  have hIa : interior (antitranspose D) = ∅ := (interior_antitranspose_eq_empty hD.1).2 hI
  obtain ⟨D₁, v, hD₁, hI₁, hc₁, hv⟩ := ribbon_row_decomp hDa hIa hB hP hn hdiv
  have hV : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
  refine ⟨antitranspose D₁, atVec v, isConnectedSkew_antitranspose hD₁,
    (interior_antitranspose_eq_empty hD₁.1).2 hI₁, by rw [card_antitranspose]; exact hc₁, ?_⟩
  have h1 : D = antitranspose (antitranspose D) := antitranspose_antitranspose.symm
  rw [h1, hv, antitranspose_translate,
    MarkedInner.antitranspose_compose_of_isLegal (emptyMarkH_isLegal hV) hD₁, emptyMarkH_anti hV]
  have := compose_emptyMarks_antitranspose (D := antitranspose D₁)
    (isConnectedSkew_antitranspose hD₁).2.1 (antitranspose (rowCells 0 (B : ℤ)))
  rw [antitranspose_antitranspose] at this
  rw [this]

end SkewRibbonPeriod
