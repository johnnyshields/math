/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CornerChi
import SkewRestorationClock.Cell.SourceFunction

/-!
# The common corner of the cells of the source and the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, proof): every full cell corner of the two profiles is the same nonzero constant.

In the cell setting (`hcells`, `hKwin` for the mate, equal Schur functions of the profiles):

* `source_comp_to_mate`: a positive component of the source of span at least `p` has span `p + w`
  and the Schur function of a cell of the mate (`hcells` for the source follows);
* `hκ_of_cells`: all cell corners of the source and the mate board agree and are nonzero;
* `cellBlocksCount_of_cells`: `CellBlocksCount` of the pair, with no corner hypothesis left.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Domino Matrix PowerSeries

/-- **A large positive component of the source is a cell of the mate's type.**  It has span
`p + w`, and there is a cell of the mate with the same Schur function. -/
theorem source_comp_to_mate {r p w : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    {A₁ B₁ : ℕ} (h1 : IsPosComp (profRows P₁, profCols P₁) A₁ B₁) (hl1 : p ≤ B₁ - A₁) :
    B₁ - A₁ = p + w ∧ ∃ A'' : ℕ, ∃ h2 : IsPosComp (profRows P₂, profCols P₂) A'' (A'' + (p + w)),
      (compProfile h1).schur = (compProfile h2).schur := by
  have hP := Cell.properDet_eq_of_schur_eq hS (by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega)
  have hfir := compSchur_irreducible h1
  have hdvd1 := compProfile_schur_dvd P₁ h1
  have hdvd2 : (compProfile h1).schur ∣ bd toep (profRows P₂) (profCols P₂) := by
    rw [bd_profile_proper, hP, ← bd_profile_proper] at hdvd1
    exact hdvd1
  obtain ⟨A'', B'', h2, hd2⟩ := exists_comp_of_dvd hfir.prime _ _ _ rfl (validFlags_profile P₂) hdvd2
  rw [← compProfile_schur h2] at hd2
  have hass := hfir.associated_of_dvd (compSchur_irreducible h2) hd2
  have heq := compSchur_eq_of_associated h1 h2 hass
  have hsp : B₁ - A₁ = B'' - A'' := by
    have e1 := compSchur_span h1
    have e2 := compSchur_span h2
    rw [heq] at e1
    omega
  have hB'' := hcells A'' B'' h2 (by omega)
  refine ⟨by omega, A'', by rw [← hB'']; exact h2, ?_⟩
  rw [heq]
  subst hB''
  rfl

/-- **All cell corners of the source and the mate are one nonzero constant.**  A cell is a positive
component of span `p + w`; its corner is the entry `L(g, y)` of the proper board, and it depends
only on the Schur function of the component (`corner_eq_of_schur_eq`). -/
theorem hκ_of_cells {r kK p w : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) (hp0 : 0 < p)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    ∃ κ : LambdaField, κ ≠ 0 ∧
      (∀ g y, IsPosComp (profRows P₁, profCols P₁) g y → y = g + (p + w) →
        Operators.ext (Prof.properPaddedInverse P₁) g y = κ) ∧
      (∀ g y, IsPosComp (profRows P₂, profCols P₂) g y → y = g + (p + w) →
        Operators.ext (Prof.properPaddedInverse P₂) g y = κ) := by
  by_cases hex : ∃ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w))
  · obtain ⟨g₀, h₀⟩ := hex
    refine ⟨Operators.ext (Prof.properPaddedInverse P₂) g₀ (g₀ + (p + w)),
      (corner_inv_eq P₂ h₀).choose_spec.1, ?_, ?_⟩
    · intro g y h hy
      subst hy
      obtain ⟨-, A'', h2, hsch⟩ := source_comp_to_mate hS hcells h (by omega)
      rw [corner_eq_of_schur_eq P₁ P₂ h h2 (by omega) (by omega) hsch]
      exact corner_eq_of_schur_eq P₂ P₂ h2 h₀ (by omega) (by omega)
        (comp_schur_eq_of_Kwin K hKwin h2 h₀)
    · intro g y h hy
      subst hy
      exact corner_eq_of_schur_eq P₂ P₂ h h₀ (by omega) (by omega)
        (comp_schur_eq_of_Kwin K hKwin h h₀)
  · refine ⟨1, one_ne_zero, ?_, ?_⟩
    · intro g y h hy
      subst hy
      obtain ⟨-, A'', h2, -⟩ := source_comp_to_mate hS hcells h (by omega)
      exact absurd ⟨A'', h2⟩ hex
    · intro g y h hy
      subst hy
      exact absurd ⟨g, h⟩ hex

/-- **The starts count of a profile and its Schur mate in the cell setting.**  The paper's
hypotheses alone (`hcells`, `hKwin` for the mate, equal Schur functions) give `CellBlocksCount`;
the source's `hcells` is derived from the mate's (`source_comp_to_mate`). -/
theorem cellBlocksCount_of_cells {r kK p w : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) (hw0 : 0 < Prof.span P₁) (hp0 : 0 < p) (hwp : w < p)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    CellBlocksCount P₁ P₂ p w := by
  obtain ⟨κ, hκ0, hκ₁, hκ₂⟩ := hκ_of_cells K hS hp0 hcells hKwin
  exact cellBlocksCount_of_corner hS hw0 hp0 hwp
    (fun A B h hl => by
      have := (source_comp_to_mate hS hcells h hl).1
      have hAB := h.1
      omega)
    hcells κ hκ0 hκ₁ hκ₂

end SkewRestorationClock.Cell
