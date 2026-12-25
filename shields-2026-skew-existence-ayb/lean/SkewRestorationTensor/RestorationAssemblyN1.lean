/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RestorationAssemblyN1.lean (cited tensor)
import SkewRestorationTensor.RestorationAssembly
import SkewRestorationTensor.NonribbonChainStep
import SkewRestorationClock.Grid.ProfilePresentation

/-!
# The literal-inner interface of the assembly, from `nonribbon_step`

Replaces the abstract relation `R` of `NonribbonMarkedInner` by the window and translate clauses that
`nonribbon_step` delivers on profiles, and derives `NonribbonMarkedInner` from `nonribbon_step`.
The chart-to-profile step is done here: a nonribbon outer forces at least two rows in the parent
(`exists_profile_succ_of_chart`), and the mate is a translate of the cells of a profile
(`exists_mate_profile`).  The only remaining input is `LemCellMark`, the statement of `lem:cell`
(a legal mark on the common window when every large component is a cell and `w > 0`).

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Windows
  SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid

/-- **The window clauses of the literal inner** on profiles `P₁`, `P₂` of the parent and the mate:
`K` is connected of span `p + w`, and every large positive component of the mate opens on the grid,
closes at phase `w`, agrees with the mate in both end windows, and consists of translates of `K`
(cells) or carries a proper chart whose inner is a translate of `K` (noncell).  This is the
conclusion of `nonribbon_step` after its legal mark. -/
def LiteralInnerClauses {r₁ r₂ : ℕ} (p w : ℕ) (P₁ : Profile (r₁ + 1)) (P₂ : Profile (r₂ + 1))
    (K : Diagram) : Prop :=
  IsConnectedSkew K ∧ span K = p + w ∧
    ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∃ S : Setting p w (B - A) (compProfile h0).schur P₁ P₂,
        (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell k)) ∧
        (∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) ∧
        ∀ k, 1 ≤ k → k ≤ S.O₂.r →
          (span (S.cellOf k) = p + w → ∃ u, S.cellOf k = translate u K) ∧
          (p + w < span (S.cellOf k) →
            ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
              χ'.IsChartOf (S.cellOf k)) ∧
          ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p → χ'.ω.width = w →
            χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K

/-- The relation of the abstract refinement: profiles of the parent and the mate carrying the
window clauses for `K`. -/
def LiteralInnerRel (p : ℕ) (F : Diagram) (χ : Chart) (H K : Diagram) : Prop :=
  ∃ (r : ℕ) (P₁ P₂ : Profile (r + 1)) (v₁ v₂ : ℤ × ℤ),
    F = translate v₁ P₁.cells ∧ H = translate v₂ P₂.cells ∧ P₁.schur = P₂.schur ∧
      LiteralInnerClauses p χ.ω.width P₁ P₂ K

/-- **`lem:cell`** in the form `nonribbon_step` consumes it: a legal mark on the common window when
every large component of the mate is a cell and `w > 0`, for a nonribbon outer (for a ribbon outer
the mate has no large component, `CommonCells` is vacuous and no mark can be proved).  Input of lane N2. -/
def LemCellMark : Prop :=
  ∀ {r₁ r₂ p : ℕ} {P₁ : Profile (r₁ + 1)} {P₂ : Profile (r₂ + 1)}, P₁.schur = P₂.schur →
    ∀ {χ : Chart}, χ.IsProperLegal → χ.IsChartOf P₁.cells → χ.period = p →
      ¬ Ribbon.IsRibbon χ.D → 0 < χ.ω.width → AllLargeAreCells P₂ p χ.ω.width →
        ∀ K : Diagram, IsConnectedSkew K → span K = p + χ.ω.width →
          CommonCells P₁ P₂ p χ.ω.width K → LegalMarkOn p χ.ω.width K

/-- The induction hypothesis `RestorationAt p m`, `m < n`, gives the variation bound at every
properly charted parent of area below `n`. -/
theorem areaIH_of_restorationAt {p n : ℕ} (ih : ∀ m < n, RestorationAt p m) : AreaIH p n := by
  intro F H ψ hψ hp hch hF hH hS
  exact (ih F.card hF F ψ hψ hp hch rfl H hH hS).1.le

/-- **The marked literal inner** of the assembly, from `nonribbon_step` and `lem:cell`. -/
theorem nonribbonMarkedInner_of_cell (hcell : LemCellMark) (p : ℕ) :
    NonribbonMarkedInner p (LiteralInnerRel p) := by
  intro n ih F χ hχ hp hch hn hribbon H hH hS
  have hD : ¬ Ribbon.IsRibbon χ.D := fun h => hribbon h.2
  obtain ⟨r, P₁, v, hFeq⟩ := exists_profile_succ_of_chart ⟨hχ, hp⟩ hch hD
  obtain ⟨P₂, v', hHeq, hPS⟩ := Ribbon.exists_mate_profile P₁ v hFeq hH hS
  have hch' : χ.IsChartOf P₁.cells := by
    obtain ⟨t, ht⟩ := hch
    refine ⟨-v + t, ?_⟩
    rw [← SkewGluing.translate_translate, ← ht, hFeq, SkewGluing.translate_translate,
      neg_add_cancel, SkewGluing.translate_zero]
  have hcard : P₁.cells.card = n := by
    rw [← hn, hFeq, SkewGluing.card_translate]
  have IH : AreaIH p P₁.cells.card := by
    rw [hcard]; exact areaIH_of_restorationAt ih
  obtain ⟨K, hK, hKs, hmark, hrest⟩ := nonribbon_step_nr hPS hχ hch' hp hD IH
    (fun hD' hw hcells K hKc hKsp hcc => hcell hPS hχ hch' hp hD' hw hcells K hKc hKsp hcc)
  obtain ⟨ω, hω, hE, hper, hwid⟩ := hmark
  exact ⟨K, ⟨r, P₁, P₂, v, v', hFeq, hHeq, hPS, hK, hKs, hrest⟩, ω, hω, hE,
    by exact_mod_cast hper, hwid⟩

/-- **`NonribbonPrivate` from `lem:cell` and the private return.**  The literal inner and its mark
are produced (`nonribbon_step`); the remaining inputs are `LemCellMark` (lane N2) and
`NonribbonPrivateReturn` for the relation `LiteralInnerRel` (lane N3). -/
theorem nonribbonPrivate_of_cell_and_return (hcell : LemCellMark) {p : ℕ}
    (hret : NonribbonPrivateReturn p (LiteralInnerRel p)) : NonribbonPrivate p :=
  nonribbonPrivate_of_marked_inner_return (nonribbonMarkedInner_of_cell hcell p) hret

/-- **`thm:restoration`** with the literal inner and the mark on it produced: the inputs are the
spanning case of the head inclusions, `lem:cell`, the private return and the native slots. -/
theorem restoration_of_cell_inputs (hrib : RibbonSpanningHeadInclusions) (hcell : LemCellMark)
    {p : ℕ} (hret : NonribbonPrivateReturn p (LiteralInnerRel p)) (hnat : NonribbonNative p)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (hch : χ.IsChartOf F) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) :
    RestorationConclusion F χ p H :=
  restoration_of_inputs hrib (nonribbonPrivate_of_cell_and_return hcell hret) hnat hχ hp hch hH hS

end SkewRestorationTensor
