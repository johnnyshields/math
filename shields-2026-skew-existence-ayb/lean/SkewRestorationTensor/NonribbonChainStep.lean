/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/NonribbonChainStep.lean (cited tensor)
import SkewRestorationTensor.NonribbonChainInduction
import SkewMarkedFactor.MarkAtlas

/-!
# The nonribbon step with a legal mark on the common inner

Formalizes the end of the window argument in `sec:transfer` of
`shields-2026-skew-restoration-tensor.tex`: for a nonribbon chart source and any Schur mate the
matched large components yield one literal inner `K` of span `p + w`. A noncell chart supplies a
legal mark on `K`; for `w = 0` the horizontal empty mark is legal; when every large component is
a cell and `w > 0` the mark is the content of `lem:cell`, carried as the named input `hcell`.

The headline restoration proof supplies `hcell` using `lemCellMark_proved`. This module is
sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Windows
  SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid

/-- A legal mark of pitch `p` and width `w` with inner exactly `K`. -/
def LegalMarkOn (p w : ℕ) (K : Diagram) : Prop :=
  ∃ ω : MarkedInner, ω.IsLegal ∧ ω.E = K ∧ ω.period = p ∧ ω.width = w

/-- A proper legal chart whose inner is a translate of `K` supplies a legal mark on `K`. -/
theorem legalMarkOn_of_chart {ψ : Chart} {K : Diagram} {u : ℤ × ℤ} {p w : ℕ}
    (hψ : ψ.IsProperLegal) (hper : ψ.period = p) (hw : ψ.ω.width = w)
    (hE : ψ.ω.E = translate u K) : LegalMarkOn p w K := by
  refine ⟨ψ.ω.translate (-u), MarkedInner.isLegal_translate (-u) hψ.2.2.2, ?_, ?_, ?_⟩
  · rw [MarkedInner.translate_E, hE, SkewGluing.translate_translate, neg_add_cancel,
      SkewGluing.translate_zero]
  · rw [MarkedInner.period_translate]; exact hper
  · rw [MarkedInner.width_translate]; exact hw

/-- The horizontal empty mark on a connected `K` of span `p` is a legal mark of width `0`. -/
theorem legalMarkOn_empty {K : Diagram} {p : ℕ} (hK : IsConnectedSkew K) (hsp : span K = p) :
    LegalMarkOn p 0 K := by
  refine ⟨emptyMarkH K, emptyMarkH_isLegal hK, rfl, ?_, ?_⟩
  · have hne := hK.2.1
    change content (vH K) = (p : ℤ)
    unfold vH
    have h1 := span_eq_of_isConnectedSkew hK
    have h2 : content ((0 : ℤ), (1 : ℤ)) = 1 := by simp [content]
    rw [content_add, MarkedInner.content_sub, content_ne hne, content_sw hne, h2]
    omega
  · simp [MarkedInner.width, emptyMarkH, span, contents]

/-- **Marks on the common inner reconcile.** Two legal marks with the same inner `K`, the same
pitch and the same attachment type are equal (the fixed-inner uniqueness of the marked factor
library), so the marks read off two noncell charts through their translates of `K` agree whenever
their attachment types agree. -/
theorem legalMarkOn_unique {ω ω' : MarkedInner} (h : ω.IsLegal) (h' : ω'.IsLegal)
    (hE : ω'.E = ω.E) (hp : ω'.period = ω.period) (hc : ω'.case = ω.case) : ω' = ω :=
  SkewMarkedFactor.ordinary_mark_unique (Or.inl h) (Or.inl h') hE hp hc

/-- Every large positive component of the mate is a cell (span `p + w`). -/
def AllLargeAreCells {r₂ : ℕ} (P₂ : Profile (r₂ + 1)) (p w : ℕ) : Prop :=
  ∀ (A B : ℕ), IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B - A = p + w

/-- Every large component of the mate is, up to translation, one of the cells `K`. -/
def CommonCells {r₁ r₂ : ℕ} (P₁ : Profile (r₁ + 1)) (P₂ : Profile (r₂ + 1)) (p w : ℕ)
    (K : Diagram) : Prop :=
  ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
    ∃ S : Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      ∀ k, 1 ≤ k → k ≤ S.O₂.r → ∃ u, S.cellOf k = translate u K

/-- **The nonribbon step.** For a nonribbon proper legal chart source and any connected Schur
mate, the induction hypothesis on strictly smaller properly charted children gives one literal
inner `K` of span `p + w` with a legal mark, and for every large prime of the mate the occurrences
open on the pitch grid, close at phase `w`, agree with the mate in both end windows, and are
translates of `K` (cells) or carry a proper chart whose inner is a translate of `K` (noncell).

The input `hcell` supplies a legal mark on the common window when every large component is a cell
and `w > 0`; the headline restoration proof supplies it from `lemCellMark_proved`. -/
theorem nonribbon_step {r₁ r₂ p : ℕ} {P₁ : Profile (r₁ + 1)} {P₂ : Profile (r₂ + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (IH : AreaIH p P₁.cells.card)
    (hcell : 0 < χ.ω.width → AllLargeAreCells P₂ p χ.ω.width → ∀ K : Diagram,
      IsConnectedSkew K → span K = p + χ.ω.width → CommonCells P₁ P₂ p χ.ω.width K →
        LegalMarkOn p χ.ω.width K) :
    ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + χ.ω.width ∧
      LegalMarkOn p χ.ω.width K ∧
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        ∃ S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂,
          (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p χ.ω.width P₂.cells (S.placedCell k)) ∧
          (∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) ∧
          ∀ k, 1 ≤ k → k ≤ S.O₂.r →
            (span (S.cellOf k) = p + χ.ω.width → ∃ u, S.cellOf k = translate u K) ∧
            (p + χ.ω.width < span (S.cellOf k) →
              ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = χ.ω.width ∧
                χ'.IsChartOf (S.cellOf k)) ∧
            ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p → χ'.ω.width = χ.ω.width →
              χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K := by
  have hIH := noncell_chart_of_areaIH (P₂ := P₂) hχ hch hper IH
  obtain ⟨K, hK, hKs, hall⟩ := nonribbon_common_inner_of_charts hS hχ hch hper hIH
  have hω := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hwp : χ.ω.width < p := by
    have : 0 ≤ (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1
    omega
  refine ⟨K, hK, hKs, ?_, fun A B h0 hl => ?_⟩
  · by_cases hw : χ.ω.width = 0
    · rw [hw]
      exact legalMarkOn_empty hK (by omega)
    by_cases hnc : ∃ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B),
        p ≤ B - A ∧ B - A ≠ p + χ.ω.width
    · obtain ⟨A, B, h0, hl, hne⟩ := hnc
      obtain ⟨S, c1, -, c3⟩ := hall A B h0 hl
      have hr : 1 ≤ S.O₂.r := S.O₂.r_pos
      obtain ⟨j, t, -, ht⟩ := c1 1 hr
      have hsk : span (S.cellOf 1) = B - A := by
        rw [S.span_cellOf 1 hr]; simp
      rw [Setting.placedCell, SkewGluing.span_translate, hsk] at ht
      have ht1 : 1 ≤ t := by
        by_contra h
        have : t = 0 := by omega
        subst this
        omega
      have ht2 : 2 ≤ t := by
        by_contra h
        have : t = 1 := by omega
        subst this
        omega
      have hgt : p + χ.ω.width < span (S.cellOf 1) := by
        rw [hsk, ht]
        nlinarith
      obtain ⟨χ', h1, h2, h3, h4⟩ := hIH A B h0 hl S 1 le_rfl hr hgt
      obtain ⟨u, hu⟩ := (c3 1 le_rfl hr).2 χ' h1 h2 h3 h4
      exact legalMarkOn_of_chart h1 h2 h3 hu
    · push_neg at hnc
      have hcells : AllLargeAreCells P₂ p χ.ω.width := fun A B h0 hl => by
        by_contra h
        exact absurd (hnc A B h0 hl) h
      refine hcell (Nat.pos_of_ne_zero hw) hcells K hK hKs fun A B h0 hl => ?_
      obtain ⟨S, c1, -, c3⟩ := hall A B h0 hl
      refine ⟨S, fun k hk1 hk2 => (c3 k hk1 hk2).1 ?_⟩
      rw [S.span_cellOf k hk2]
      simp only [show k ≠ 0 by omega, ite_false]
      exact hcells A B h0 hl
  · obtain ⟨S, c1, c2, c3⟩ := hall A B h0 hl
    exact ⟨S, c1, c2, fun k hk1 hk2 =>
      ⟨(c3 k hk1 hk2).1, fun hgt => hIH A B h0 hl S k hk1 hk2 hgt, (c3 k hk1 hk2).2⟩⟩

/-- **The nonribbon step with the nonribbon form of `lem:cell`.** Same conclusion as
`nonribbon_step`; the input `hcell` additionally receives `¬ IsRibbon χ.D`, the hypothesis under
which `lem:cell` is a theorem (for a ribbon outer the mate has no large component and the common
window is unconstrained). -/
theorem nonribbon_step_nr {r₁ r₂ p : ℕ} {P₁ : Profile (r₁ + 1)} {P₂ : Profile (r₂ + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hD : ¬ SkewRestorationClock.Ribbon.IsRibbon χ.D) (IH : AreaIH p P₁.cells.card)
    (hcell : ¬ SkewRestorationClock.Ribbon.IsRibbon χ.D → 0 < χ.ω.width → AllLargeAreCells P₂ p χ.ω.width →
      ∀ K : Diagram, IsConnectedSkew K → span K = p + χ.ω.width →
        CommonCells P₁ P₂ p χ.ω.width K → LegalMarkOn p χ.ω.width K) :
    ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + χ.ω.width ∧
      LegalMarkOn p χ.ω.width K ∧
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        ∃ S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂,
          (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p χ.ω.width P₂.cells (S.placedCell k)) ∧
          (∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) ∧
          ∀ k, 1 ≤ k → k ≤ S.O₂.r →
            (span (S.cellOf k) = p + χ.ω.width → ∃ u, S.cellOf k = translate u K) ∧
            (p + χ.ω.width < span (S.cellOf k) →
              ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = χ.ω.width ∧
                χ'.IsChartOf (S.cellOf k)) ∧
            ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p → χ'.ω.width = χ.ω.width →
              χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K :=
  nonribbon_step hS hχ hch hper IH fun hw hcells K hK hKs hcc => hcell hD hw hcells K hK hKs hcc

end SkewRestorationTensor
