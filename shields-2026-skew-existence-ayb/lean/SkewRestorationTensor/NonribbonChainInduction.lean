/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/NonribbonChainInduction.lean (cited tensor)
import SkewRestorationTensor.NonribbonChain
import SkewRestorationTensor.LargeIntervalMatches
import SkewRestorationTensor.RestorationExit

/-!
# The area induction on the matched noncell components

Formalizes the application of the induction hypothesis in `sec:transfer` of
`shields-2026-skew-restoration-tensor.tex`: a noncell large component of the specified mate
matches a composed southeast child `ω ∘ C` of the source, which has a proper chart of pitch `p`,
strictly smaller area and the same Schur function. The restoration step
(`restore_of_at_most_two_slots`) turns the bound on varying slots into a chart on the mate
component. Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Windows
  SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid

/-- The strong induction hypothesis at pitch `p` below area `n`: every proper legal chart source
of area below `n` and every connected Schur mate have at most two varying slots. -/
def AreaIH (p n : ℕ) : Prop :=
  ∀ (F H : Diagram) (ψ : Chart), ψ.IsProperLegal → ψ.period = p → ψ.IsChartOf F →
    F.card < n → IsConnectedSkew H → cellSchur H = cellSchur F →
    (diagramVariesSet H p).card ≤ 2

/-- Connected diagrams with associated Schur functions have equal Schur functions. -/
theorem cellSchur_eq_of_associated {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (h : Associated (cellSchur D) (cellSchur E)) :
    cellSchur D = cellSchur E := by
  rw [← cellSchur_bridge hD, ← cellSchur_bridge hE] at h ⊢
  exact CornerGluing.cellSchur_eq_of_associated _ _ h

/-- A connected Schur mate of a properly charted source of smaller area has a proper chart of
the same pitch and width. -/
theorem chart_of_areaIH {p n : ℕ} (IH : AreaIH p n) {ψ : Chart} {F H : Diagram}
    (hψ : ψ.IsProperLegal) (hper : ψ.period = p) (hF : ψ.IsChartOf F) (hn : F.card < n)
    (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) :
    ∃ ψ' : Chart, ψ'.IsProperLegal ∧ ψ'.period = p ∧ ψ'.ω.width = ψ.ω.width ∧ ψ'.IsChartOf H := by
  obtain ⟨-, ψ', hl, hc, hp, hw, -⟩ :=
    restore_of_at_most_two_slots hψ hper hF hH hS (IH F H ψ hψ hper hF hn hH hS)
  exact ⟨ψ', hl, hp, hw, hc⟩

/-- The proper determinant of a chart source is the corner function of the interior of its
parent. -/
theorem proper_det_eq_corner_of_chart {m : ℕ} {P₁ : Profile (m + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) :
    (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      CornerGluing.cellSchur
        (CornerGluing.diagramInterior ((toCornerMarked χ.ω).compose χ.D))
        ((isLegal_toCorner χ.ω).mpr hχ.2.2.2 |>.connected_compose
          (isConnectedSkew_iff.mpr hχ.1)).1.interior := by
  obtain ⟨t, ht⟩ := hch
  rw [corner_det_eq_interior P₁]
  have h1 : CornerGluing.diagramInterior P₁.cells =
      translate t (CornerGluing.diagramInterior ((toCornerMarked χ.ω).compose χ.D)) := by
    rw [ht, toCornerMarked_compose']
    exact CornerGluing.interior_translate χ.parent t
  have hI := ((isLegal_toCorner χ.ω).mpr hχ.2.2.2 |>.connected_compose
    (isConnectedSkew_iff.mpr hχ.1)).1.interior
  refine (CornerGluing.cellSchur_congr h1 _ (CornerGluing.isSkew_translate t hI)).trans ?_
  exact CornerGluing.cellSchur_translate _ hI t

/-- **The chart existence for the noncell matched components from the area induction.** For the
`Setting` of any large prime of the mate, each occurrence component of span above `p + w` has the
Schur function of a composed child `ω ∘ C` of the source, with a proper chart of strictly
smaller area, so `AreaIH` gives it a proper chart of pitch `p` and width `w`. -/
theorem noncell_chart_of_areaIH {r₁ r₂ p : ℕ} {P₁ : Profile (r₁ + 1)} {P₂ : Profile (r₂ + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (IH : AreaIH p P₁.cells.card) :
    ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + χ.ω.width < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = χ.ω.width ∧
        χ'.IsChartOf (S.cellOf k) := by
  intro A B h0 hl S k hk1 hk2 hgt
  have hω := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hspan : (toCornerMarked χ.ω).period ≤ ((B - A : ℕ) : ℤ) := by
    change χ.ω.period ≤ _
    rw [hωp]
    exact_mod_cast hl
  obtain ⟨C, hCa, hCs⟩ := largeComponent_is_child P₂ hω hχ.1 hχ.2.1
    (S.hP.symm.trans (proper_det_eq_corner_of_chart hχ hch)) h0 hspan
  have hCc : IsConnectedSkew C.1 := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hχ.1.1) C.2
  have hf2 : 2 ≤ χ.ω.period := by
    have heSpan := SkewGluing.two_le_span_of_two_le_card hω.1.1 hχ.2.2.1
    have hePitch := hω.1.span_eq
    have hwz : 0 ≤ (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1
    rw [hωp] at hePitch hwz ⊢
    omega
  have hsk : span (S.cellOf k) = B - A := by
    rw [S.span_cellOf k hk2]
    simp only [show k ≠ 0 by omega, ite_false]
  have hp0 : 0 < p := by omega
  have hspC : 2 ≤ span C.1 := by
    have h1 : ((B - A : ℕ) : ℤ) = (span C.1 : ℤ) * p + χ.ω.width := by
      have h2 : ((B - A : ℕ) : ℤ) = (span C.1 : ℤ) * χ.ω.period + χ.ω.width := hCs
      rw [h2, hωp]
    by_contra hlt
    have : span C.1 ≤ 1 := by omega
    have h2 : ((B - A : ℕ) : ℤ) ≤ p + χ.ω.width := by
      rw [h1]; nlinarith
    omega
  have hψ : (⟨C.1, χ.ω⟩ : Chart).IsProperLegal :=
    ⟨hCc, hspC.trans Finset.card_image_le, hχ.2.2.1, hω⟩
  have hcard : (⟨C.1, χ.ω⟩ : Chart).parent.card < P₁.cells.card := by
    obtain ⟨t, ht⟩ := hch
    rw [ht, Plan.MarkFacts.card_translate]
    exact (composed_child_area_le hω hωp hf2 hχ.1 C.2).2
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  have hcell : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
    simp only [Setting.cellOf, hi, dite_true]
  have hconn : IsConnectedSkew (S.cellOf (i + 1)) := by
    rw [hcell]; exact isConnectedSkew_compProfile _
  have hcc : IsConnectedSkew (⟨C.1, χ.ω⟩ : Chart).parent := hω.isConnectedSkew_compose hCc
  have hsch : cellSchur (S.cellOf (i + 1)) = cellSchur ((⟨C.1, χ.ω⟩ : Chart).parent) := by
    obtain ⟨ε, hε⟩ := compProfile_schur_occ S.O₂ hi
    have hu : IsUnit (((ε : ℤ) : Lambda)) := (Units.isUnit ε).map (Int.castRingHom Lambda)
    apply cellSchur_eq_of_associated hconn hcc
    rw [hcell, cellSchur_cells, hε]
    exact (associated_unit_mul_left _ _ hu).trans hCa
  exact chart_of_areaIH (ψ := ⟨C.1, χ.ω⟩) IH hψ hper ⟨0, SkewGluing.translate_zero.symm⟩ hcard hconn hsch

end SkewRestorationTensor
