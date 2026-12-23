/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChartMark.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.CalibrationFull
import SkewRestorationClock.Grid.ExtensionFull

/-!
# A noncell component supplies the legal mark of `K`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows` and the paragraph after it): "If a noncell occurs, its chart supplies a legal mark on
`K`."

`exists_mark_of_noncell`: if the mate has a large positive component of coarse span at least `2`,
the induction hypothesis `hIH` gives a chart of its cell, and the mark of that chart is a legal mark
of period `p` on a diagram of span `p + w` whose windows agree with those of the mate.

`lem_extension_chart_source_noncell`, `lem_calibration_chart_source_noncell`: `lem:extension` and
`lem:calibration` for a chart source and any Schur mate with a noncell large component, with the
induction hypothesis `hIH` as the only input of the first and `NoSmallCrossing` the only further
input of the second.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino

/-- **A noncell large component supplies a legal mark on a diagram with the windows of the mate.** -/
theorem exists_mark_of_noncell {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hnc : ∃ a l, LargeComp P₂ p w a l ∧ 2 ≤ l) :
    ∃ ωK : MarkedInner, ωK.IsLegal ∧ ωK.period = p ∧ span ωK.E = p + w ∧
      WindowsAgree p ωK.E P₂.cells := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  obtain ⟨u, hu⟩ := hch
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  obtain ⟨a, l, ⟨A', B', h0', hl', hA', hB'⟩, hl2⟩ := hnc
  obtain ⟨S', ⟨i', hi', hAi'⟩, -⟩ :=
    setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0' hl'
  have hs' : B' - A' = l * p + w := by rw [hB', hA']; ring_nf; omega
  obtain ⟨t', hst'⟩ := exists_t_of_setting S' hl' hwp
  have ht' : 1 ≤ t' := by
    by_contra h
    have : t' = 0 := by omega
    subst this
    omega
  have hwin' : ∀ k ≤ S'.O₂.r, WindowsAgree p (S'.cellOf k) P₂.cells :=
    windows_of_chart S' hχ ⟨u, hu⟩ hper hwid hp2 hM2 hwp hl' hspF ht' (by rw [hwid]; exact hst')
  have hk1 : i' + 1 ≤ S'.O₂.r := hi'
  have hcsp : span (S'.cellOf (i' + 1)) = B' - A' := by
    rw [S'.span_cellOf (i' + 1) hk1]; simp
  have hbig : p + w < span (S'.cellOf (i' + 1)) := by
    rw [hcsp, hs']; nlinarith
  obtain ⟨χ', h1, h2, h3, h4⟩ := hIH A' B' h0' hl' S' (i' + 1) (by omega) hk1 hbig
  obtain ⟨t₂, ht₂⟩ := h4
  have hω' : χ'.ω.IsLegal := h1.2.2.2
  have hωp' : χ'.ω.period = (p : ℤ) := by rw [← h2]; rfl
  have hspE' : (span χ'.ω.E : ℤ) = χ'.ω.period + χ'.ω.width := hω'.1.span_eq
  have hE'span : span χ'.ω.E = p + w := by
    rw [hωp', h3] at hspE'; exact_mod_cast hspE'
  exact ⟨χ'.ω, hω', hωp', hE'span,
    (windowsAgree_composite_inner (p := p) hω' h1.1 hωp' ht₂).symm.trans (hwin' (i' + 1) hk1)⟩

/-- **`lem:extension` for a chart source and any Schur mate with a noncell large component**: the
induction hypothesis `hIH` is the only input. -/
theorem lem_extension_chart_source_noncell {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hnc : ∃ a l, LargeComp P₂ p w a l ∧ 2 ≤ l) :
    ∃ (ωK : MarkedInner) (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), ωK.IsLegal ∧ ωK.period = p ∧
      TrialLayout r' M a Dk ∧
      ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
      ExtendsThrough p w (LargeComp P₂.rotate p w)
        (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
  obtain ⟨ωK, hωK, hperK, hKspan, hKwin⟩ :=
    exists_mark_of_noncell hS hχ hch hper hwid hspD hIH hnc
  obtain ⟨r', a, Dk, hlay, h1, h2⟩ :=
    lem_extension_chart_source hS hχ hch hper hwid hspD hIH hωK hperK hKspan hKwin
  exact ⟨ωK, r', a, Dk, hωK, hperK, hlay, h1, h2⟩

/-- **`lem:calibration` for a chart source and any Schur mate with a noncell large component.** -/
theorem lem_calibration_chart_source_noncell {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hnc : ∃ a l, LargeComp P₂ p w a l ∧ 2 ≤ l) (hSmall : NoSmallCrossing P₂ p w) :
    ∃ (ωK : MarkedInner) (t : ℕ), ωK.IsLegal ∧ ωK.period = p ∧ 1 ≤ t ∧
      (∃ a, LargeComp P₂ p w a t) ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' M a Dk ∧
        GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
  obtain ⟨ωK, hωK, hperK, hKspan, hKwin⟩ :=
    exists_mark_of_noncell hS hχ hch hper hwid hspD hIH hnc
  obtain ⟨a, l, ⟨A', B', h0', hl', -, -⟩, -⟩ := hnc
  obtain ⟨t, ht1, hmaxA, hmaxl, rest⟩ :=
    lem_calibration_chart_source hS hχ hch hper hwid hspD ⟨A', B', h0', hl'⟩ hIH hωK hperK hKspan
      hKwin hSmall
  exact ⟨ωK, t, hωK, hperK, ht1, hmaxA, hmaxl, rest⟩

end SkewRestorationClock.Grid
