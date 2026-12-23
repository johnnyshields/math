/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkTrialPrefixes.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkCalibratedTrial

/-!
# Selecting the calibrated trial of a chart pair

The layout, both ratios, and the greatest large span are selected by `calibration_layout_nofree`.
The same layout supplies `SelectedTrial`; no second choice of trial or grid support beyond `t p`
is used in the selection.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Domino SkewRestorationClock.Probes

/-- The literal calibrated layout and its board, at the greatest large span `t`. -/
structure SelectedTrialPrefixes {n : ℕ} (P : Profile n) (ω : MarkedInner) (p M t r : ℕ)
    (a : ℕ → ℕ) (D : ℕ → Diagram) : Prop where
  t_pos : 1 ≤ t
  max_exists : ∃ b, LargeComp P p ω.width b t
  greatest : ∀ b l, LargeComp P p ω.width b l → l ≤ t
  layout : TrialLayout r M a D
  childData : ∀ i < r, ChildData P ω p (D i) (a i)
  children : ∀ b l, LargeComp P p ω.width b l → ∃ i < r, a i = b ∧ span (D i) = l
  trial : SelectedTrial P ω p M r a D
  gridP : GriddedBelow p (t * p + 1) (ratioP P (ω.compose (trialOuter r M a D)))
  gridM : GriddedBelow p (t * p + 1) (ratioM P (ω.compose (trialOuter r M a D)))
  extendsP : ExtendsThrough p ω.width (LargeComp P p ω.width)
    (ratioP P (ω.compose (trialOuter r M a D)))
  extendsM : ExtendsThrough p ω.width (LargeComp P.rotate p ω.width)
    (ratioM P (ω.compose (trialOuter r M a D)))

namespace SelectedTrialPrefixes

variable {n p M t r : ℕ} {P : Profile n} {ω : MarkedInner} {a : ℕ → ℕ} {D : ℕ → Diagram}

/-- Calibration below the terminal grid degree in the forward read. -/
theorem prefixP (S : SelectedTrialPrefixes P ω p M t r a D) :
    GriddedBelow p (t * p) (ratioP P (ω.compose (trialOuter r M a D))) :=
  S.gridP.mono (Nat.le_succ _)

/-- Calibration below the terminal grid degree in the turned read. -/
theorem prefixM (S : SelectedTrialPrefixes P ω p M t r a D) :
    GriddedBelow p (t * p) (ratioM P (ω.compose (trialOuter r M a D))) :=
  S.gridM.mono (Nat.le_succ _)

end SelectedTrialPrefixes

/-- Select the actual trial, its two ratios, and the greatest large span of a chart pair, using
pitch induction only on the strictly smaller source areas. -/
theorem selectedTrialPrefixes_of_chart {r p M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hspD : span χ.D = M)
    (ih : ∀ m < P₁.cells.card, Ribbon.ThmPitchAt m)
    {ω : MarkedInner} (hω : ω.IsLegal) (hpω : ω.period = p) (hwid : χ.ω.width = ω.width)
    (hwin : WindowsAgree p ω.E P₂.cells)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A) :
    ∃ (t r' : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram), SelectedTrialPrefixes P₂ ω p M t r' a D := by
  obtain ⟨u, hu⟩ := hch
  have hχp : IsProperLegalOfPitch χ p := ⟨hχ, hper⟩
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχp.span_data (show χ.IsChartOf P₁.cells from ⟨u, hu⟩)
  rw [hspD, hwid] at hspanF
  rw [hspD] at hM
  rw [hwid] at hw
  have hm : Prof.span P₂ = M * p + ω.width :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans ((Prof.span_cells (P := P₁)).symm.trans hspanF)
  have hKspan : span ω.E = p + ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hpω] at h
    exact_mod_cast h
  obtain ⟨t, ht, hmax, hgreatest, r', a, D, hlay, hchd, hchildren, hgP, hgM, hextP, hextM⟩ :=
    calibration_layout_nofree hS hχ ⟨u, hu⟩ hper hwid hspD hlarge
      (fun _ _ h0 hl S k hk₁ hk₂ hs => hIH_of_thmPitch hS hχp hu hwid h0 hl ih S k hk₁ hk₂ hs)
      hω hpω hKspan hwin
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have cw := (chart_source_end_cuts_of_lt (M' := M') hS hχ ⟨u, hu⟩ hper hwid hp2
    (by omega) hw (by rw [← hM']; exact hspanF)).1
  have hp_le := Nat.mul_le_mul_right p ht
  rw [one_mul] at hp_le
  have hlow : p ≤ t * p + 1 := hp_le.trans (Nat.le_succ _)
  have hT := selectedTrial_of_layout P₂ hω hpω hp2 hM hm hwin hlay hchd hchildren
    (hgP.mono hlow) (hgM.mono hlow) cw
  exact ⟨t, r', a, D, ⟨ht, hmax, hgreatest, hlay, hchd, hchildren, hT, hgP, hgM, hextP, hextM⟩⟩

end SkewRestorationClock.Grid
