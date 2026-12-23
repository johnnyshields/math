/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeCutsSmall.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.CalibrationFull
import SkewRestorationClock.Grid.ChartMark

/-!
# The size bound from the cuts of the free heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`: "Free heads have their two actual cuts") and «Calibration on the pitch grid»
(`lem:calibration`).

`not_straddle_of_isCut`: a cut of the proper padded inverse at `d` is a balanced position, so no
positive component of the proper flags contains `d` in `(A, B]`.

`noSmallCrossing_of_freeHeadCuts`: if the free heads of the mate have both cuts (`FreeHeadCuts`
over the large intervals `LargeComp`), no positive component of span below `p` crosses the two grid
positions of a head.  At a covered head the large component of the cover is disjoint from the small
one; at a free head a crossing component contradicts the cut.  So the size bound `NoSmallCrossing`
is a consequence of the cuts of `lem:cell-blocks`, and `lem_calibration_chart_source_of_cuts` takes
those cuts as its input.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino

theorem not_straddle_of_isCut {n : ℕ} {P : Profile n} {d : ℕ}
    (hcut : IsCut (Prof.properPaddedInverse P) d) {A B : ℕ}
    (h : IsPosComp (profRows P, profCols P) A B) : ¬ (A < d ∧ d ≤ B) := by
  rintro ⟨h1, h2⟩
  have hbal := Grid.bal_of_isCut_profile P hcut
  rw [Windows.bal_iff_hAt] at hbal
  have := h.2.2.1 (d - 1) (by omega) (by omega)
  rw [show d - 1 + 1 = d by omega] at this
  omega

theorem noSmallCrossing_of_freeHeadCuts {n : ℕ} {P : Profile n} {p w M : ℕ} (hwp : w < p)
    (hsp : Prof.span P = M * p + w)
    (hfree : FreeHeadCuts (Prof.properPaddedInverse P) p w M
      (fun i => ∃ a l, LargeComp P p w a l ∧ a ≤ i ∧ i ≤ a + l)) :
    NoSmallCrossing P p w := by
  intro A B h0 hl i
  have hBs : B < Prof.span P := rows_lt_span P (posComp_b h0).1
  by_cases hcov : ∃ a l, LargeComp P p w a l ∧ a ≤ i ∧ i ≤ a + l
  · obtain ⟨a, l, ⟨A', B', hc', hl', hA', hB'⟩, hai, hia⟩ := hcov
    have hiA : a * p ≤ i * p := Nat.mul_le_mul_right p hai
    have hiB : i * p ≤ (a + l) * p := Nat.mul_le_mul_right p hia
    have hsep : A = A' → False := by
      intro e
      subst e
      have := posComp_end_unique' h0 hc'
      omega
    have hlt : A < A' → B < A' := fun h => posComp_disjoint h0 hc' h
    have hgt : A' < A → B' < A := fun h => posComp_disjoint hc' h0 h
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy A A' with h | h | h
      · have := hlt h; omega
      · exact hsep h
      · have := hgt h; omega
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy A A' with h | h | h
      · have := hlt h; omega
      · exact hsep h
      · have := hgt h; omega
  · constructor
    · rintro ⟨h1, h2⟩
      by_cases hiM : i ≤ M
      · exact not_straddle_of_isCut (hfree i hiM hcov).1 h0 ⟨h1, h2⟩
      · have : (M + 1) * p ≤ i * p := Nat.mul_le_mul_right p (by omega)
        nlinarith
    · rintro ⟨h1, h2⟩
      by_cases hiM : i ≤ M
      · exact not_straddle_of_isCut (hfree i hiM hcov).2 h0 ⟨h1, h2⟩
      · have : (M + 1) * p ≤ i * p := Nat.mul_le_mul_right p (by omega)
        nlinarith

/-- **`lem:calibration` for a chart source and any Schur mate, with the cuts of the free heads as
the input**: the first claim of `lem:cell-blocks`, "free heads have their two actual cuts", replaces
the size bound. -/
theorem lem_calibration_chart_source_of_cuts {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : FreeHeadCuts (Prof.properPaddedInverse P₂) p w M
      (fun i => ∃ a l, LargeComp P₂ p w a l ∧ a ≤ i ∧ i ≤ a + l)) :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp P₂ p w a t) ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), Probes.TrialLayout r' M a Dk ∧
        GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose (Probes.trialOuter r' M a Dk))) ∧
        GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (Probes.trialOuter r' M a Dk))) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  exact lem_calibration_chart_source hS hχ hch hper hwid hspD hlarge hIH hωK hperK hKspan hKwin
    (noSmallCrossing_of_freeHeadCuts hwp hspP₂ hfree)

end SkewRestorationClock.Grid
