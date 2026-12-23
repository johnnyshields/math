/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionNativeClosed.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionNativeAll
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Grid.FreeActionLocChart

/-!
# The native head with the bound and the cuts of the free head derived

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence; `lem:private-return`, first claim).

`lem_free_action_native_closed` is `lem_free_action_native_all` without `a < M` and without the two
cuts of the free head: `a < M` follows from the border data of the component
(`normalBorder_loc_chart_source`), and the cuts at `a p` and `a p + w + 1` from
`freeHeadCuts_chart_source`.  The one input beyond the hypotheses of the first sentence is the
vanishing of the row-deleted deviation `Cell.headDev (properPaddedInverse P₂) p w a`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon

/-- **`FreeNative` of the free head for `a ∈ {1, t}`, with `a < M` and the cuts derived.** -/
theorem lem_free_action_native_closed {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hwin : WindowsAgree p χ.ω.E P₂.cells ∨
      (WindowsAgree p χ.ω.rotate.E P₂.cells ∧ WindowsAgree p χ.ω.E P₂.rotate.cells))
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hdev : Cell.headDev (Prof.properPaddedInverse P₂) p w a = 0) :
    (WindowsAgree p χ.ω.E P₂.cells ∧ FreeNative P₂ χ.ω p M a) ∨
      (WindowsAgree p χ.ω.rotate.E P₂.cells ∧ FreeNative P₂ χ.ω.rotate p M a) := by
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hKspan : span χ.ω.E = p + w := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp, hwid] at hspE
    exact_mod_cast hspE
  have hlegR : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hperR : χ.ω.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hωp
  have hKspanR : span χ.ω.rotate.E = p + w := by
    have hspE : (span χ.ω.rotate.E : ℤ) = χ.ω.rotate.period + χ.ω.rotate.width :=
      hlegR.1.span_eq
    rw [hperR, MarkedInner.width_rotate, hwid] at hspE
    exact_mod_cast hspE
  have hMark : ∃ ωK : MarkedInner, ωK.IsLegal ∧ ωK.period = (p : ℤ) ∧ span ωK.E = p + w ∧
      WindowsAgree p ωK.E P₂.cells := by
    rcases hwin with hw | ⟨hw, -⟩
    · exact ⟨χ.ω, hω, hωp, hKspan, hw⟩
    · exact ⟨χ.ω.rotate, hlegR, hperR, hKspanR, hw⟩
  obtain ⟨ωK, hωK, hperK, hKsp, hKwin⟩ := hMark
  obtain ⟨S, i, DL, DR, -, -, -, -, -, AK, t, -, -, ht1, -, -, -, -, ⟨a₀, h1, h2⟩, -⟩ :=
    normalBorder_loc_chart_source hS hχ hch hper hwid hspD h0 hl hIH hωK hperK hKsp hKwin ha hfree
  have haM : a < M := by omega
  have hcuts := freeHeadCuts_chart_source hS hχ hch hper hwid hspD ⟨A, B, h0, hl⟩ hIH hωK hperK
    hKsp hKwin
  have hnc : ¬ ∃ a₁ l, LargeComp P₂ p w a₁ l ∧ a₁ ≤ a ∧ a ≤ a₁ + l := by
    rintro ⟨a₁, l, hl1, h3, h4⟩
    exact hfree a₁ l hl1 ⟨h3, h4⟩
  obtain ⟨c1, c2⟩ := hcuts a haM.le hnc
  exact lem_free_action_native_all hS hχ hch hper hwid hspD h0 hl ha hIH hwin hfree haM c1 c2 hdev

end SkewRestorationClock.Grid
