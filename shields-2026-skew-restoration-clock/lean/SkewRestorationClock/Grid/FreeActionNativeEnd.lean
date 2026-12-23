/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionTurnedComp

/-!
# `FreeNative` of the free head whose mirror is the end of a large component of any span

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence).

`lem_free_action_native_of_end`: on a chart source and Schur mate, the free head `a` (`a = 1` or
`a = t`) whose mirror head is the end head of a large component `LargeComp P₂ p w a₀ l`,
`a₀ + l + a = M`, has `FreeNative`.  The turned read starts a large interval at the head `a`; its
first head has the initial positive rows (`headDev_turned_of_comp`).  For `a = 1` every covered
mirror is of this form (`mirror_end_of_a1`), so `lem_free_action_native_a1_covered` covers the free
head `1` opposite any covered head.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes

theorem lem_free_action_native_of_end {r p w M a a₀ l : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadActionTied P₂ p M a w)
    (hc1 : LargeComp P₂ p w a₀ l) (hmir : a₀ + l + a = M) :
    FreeNative P₂ χ.ω p M a := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hKspan : span χ.ω.E = p + w := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp, hwid] at hspE
    exact_mod_cast hspE
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans ((Prof.span_cells (P := P₁)).symm.trans hspF)
  obtain ⟨-, hkids⟩ := chart_source_children hS hχ hch hper hwid hspD hIH hω hωp hKspan hKwin
  obtain ⟨D, hD, hsD, hcd⟩ := hkids_of_charts (ω := χ.ω) (p := p) (w := w) hω hωp hkids a₀ l hc1
  have hflags := component_flags_of_childData P₂ hω hωp hD hKwin hcd
  obtain ⟨-, hpc⟩ := hcd
  rw [hsD, hwid] at hpc
  rw [hsD, hwid] at hflags
  obtain ⟨hC, hI, hCT, hIT⟩ := hflags
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨-, cwT⟩, ⟨-, cpT⟩, -, -⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁)
    (P₂ := P₂) hS hχ hch hper hwid hp2 (by omega) hwp hspF
  have hl1 : 1 ≤ l := by
    obtain ⟨A', B', hc', hl', hA', hB'⟩ := hc1
    by_contra hcon
    have : l = 0 := by omega
    subst this
    have hB'' : B' = a₀ * p + w := by rw [hB']; simp
    omega
  have hys : (a₀ + l) * p + w < Prof.span P₂ := by
    have := rows_lt_span P₂ (posComp_b hpc).1
    exact this
  have hgp : a₀ * p + p ≤ (a₀ + l) * p + w := by
    have : (a₀ + l) * p = a₀ * p + l * p := by ring
    have : p ≤ l * p := Nat.le_mul_of_pos_left p hl1
    omega
  have hturn := headDev_turned_of_comp P₂ (g := a₀ * p) (y := (a₀ + l) * p + w) (a := a)
    (by omega) hys.le hpc hgp (by omega)
    (by
      rw [hspP₂]
      have h1 : (M' + 1) * p = (a₀ + l + a) * p := by rw [hmir]
      have h2 : (a₀ + l + a) * p = (a₀ + l) * p + a * p := by ring
      omega)
    cwT cpT hC hI hCT hIT
  exact lem_free_action_native_of_turned hS hχ hch hper hwid hspD h0 hl ha hIH hKwin hfree hcell
    hturn

/-- **`FreeNative` of the free head `1` opposite any covered head.**  The covering component has any
span; the mirror of the head `1` is its end head. -/
theorem lem_free_action_native_a1_covered {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadActionTied P₂ p M 1 w)
    {a₀ l : ℕ} (hc1 : LargeComp P₂ p w a₀ l) (hcov : a₀ ≤ M - 1 ∧ M - 1 ≤ a₀ + l) :
    FreeNative P₂ χ.ω p M 1 := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hspD] at hM2
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans ((Prof.span_cells (P := P₁)).symm.trans hspF)
  have := mirror_end_of_a1 (by omega) hspP₂ hc1 hcov
  exact lem_free_action_native_of_end hS hχ hch hper hwid hspD h0 hl (Or.inl rfl) hIH hKwin hfree
    hcell hc1 (by omega)

end SkewRestorationClock.Grid
