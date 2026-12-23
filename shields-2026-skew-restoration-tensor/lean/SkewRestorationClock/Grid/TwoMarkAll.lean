/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkAll.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkA1
import SkewRestorationClock.Grid.TwoMarkAt
import SkewRestorationClock.Grid.TwoMarkCell
import SkewRestorationClock.Grid.FreeActionAll
import SkewRestorationClock.Grid.FreeActionTied
import SkewRestorationClock.Grid.FreeActionNativeRows

/-!
# Two-mark `lem:free-action` for `a ∈ {1, t}` and `FreeNative`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(\Cref{lem:free-action}): "In either read, if `J_a` is free with `a = 1` or `a = t`, its principal
projection agrees on `R_0` with a native neutral projection", using the mate's own legal mark
`ωK` (`WindowsAgree p ωK.E P₂.cells`) with no `MateMarkChoice` identification.

* `lem_free_action_tied_K`: `FreeHeadActionTied P₂ p M a w` for `a ∈ {1, t}`;
* `lem_free_action_all_K`: `FreeHeadAction P₂ p M a w` for `a ∈ {1, t}`;
* `lem_free_action_native_K`, `lem_free_action_native_closed_K`: `FreeNative P₂ ωK p M a` from
  `Cell.headDev (Prof.properPaddedInverse P₂) p w a = 0`, deriving `a < M` and the two head cuts.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell
  SkewRestorationClock.Domino PowerSeries Matrix

set_option maxHeartbeats 1500000

/-- **Two-mark `lem:free-action`, first sentence, for `a ∈ {1, t}` with the cap-table tie.** -/
theorem lem_free_action_tied_K {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (ωK : MarkedInner) (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwK : ωK.width = w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    FreeHeadActionTied P₂ p M a w := by
  obtain ⟨-, -, -, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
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
  obtain ⟨S, -, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0 hl
  obtain ⟨t, hst⟩ := exists_t_of_setting S hl hwp
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    omega
  rcases Nat.lt_or_ge 1 t with ht2 | ht2
  · have ht2' : 2 * p + w ≤ B - A := by
      have : 2 * p ≤ t * p := Nat.mul_le_mul_right p ht2
      omega
    rcases ha with rfl | hat
    · exact lem_free_action_a1_K_tied hS hχ ⟨u, hu⟩ hper hwid hspD h0 hl ht2' hIH ωK hωK
        hperK hwK hKwin hfree
    · have ha2 : 2 ≤ a := by
        have : 2 * p ≤ a * p := by omega
        exact Nat.le_of_mul_le_mul_right this hp0
      exact lem_free_action_at_K_tied hS hχ ⟨u, hu⟩ hper hwid hspD h0 hl hat ha2 hIH ωK hωK
        hperK hwK hKwin hfree
  · have ht : t = 1 := by omega
    subst ht
    have hcell : B - A = p + w := by omega
    have ha1 : a = 1 := by
      rcases ha with rfl | h
      · rfl
      · have : a * p = 1 * p := by omega
        exact Nat.eq_of_mul_eq_mul_right hp0 this
    subst ha1
    exact lem_free_action_cell_K_tied hS hχ ⟨u, hu⟩ hper hwid hspD h0 hl hcell hIH ωK hωK
      hperK hwK hKwin hfree

/-- **Two-mark `lem:free-action`, first sentence, for `a ∈ {1, t}`.** -/
theorem lem_free_action_all_K {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (ωK : MarkedInner) (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwK : ωK.width = w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    FreeHeadAction P₂ p M a w := by
  obtain ⟨cs, s₀, t₀, R₀, C₀, hc, h⟩ :=
    lem_free_action_tied_K hS hχ hch hper hwid hspD h0 hl ha hIH ωK hωK hperK hwK hKwin hfree
  exact ⟨cs, s₀, t₀, R₀, C₀, hc.1, h⟩

/-- **`FreeNative` of the free head `a ∈ {1, t}` for the mark `ωK` of the mate.** -/
theorem lem_free_action_native_K {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (ωK : MarkedInner) (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwK : ωK.width = w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (haM : a < M)
    (c1 : IsCut (Prof.properPaddedInverse P₂) (a * p))
    (c2 : IsCut (Prof.properPaddedInverse P₂) (a * p + (w + 1)))
    (hdev : Cell.headDev (Prof.properPaddedInverse P₂) p w a = 0) :
    FreeNative P₂ ωK p M a := by
  have hT := lem_free_action_tied_K hS hχ hch hper hwid hspD h0 hl ha hIH ωK hωK hperK hwK
    hKwin hfree
  obtain ⟨cs, s, t, R, C, ⟨hb, hI, hTT, hs, ht, hR, hC⟩, hact⟩ := hT
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans ((Prof.span_cells (P := P₁)).symm.trans hspF)
  have ha1 : 1 ≤ a := by
    rcases ha with rfl | hat
    · exact le_rfl
    · by_contra h
      have : a = 0 := by omega
      subst this
      omega
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨e1, -⟩, -, -, ⟨e4, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁) (P₂ := P₂)
    hS hχ hch hper hwid hp2 (by omega) hwp hspF
  exact freeNative_of_action_dev_w hwK hωK hperK hp2 hspP₂ hKwin ha1 haM e1 e4 c1 c2 hb hs ht
    hR hC hI hTT hact hdev

/-- **`FreeNative P₂ ωK p M a` for `a ∈ {1, t}`, with `a < M` and the head cuts derived.** -/
theorem lem_free_action_native_closed_K {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (ωK : MarkedInner) (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwK : ωK.width = w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hdev : Cell.headDev (Prof.properPaddedInverse P₂) p w a = 0) :
    FreeNative P₂ ωK p M a := by
  have hKspan : span ωK.E = p + w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hperK, hwK] at hspE
    exact_mod_cast hspE
  obtain ⟨S, i, DL, DR, -, -, -, -, -, AK, t, -, -, ht1, -, -, -, -, ⟨a₀, h1, h2⟩, -⟩ :=
    normalBorder_loc_chart_source hS hχ hch hper hwid hspD h0 hl hIH hωK hperK hKspan hKwin ha
      hfree
  have haM : a < M := by omega
  have hcuts := freeHeadCuts_chart_source hS hχ hch hper hwid hspD ⟨A, B, h0, hl⟩ hIH hωK hperK
    hKspan hKwin
  have hnc : ¬ ∃ a₁ l, LargeComp P₂ p w a₁ l ∧ a₁ ≤ a ∧ a ≤ a₁ + l := by
    rintro ⟨a₁, l, hl1, h3, h4⟩
    exact hfree a₁ l hl1 ⟨h3, h4⟩
  obtain ⟨c1, c2⟩ := hcuts a haM.le hnc
  exact lem_free_action_native_K hS hχ hch hper hwid hspD h0 hl ha hIH ωK hωK hperK hwK hKwin
    hfree haM c1 c2 hdev

end SkewRestorationClock.Grid
