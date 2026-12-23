/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionNbChart.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2FreeSepHead
import SkewRestorationClock.Compensation.Comp2FreeSepHnb
import SkewRestorationClock.Grid.ChartKids
import SkewRestorationClock.Grid.ChartChildren
import SkewRestorationClock.Domino.ChartLargeHeights

/-!
# `eq:normal-border` at a free head of a chart source and any Schur mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "Thus `eq:normal-border` holds through degree `a p + w`, including the
incident terminal `S` when `a = t`.  ... The two source ends give `-(A' + B') v` on this shifted
head."

`normalBorder_chart_source`: for a proper legal chart `χ` of pitch `p` and width `w`, a source
profile `P₁` with `P₁.cells` a translate of `χ.ω ∘ χ.D`, any Schur mate `P₂`, a positive component
`[A, B]` of the mate with `p ≤ B - A` and a head `a = 1` or `a = t` (`B - A = t p + w`) not covered
by any large component of the mate, there are a `Setting` of the prime of the component, a left
and a right source end `D_L`, `D_R` (each `χ.D` or an occurrence component, in a composite over
`χ.ω`) and an outer `A_K` of the first occurrence of the prime in the mate over the mark `ωK`, with
`SmallSeries f (a p + w) (U_{P₂} · U_{ωK^* ∘ A_K^*} - U_{χ.ω ∘ D_L} · U_{χ.ω^* ∘ D_R^*})`.

What produces the `Setting` and its occurrences is `setting_of_component_of_chart` (no hypothesis on
the mate beyond the Schur equality); the source occurrences are composites over `χ.ω`
(`exists_composite_occ`, `chart_largeHeights`); the grid start of the first occurrence of the mate
and the windows are `chart_source_children`, `windows_of_chart`; the occurrences of the mate are
composites over `ωK` by `hocc_of_windows`, whose hypotheses are the induction hypothesis `hIH` of
the paper and the mark `ωK` with the windows of the mate (`hKwin`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Compensation SkewRestorationClock.Domino PowerSeries

/-- **The normal-border congruence at a free head for a chart source and any Schur mate.** -/
theorem normalBorder_chart_source {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    ∃ (f : Lambda) (S : Setting p w (B - A) f P₁ P₂) (i : ℕ) (DL DR : Diagram),
      i ≤ S.O₁.r ∧ IsConnectedSkew DL ∧ IsConnectedSkew DR ∧
      (i = 0 ∧ DL = χ.D ∨ ∃ (k : ℕ) (hk : k < S.O₁.r), i = k + 1 ∧ ∃ u : ℤ × ℤ,
        (compProfile (S.O₁.flags.comp k hk)).cells = translate u (χ.ω.compose DL)) ∧
      (i = S.O₁.r ∧ DR = χ.D ∨ ∃ (k : ℕ) (hk : k < S.O₁.r), i = k ∧ ∃ u : ℤ × ℤ,
        (compProfile (S.O₁.flags.comp k hk)).cells = translate u (χ.ω.compose DR)) ∧
      ∃ AK : Diagram, IsConnectedSkew AK ∧
      SmallSeries f (a * p + w)
        (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
            diagU (ωK.rotate.compose (rotate AK)) -
          diagU (χ.ω.compose DL) * diagU (χ.ω.rotate.compose (rotate DR))) := by
  classical
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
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
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  obtain ⟨hgridL, -⟩ := chart_source_children hS hχ ⟨u, hu⟩ hper hwid hspD hIH hωK hperK hKspan
    hKwin
  obtain ⟨S, ⟨i0, hi0, hAi0⟩, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0 hl
  obtain ⟨t, hst⟩ := exists_t_of_setting S hl hwp
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    omega
  have hwin : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
    windows_of_chart S hχ ⟨u, hu⟩ hper hwid hp2 hM2 hwp hl hspF ht1 (by rw [hwid]; exact hst)
  -- the first occurrence of the prime in the mate is a large component on the grid
  have hc1 : IsPosComp (profRows P₂, profCols P₂) (S.O₂.a 1) (S.O₂.e 0) :=
    S.O₂.flags.comp 0 S.O₂.r_pos
  have he0 : S.O₂.e 0 = S.O₂.a 1 + (B - A) := S.O₂.e_eq 0 S.O₂.r_pos
  obtain ⟨a₀, l₀, hA₀, hB₀⟩ := hgridL _ _ hc1 (by omega)
  have hl₀ : l₀ = t := by
    have h2 : (a₀ + l₀) * p = a₀ * p + l₀ * p := by ring
    have : l₀ * p = t * p := by omega
    exact Nat.eq_of_mul_eq_mul_right hp0 this
  have hLC : LargeComp P₂ p w a₀ t := ⟨_, _, hc1, by omega, hA₀, by rw [← hl₀]; exact hB₀⟩
  have hb0 : 0 < S.O₂.a 1 := by have := isPosComp_start_pos P₂ hc1; omega
  have hgrid : p ∣ S.O₂.a 1 := ⟨a₀, by rw [hA₀]; ring⟩
  have haa : a = 1 ∨ a = t := by
    rcases ha with h | h
    · exact Or.inl h
    · right
      have : a * p = t * p := by omega
      exact Nat.eq_of_mul_eq_mul_right hp0 this
  have hfr : ¬ (S.O₂.a 1 ≤ a * p ∧ a * p + w ≤ S.O₂.a 1 + (B - A)) := by
    rintro ⟨h1, h2⟩
    refine hfree a₀ t hLC ⟨?_, ?_⟩
    · exact Nat.le_of_mul_le_mul_right (by rw [hA₀] at h1; exact h1) hp0
    · have h3 : a * p ≤ (a₀ + t) * p := by
        have : (a₀ + t) * p = a₀ * p + t * p := by ring
        omega
      exact Nat.le_of_mul_le_mul_right h3 hp0
  -- source occurrences are composites over the mark of the chart
  have hLH := chart_largeHeights (χ := χ) ⟨hχ, hper⟩ hu
  have hocc₁ : ∀ (k : ℕ) (hk : k < S.O₁.r), ∃ (Dk : Diagram) (u : ℤ × ℤ), IsConnectedSkew Dk ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (χ.ω.compose Dk) := by
    intro k hk
    obtain ⟨D, hD, -, u', hu'⟩ := exists_composite_occ P₁ S.O₁ hω hωp hp2 hχ.1 hu hLH ht1
      (by rw [hwid]; exact hst) hk
    exact ⟨D, u', hD, hu'⟩
  -- the first occurrence of the mate is a composite over the mark of `K`
  obtain ⟨AK, uK, MD, hAK, -, -, -, hocc₂⟩ := hocc_of_windows S hωK hperK hwp hKspan hKwin hwin
    (fun k hk1 hk2 hk3 => hIH A B h0 hl S k hk1 hk2 hk3) ht1 hst (Nat.lt_succ_self t) 0
    S.O₂.r_pos
  obtain ⟨i, DL, DR, hi, hDL, hDR, hL, hR, hsm⟩ := border_small_ends_head S.hf S.hfs S.hs S.hd
    S.O₁ S.O₂ S.hM S.hMne S.hP (fun k hk => S.O₁.mate_occ_eq hk) (fun k hk => S.O₂.mate_occ_eq hk)
    hwp ht1 hst hb0 hgrid haa hfr hω hχ.1 hu hocc₁ hωK hAK hocc₂
  exact ⟨_, S, i, DL, DR, hi, hDL, hDR, hL, hR, AK, hAK, hsm⟩

end SkewRestorationClock.Grid
