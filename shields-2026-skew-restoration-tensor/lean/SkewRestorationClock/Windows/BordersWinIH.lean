/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinIH.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Windows.BordersWinClosing
import SkewRestorationClock.Windows.BordersWinCoveredGeneric
import SkewRestorationClock.Domino.ChartLargeHeights
import SkewRestorationClock.Probes.Pitch
import SkewRestorationClock.Probes.ParentCutsGeneric
import SkewRestorationClock.Windows.BordersWinMateWindowWords

/-!
# The induction hypothesis of `lem:windows` from `thm:pitch` at smaller areas

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(the set-up of `lem:windows`: "The induction hypothesis and `prop:two-slots` give the matched
component an actual chart of pitch `p`").

`hIH_of_thmPitch`: for a chart source `P₁.cells = v + χ.parent` over a legal mark of pitch `p`,
a connected Schur mate `P₂`, a large positive component `[A, B]` of the mate, the `Setting` of its
prime and a matched component `k` of span above `p + w`: if `thm:pitch` holds at every area below
that of the source (`ThmPitchAt m`, `m < P₁.cells.card`), the component has a proper legal chart
of pitch `p` and width `w`.  The source component of the same function opens on the grid
(`posComp_grid_of_largeHeights`), is the parent of a proper legal chart of smaller area
(`exists_proper_composite_comp'`, `card_comp_lt`), and `ThmPitchAt` at that area gives the chart of
the mate component (`cellSchur_comp_occ_eq`).

`lem_windows_of_thmPitch`: `lem_windows_chart_source` with `hIH` replaced by `ThmPitchAt m` for
`m` below the source area.  `coveredHeadAtP_of_chart`: every head of a large component of span
`l p + w`, `2 ≤ l`, of any Schur mate is `CoveredHeadAtP`; no induction hypothesis is used.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock

/-- **The induction hypothesis of `lem:windows` from `ThmPitchAt` below the source area.** -/
theorem hIH_of_thmPitch {r p w : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : IsProperLegalOfPitch χ p) {v : ℤ × ℤ}
    (hF : P₁.cells = translate v χ.parent) (hwid : χ.ω.width = w) {A B : ℕ}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A)
    (ih : ∀ m < P₁.cells.card, Ribbon.ThmPitchAt m)
    (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ S.O₂.r) (hsp : p + w < span (S.cellOf k)) :
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
      χ'.IsChartOf (S.cellOf k) := by
  have hch : χ.IsChartOf χ.parent := ⟨0, (SkewGluing.translate_zero).symm⟩
  obtain ⟨-, -, -, hp, hw⟩ := hχ.span_data hch
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hχ.2]; rfl
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hLH := Domino.chart_largeHeights hχ hF
  rw [hwid] at hLH
  have hPF : ∃ v', χ.ω.compose χ.D = translate v' P₁.cells := ⟨-v, eq_translate_symm hF⟩
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  have hc := S.O₂.flags.comp i hi
  have hcell : S.cellOf (i + 1) = (compProfile hc).cells := by
    simp only [Setting.cellOf, hi, dite_true]
  have hspan : span (S.cellOf (i + 1)) = B - A := by
    rw [S.span_cellOf (i + 1) hk2]; simp
  rw [hspan] at hsp
  -- the shape of the span of the prime
  obtain ⟨t, ht2, hst⟩ : ∃ t, 2 ≤ t ∧ B - A = t * p + w := by
    obtain ⟨c, hc'⟩ := hsw_of_largeHeights hPF hLH hP h0 hlarge
    have hw' : (w : ℤ) < p := by rw [← hwid]; exact_mod_cast hw
    have h1 : (p : ℤ) + w < ((B - A : ℕ) : ℤ) := by exact_mod_cast hsp
    have hc2 : 2 ≤ c := by
      by_contra hlt
      have : c ≤ 1 := by omega
      have h2 : (0 : ℤ) ≤ p := by positivity
      nlinarith
    refine ⟨c.toNat, by omega, ?_⟩
    have hct : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have : ((B - A : ℕ) : ℤ) = ((c.toNat * p + w : ℕ) : ℤ) := by
      push_cast; rw [hct]; linarith
    exact_mod_cast this
  -- the source occurrence
  have hk : 0 < S.O₁.r := S.O₁.r_pos
  have hc₁ := S.O₁.flags.comp 0 hk
  have he₁ := S.O₁.e_eq 0 hk
  obtain ⟨-, hb₁, hgrid, -⟩ := posComp_grid_of_largeHeights hPF hLH hc₁
    (by rw [he₁]; omega)
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, S.O₁.a (0 + 1) = a₁ * p :=
    ⟨S.O₁.a (0 + 1) / p, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hgrid)).symm⟩
  have hb₁' : S.O₁.e 0 = (a₁ + t) * p + χ.ω.width := by
    rw [hwid, Nat.add_mul]
    omega
  obtain ⟨D, u, hD', hu⟩ := exists_proper_composite_comp' P₁ hωL hχ.2 hp
    (A := χ.D) hD hχ.1 hF ht2 hc₁ ha₁ hb₁'
  have hb₁r : S.O₁.e 0 < Prof.span P₁ := rows_lt_span P₁ (posComp_b hc₁).1
  have hlt := card_comp_lt P₁ hc₁ hb₁r
  have hcard : (Chart.mk D χ.ω).parent.card = (compProfile hc₁).cells.card := by
    rw [hu, card_translate]
  have hpc : χ.parent.card = P₁.cells.card := by rw [hF, card_translate]
  have hlt' : (Chart.mk D χ.ω).parent.card < P₁.cells.card := by rw [hcard]; exact hlt
  have hHc : IsConnectedSkew (S.cellOf (i + 1)) := by
    rw [hcell]; exact isConnectedSkew_compProfile _
  have hSch : cellSchur (S.cellOf (i + 1)) = cellSchur (Chart.mk D χ.ω).parent := by
    have := cellSchur_comp_occ_eq S.O₂ S.O₁ hi hk
    rw [hcell]
    calc cellSchur (compProfile hc).cells = cellSchur (compProfile hc₁).cells := this
      _ = cellSchur (translate u (Chart.mk D χ.ω).parent) := by rw [hu]
      _ = cellSchur (Chart.mk D χ.ω).parent := cellSchur_translate _ _
  obtain ⟨-, χ'', hχ'', hch'', hwd, -⟩ := ih _ hlt' (Chart.mk D χ.ω).parent (Chart.mk D χ.ω) p
    hD' ⟨0, (SkewGluing.translate_zero).symm⟩ rfl (S.cellOf (i + 1)) hHc hSch
  exact ⟨χ'', hχ''.1, hχ''.2, hwd.trans hwid, hch''⟩

/-- **`lem:windows` for a chart source from `thm:pitch` at smaller areas** (tex l. 539-541, with the
induction hypothesis of l. 521 supplied by `hIH_of_thmPitch`): all large primes of the mate at once,
one diagram `K` of span `p + w`.  The single named input is `ih`, `thm:pitch` at every area below
that of the source. -/
theorem lem_windows_of_thmPitch {r₁ r₂ p w : ℕ} {P₁ : Profile (r₁ + 1)} {P₂ : Profile (r₂ + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : IsProperLegalOfPitch χ p) {v : ℤ × ℤ}
    (hF : P₁.cells = translate v χ.parent) (hwid : χ.ω.width = w)
    (ih : ∀ m < P₁.cells.card, Ribbon.ThmPitchAt m) :
    ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + w ∧
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        ∃ S : Setting p w (B - A) (compProfile h0).schur P₁ P₂,
          (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell k)) ∧
          (∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) ∧
          ∀ k, 1 ≤ k → k ≤ S.O₂.r →
            (span (S.cellOf k) = p + w → ∃ u, S.cellOf k = translate u K) ∧
            ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p → χ'.ω.width = w →
              χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K := by
  have hr : r₁ = r₂ := by
    have := Probes.profile_index_eq P₁ P₂ hS
    omega
  subst hr
  have hch : χ.IsChartOf P₁.cells := ⟨v, hF⟩
  obtain ⟨-, -, hM, hp, hw⟩ := hχ.span_data hch
  rw [hwid] at hw
  exact lem_windows_chart_source hS hχ.1 hch hχ.2 hwid hp hM hw rfl
    (fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS hχ hF hwid h0 hl ih S k hk1 hk2 hsp)

/-- **`CoveredHeadAtP` at the heads of a large component of span `l p + w`, `2 ≤ l`, of any Schur
mate of a chart source** (tex l. 539-541, first paragraph of `lem:windows`).  No induction
hypothesis enters: the window agreement of `lem:windows` and the chart of the source component
(`exists_proper_composite_comp'`) do not use it.  The covered area is that of the source. -/
theorem coveredHeadAtP_of_chart {r p w : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : IsProperLegalOfPitch χ p) {v : ℤ × ℤ}
    (hF : P₁.cells = translate v χ.parent) (hwid : χ.ω.width = w) {A B : ℕ}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A) {l : ℕ} (hl : 2 ≤ l)
    (hst : B - A = l * p + w) :
    ∃ a : ℕ, A = a * p ∧ ∀ j, a ≤ j → j ≤ a + l →
      CoveredHeadAtP P₁.cells.card χ.ω.E P₂.cells p w j := by
  have hch : χ.IsChartOf P₁.cells := ⟨v, hF⟩
  obtain ⟨hspP₁, -, hM, hp, hw⟩ := hχ.span_data hch
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hχ.2]; rfl
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hLH := Domino.chart_largeHeights hχ hF
  rw [hwid] at hLH
  have hPF : ∃ v', χ.ω.compose χ.D = translate v' P₁.cells := ⟨-v, eq_translate_symm hF⟩
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  rw [hwid] at hw
  obtain ⟨S, ⟨i, hi, hiA⟩, -⟩ := setting_of_component_of_largeHeights (ω := χ.ω) hωL hωp hwid hp
    hD rfl hPF hLH hS hP h0 hlarge
  have hspP : Prof.span P₁ = span χ.D * p + w := by
    have := hspP₁
    rw [Prof.span_cells (P := P₁), hwid] at this
    exact this
  have hW : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
    Probes.windows_of_chart_source S hχ.1 hch hχ.2 hwid hp hM hw (by omega)
      (by rw [Prof.span_cells (P := P₁)]; exact hspP) (by rw [hwid]; exact hLH)
      (by omega : 1 ≤ l) (by rw [hwid]; exact hst)
  have hk : 0 < S.O₁.r := S.O₁.r_pos
  have hc₁ := S.O₁.flags.comp 0 hk
  have he₁ := S.O₁.e_eq 0 hk
  obtain ⟨-, -, hgrid, -⟩ := posComp_grid_of_largeHeights hPF hLH hc₁
    (by rw [he₁]; omega)
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, S.O₁.a (0 + 1) = a₁ * p :=
    ⟨S.O₁.a (0 + 1) / p, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hgrid)).symm⟩
  obtain ⟨a, ha, hcov⟩ := coveredHeadAtP_of_setting S (ω := χ.ω) (A := χ.D) hωL hχ.2 hp hD
    hχ.1 hF hl hst hwid hW hi hk ha₁
  refine ⟨a, by rw [← ha, hiA], fun j h1 h2 => ?_⟩
  have := hcov j h1 h2
  have hpc : (Chart.mk χ.D χ.ω).parent.card = P₁.cells.card := by rw [hF, card_translate]
  rwa [hpc] at this

/-- **`CoveredHeadAtP` at the heads of a cell component** (span `p + w`, `l = 1`) of any Schur mate
of a chart source (tex l. 539-541 with `prop:admission`).  The named input `hT` is the support
inclusion of the admission test for the component: `TerminalInInitial p w` of the component, i.e.
the legal mark on `K` (tex l. 548, 722), which is not derived here.  The Schur equality
`cellSchur Y = cellSchur E`, the window agreement and the head supports are proved. -/
theorem coveredHeadAtP_of_chart_one {r p w : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : IsProperLegalOfPitch χ p) {v : ℤ × ℤ}
    (hF : P₁.cells = translate v χ.parent) (hwid : χ.ω.width = w) {A B : ℕ}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A)
    (hst : B - A = 1 * p + w) (hT : Cell.TerminalInInitial p w (compProfile h0).cells) :
    ∃ a : ℕ, A = a * p ∧ ∀ j, a ≤ j → j ≤ a + 1 →
      CoveredHeadAtP P₁.cells.card χ.ω.E P₂.cells p w j := by
  have hch : χ.IsChartOf P₁.cells := ⟨v, hF⟩
  obtain ⟨hspP₁, -, hM, hp, hw⟩ := hχ.span_data hch
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hχ.2]; rfl
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hLH := Domino.chart_largeHeights hχ hF
  rw [hwid] at hLH
  have hPF : ∃ v', χ.ω.compose χ.D = translate v' P₁.cells := ⟨-v, eq_translate_symm hF⟩
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  rw [hwid] at hw
  obtain ⟨S, ⟨i, hi, hiA⟩, -⟩ := setting_of_component_of_largeHeights (ω := χ.ω) hωL hωp hwid hp
    hD rfl hPF hLH hS hP h0 hlarge
  have hspP : Prof.span P₁ = span χ.D * p + w := by
    have := hspP₁
    rw [Prof.span_cells (P := P₁), hwid] at this
    exact this
  have hW : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
    Probes.windows_of_chart_source S hχ.1 hch hχ.2 hwid hp hM hw (by omega)
      (by rw [Prof.span_cells (P := P₁)]; exact hspP) (by rw [hwid]; exact hLH)
      (le_refl 1) (by rw [hwid]; exact hst)
  obtain ⟨a, ha, he, hcomp, -⟩ := S.mateWindowWords_of_windows hW (by omega) hi
  have hc := S.O₂.flags.comp i hi
  have he' := S.O₂.e_eq i hi
  have hcell : S.cellOf (i + 1) = (compProfile hc).cells := by
    simp only [Setting.cellOf, hi, dite_true]
  have hcong : (compProfile hc).cells = (compProfile hcomp).cells :=
    compProfile_cells_congr hc ha rfl hcomp
  have hcongA : (compProfile hc).cells = (compProfile h0).cells :=
    compProfile_cells_congr hc hiA (by omega) h0
  have hWA : WindowsAgree p (compProfile hc).cells P₂.cells := by
    have := hW (i + 1) (by omega)
    rwa [hcell] at this
  have hschur : cellSchur (compProfile hc).cells = cellSchur χ.ω.E := by
    have hsB : B - A = p + w := by omega
    have key : ∀ s, s = p + w → ∀ (S' : Setting p w s (compProfile h0).schur P₁ P₂)
        (hi' : i < S'.O₂.r), cellSchur (compProfile (S'.O₂.flags.comp i hi')).cells =
          cellSchur χ.ω.E := by
      intro s hs S' hi'
      subst hs
      exact cellSchur_mate_comp_eq_E S' hωL hχ.2 hwid hp hD rfl hF hLH hi'
    exact key (B - A) hsB S hi
  have hb : S.O₂.e i - a * p = 1 * p + w := by omega
  refine ⟨a, by rw [← ha, hiA], fun j haj hjl => ?_⟩
  have hpc : χ.parent.card = P₁.cells.card := by rw [hF, card_translate]
  rw [← hpc]
  refine ⟨(compProfile hc).cells, a, 1, haj, hjl, le_rfl, isConnectedSkew_compProfile _, ?_,
    hWA, ?_, Or.inl ⟨rfl, ?_, hschur⟩⟩
  · rw [Prof.span_cells]; exact (span_compProfile hc).trans (by omega)
  · rw [hcong]
    exact headSupp_covered_eq P₂ hcomp hb haj hjl
  · exact ySandwich_of_admission (by rw [hcongA]; exact hT)

end SkewRestorationClock.Windows
