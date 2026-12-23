-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/LineEntryI.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/LineEntryI.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/LineEntryI.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.ColumnToRow
import SkewRibbonPeriod.Reduction.RibbonNatives
import SkewRibbonPeriod.Reduction.CoreChartCasesB

/-!
# `prop:line-entry` (i) over the core charts

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:line-entry`(i)): if `D` is a line and both original marks are positive with
distinct phases, then the original `C` is a line.

`line_entry_i` applies `fresh_descent` to the two whole cores (`CoreChartPairR.terminal`), reads
the terminal natives as row-line actions (a column axis is converted by `column_to_row`), and
applies `line_entry_i_terminal_row`.  The inputs are the core charts at distinct phases
(`CoreChartPairDistinct`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem sameFn_line_of_sameUpToAT {D D' : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (h : SameUpToAT D D') (hl : IsLine D) : IsLine D' :=
  isLine_of_sameFn hD hD' h.toFn hl

theorem line_entry_core_line {n : ℕ} {R' : Diagram → Diagram → Prop} {F H : Diagram}
    {χ χ' : Chart} (c : Comparison n F H χ χ') (d : CoreChartPairR2 SameFnUpToAT R' F H χ χ')
    (hnd1 : ¬ χ.period ∣ χ'.period) (hnd2 : ¬ χ'.period ∣ χ.period) (hD : IsLine χ.D) :
    ∃ ψ' : Chart, ψ'.IsProperLegal ∧ R' χ'.D ψ'.D ∧ IsLine ψ'.D := by
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  obtain ⟨ψ, ψ', hp, hp', hψF, hψ'H, hper, hper', hw, hw', ho, ho', hE, hE', hT⟩ :=
    d.terminal c.joint c.area hFc hHc hnd1 hnd2
  obtain ⟨g, P, Q, Ft, Ht, χt, χt', hg, hP, hQ, ht, ht', htF, htH, hPt, hQt, hax, hD1, hD1',
    hs, hFcard, hHcard, hg1⟩ := hT.stripped
  have hχD : IsConnectedSkew χ.D := c.minF.1.1
  have hχ'D : IsConnectedSkew χ'.D := c.minH.1.1
  have hψD : IsConnectedSkew ψ.D := hp.1
  have hψ'D : IsConnectedSkew ψ'.D := hp'.1
  have hD1c : IsConnectedSkew χt.D := ht.1
  have hD1c' : IsConnectedSkew χt'.D := ht'.1
  have hpos : 0 < χ.period := c.minF.1.2.2.2.period_pos
  have hpos' : 0 < χ'.period := c.minH.1.2.2.2.period_pos
  have hline_t : IsLine χt.D :=
    isLine_of_sameFn hψD hD1c hD1 (isLine_of_sameFn hχD hψD ho hD)
  -- nondividing terminal periods
  have hndt : ¬ χt'.period.toNat ∣ χt.period.toNat := by
    intro hdv
    apply hnd2
    have e1 : χt.period.toNat = P := by rw [hPt]; simp
    have e2 : χt'.period.toNat = Q := by rw [hQt]; simp
    rw [e1, e2] at hdv
    have e3 : χ.period.toNat = P * g := by
      have := congrArg Int.toNat hP
      rw [hper, Int.toNat_natCast] at this; exact this
    have e4 : χ'.period.toNat = Q * g := by
      have := congrArg Int.toNat hQ
      rw [hper', Int.toNat_natCast] at this; exact this
    exact (dvd_iff_toNat hpos' hpos).2 (by rw [e3, e4]; exact mul_dvd_mul_right hdv g)
  have hfinal : IsLine χt'.D := by
    rcases hax with ⟨hr, hr'⟩ | ⟨hc, hc'⟩
    · exact line_entry_i_terminal_row ht ht' htF htH hs hr hr' hndt hline_t
    · obtain ⟨ρ, hρ, hρP, hρper, hρrow, hρD⟩ := column_to_row ht hc
      obtain ⟨ρ', hρ', hρP', hρper', hρrow', hρD'⟩ := column_to_row ht' hc'
      have hρF : ρ.IsChartOf (antitranspose Ft) := by
        obtain ⟨t0, ht0⟩ := htF
        refine ⟨atVec t0, ?_⟩
        rw [ht0, antitranspose_translate, ← hρP]
      have hρ'H : ρ'.IsChartOf (antitranspose Ht) := by
        obtain ⟨t0, ht0⟩ := htH
        refine ⟨atVec t0, ?_⟩
        rw [ht0, antitranspose_translate, ← hρP']
      have hs2 : cellSchur (antitranspose Ft) = cellSchur (antitranspose Ht) := by
        rw [cellSchur_antitranspose, cellSchur_antitranspose, hs]
      have hρDc : IsConnectedSkew ρ.D := hρ.1
      have hρ'Dc : IsConnectedSkew ρ'.D := hρ'.1
      have hl : IsLine ρ.D := sameFn_line_of_sameUpToAT hD1c hρDc hρD hline_t
      have hnd3 : ¬ ρ'.period.toNat ∣ ρ.period.toNat := by rw [hρper, hρper']; exact hndt
      have := line_entry_i_terminal_row hρ hρ' hρF hρ'H hs2 hρrow hρrow' hnd3 hl
      exact isLine_of_sameFn hρ'Dc hD1c' (hρD'.toFn.symm') this
  exact ⟨ψ', hp', ho', isLine_of_sameFn hD1c' hψ'D hD1'.symm' hfinal⟩

theorem line_entry_i {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (d : CoreChartPairDistinct F H χ χ') (hnd1 : ¬ χ.period ∣ χ'.period)
    (hnd2 : ¬ χ'.period ∣ χ.period) (hD : IsLine χ.D) : IsLine χ'.D := by
  obtain ⟨ψ', hp', ho', hl⟩ := line_entry_core_line c d hnd1 hnd2 hD
  exact isLine_of_sameFn hp'.1 c.minH.1.1 ho'.symm' hl

/-- A connected diagram whose core is a line has empty interior. -/
theorem interior_empty_of_core_line {E : Diagram} (hE : IsConnectedSkew E)
    (h : IsLine (coreDiagram E)) : interior E = ∅ := by
  have h1 := card_eq_span_of_line h
  rw [card_coreDiagram hE, span_coreDiagram hE] at h1
  exact (interior_eq_empty_iff_card_eq_span hE.1).2 h1

/-- **`prop:line-entry` (ii).**  A line source outer with a collapsed fine mark gives a ribbon `C`. -/
theorem line_entry_ii {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (d : CoreChartPairR2 SameFnUpToAT CoreOuterCollapse F H χ χ')
    (hnd1 : ¬ χ.period ∣ χ'.period) (hnd2 : ¬ χ'.period ∣ χ.period) (hD : IsLine χ.D) :
    interior χ'.D = ∅ := by
  obtain ⟨ψ', hp', ho', hl⟩ := line_entry_core_line c d hnd1 hnd2 hD
  have hC : IsConnectedSkew χ'.D := c.minH.1.1
  have hcore : IsConnectedSkew (coreDiagram χ'.D) := coreDiagram_isConnectedSkew hC
  exact interior_empty_of_core_line hC (isLine_of_sameFn hp'.1 hcore (Or.inl ho'.symm) hl)

/-- `nondividing` periods of a comparison: `p > q` and `q ∤ p`. -/
theorem Comparison.not_dvd_int {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (hnd : ¬ c.q ∣ c.p) : ¬ χ.period ∣ χ'.period ∧ ¬ χ'.period ∣ χ.period := by
  have hp : 0 < χ.period := c.minF.1.2.2.2.period_pos
  have hq : 0 < χ'.period := c.minH.1.2.2.2.period_pos
  have hlt := c.larger
  constructor
  · intro h
    exact absurd (Int.le_of_dvd hq h) (not_le.mpr hlt)
  · intro h
    exact hnd ((dvd_iff_toNat hq hp).1 h)

/-- **`prop:line-entry` (i), for case-(a) marks.** -/
theorem lineEntry_caseA {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (hnd : ¬ c.q ∣ c.p) (hord : ¬ χ.ω.case.IsMixed) (hord' : ¬ χ'.ω.case.IsMixed)
    (hk : markKind χ.ω = .distinct) (hk' : markKind χ'.ω = .distinct) (hD : IsLine χ.D) :
    IsLine χ'.D := by
  obtain ⟨h1, h2⟩ := c.not_dvd_int hnd
  exact line_entry_i c (coreChartPair_distinct_ord c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1 hord hord'
    hk hk' c.schur) h1 h2 hD

/-- **`prop:line-entry` (ii), for case-(a) marks.** -/
theorem lineEntryII_caseA {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (hnd : ¬ c.q ∣ c.p) (hord : ¬ χ.ω.case.IsMixed) (hord' : ¬ χ'.ω.case.IsMixed)
    (hk : markKind χ.ω = .distinct) (hk' : markKind χ'.ω ≠ .distinct) (hD : IsLine χ.D) :
    interior χ'.D = ∅ := by
  obtain ⟨h1, h2⟩ := c.not_dvd_int hnd
  exact line_entry_ii c (coreChartPair_distinct_collapse_ord c.minF.1 c.minH.1 c.minF.2.1 c.minH.2.1
    hord hord' hk hk' c.schur) h1 h2 hD

end SkewRibbonPeriod
