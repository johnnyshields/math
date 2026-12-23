-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateKind.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateKind.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateKind.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.Assemble

/-!
# The cap template of an actual comparison, with its kind

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `eq:ordinary-references`, `eq:vacancy-template`).

The producers of `Response.Producers.Assemble` (`capTemplate_of_chart`,
`capTemplate_of_comparison`, `capTemplate_of_chart_anti`) hide the kind of the template they
return.  These versions carry it: a case-(a) or case-(b) chart gives an ordinary template (row or
column kind), a case-(d) or case-(c) chart a mixed one.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing SkewGluing.MarkedInner SkewRibbonPeriod

/-- **The producers of the cap template, for a chart.**  For a proper legal chart `χ` with a
nonempty mark in case (a) or (d) on a line outer, of period `p = A g`, whose parent has the
periodic-height property `𝒫(g, c)` with `c = r` and span `L g + r`, there is a `CapTemplate` whose
upper cap lists `(U_cap, C₊)` and lower cap lists `(I₋, V_cap)` are those of the parent, with
`Active`, both cap heights at least one on `[0, c)`, `c ∈ U_cap` and every column of `C₊` below
`c`. -/
theorem capTemplate_of_chart_kind {χ : Chart} {A g L r : ℕ} (hχ : χ.IsProperLegal)
    (hW : χ.ω.W.Nonempty) (hcase : χ.ω.case = .a ∨ χ.ω.case = .d) (hline : IsLine χ.D)
    (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) (hA : 2 ≤ A)
    (hspanS : span χ.parent = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hT : HasP χ.parent g r) :
    ∃ T : CapTemplate, T.Active ∧ T.c = r ∧
      T.capRows = Ucap χ.parent r ∧ T.capCols = Cplus χ.parent r ∧
      T.lowCapRows = Iminus χ.parent r ∧ T.lowCapCols = Vcap χ.parent r ∧
      (∀ u, 0 ≤ u → u < (r : ℤ) → 1 ≤ T.upperHeight u) ∧
      (∀ u, 0 ≤ u → u < (r : ℤ) → 1 ≤ T.lowerHeight u) ∧
      (r : ℤ) ∈ T.capRows ∧ (∀ y ∈ T.capCols, y < (r : ℤ)) ∧
      T.refRows = refRowsOf χ.parent ((A * g : ℕ) : ℤ) r ∧
      T.refCols = refColsOf χ.parent ((A * g : ℕ) : ℤ) r ∧
      T.lowRefRows = lowRowsOf χ.parent ((A * g : ℕ) : ℤ) r ∧
      T.lowRefCols = lowColsOf χ.parent ((A * g : ℕ) : ℤ) r ∧
      (χ.ω.case = .a → T.kind ≠ .mixed) ∧ (χ.ω.case = .d → T.kind = .mixed) := by
  obtain ⟨hDc, hcard, -, hleg⟩ := hχ
  have hnl : χ.ω.IsLegalNonempty := ⟨hleg, hW⟩
  obtain ⟨s, t, hph⟩ := hnl.exists_phases
  have hM : 2 ≤ span χ.D := two_le_span_of_two_le_card hDc hcard
  have hperpos := hleg.period_pos
  have hpZ := hper
  have hg : 0 < g := by omega
  have hN := hnl.span_compose_eq hDc
  have hspD := span_eq_of_isConnectedSkew hDc
  have hq := hnl.width_lt_period
  have hw1 := hnl.width_pos
  have hS : span χ.parent = span (χ.ω.compose χ.D) := rfl
  have hNS : ((span (χ.ω.compose χ.D) : ℕ) : ℤ) = (span χ.D : ℤ) * ((A * g : ℕ) : ℤ) + χ.ω.widthZ := by
    rw [hN, hspD, ← hspD, hpZ]
  have hspanZ : (span (χ.ω.compose χ.D) : ℤ) = (L : ℤ) * g + r := by
    have := hspanS; rw [hS] at this; exact_mod_cast this
  -- the width is congruent to `r` modulo `g` and at least `r`
  have hcw : (r : ℤ) ≤ χ.ω.widthZ := by
    have hmod : ∃ k : ℤ, χ.ω.widthZ - r = k * g := by
      refine ⟨(L : ℤ) - (span χ.D : ℤ) * A, ?_⟩
      have : (span χ.D : ℤ) * ((A * g : ℕ) : ℤ) = ((span χ.D : ℤ) * A) * g := by push_cast; ring
      linarith
    obtain ⟨k, hk⟩ := hmod
    by_contra hlt
    have hk1 : k < 0 := by
      by_contra hk0
      have : 0 ≤ k * (g : ℤ) := mul_nonneg (by omega) (by omega)
      omega
    have : k * (g : ℤ) ≤ -g := by nlinarith
    omega
  have hL2 : 2 * A ≤ span χ.parent / g := by
    have hL : span χ.parent / g = L := by
      rw [hspanS]
      exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    rw [hL]
    have hge : 2 * ((A * g : ℕ) : ℤ) + χ.ω.widthZ ≤ (span (χ.ω.compose χ.D) : ℤ) := by
      have : 2 * ((A * g : ℕ) : ℤ) ≤ (span χ.D : ℤ) * ((A * g : ℕ) : ℤ) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)
      linarith
    have : 2 * A * g ≤ L * g := by
      have h3 : (2 * A * g : ℤ) ≤ L * g := by push_cast at hge; nlinarith
      exact_mod_cast h3
    exact Nat.le_of_mul_le_mul_right this hg
  have hLeq : span χ.parent / g = L := by
    rw [hspanS]
    exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  have hsing : height χ.parent (minContent χ.parent + ((span χ.parent : ℤ) - r - 1)) = 1 := by
    have hL1 : 1 ≤ L := by
      have := hL2; rw [hLeq] at this; omega
    have s2 := (hT.2.2.2.2 (L - 1) (by rw [hLeq]; omega)).2
    have e : ((((L - 1) + 1) * g - 1 : ℕ) : ℤ) = (span χ.parent : ℤ) - r - 1 := by
      have : 1 ≤ (L - 1 + 1) * g := by nlinarith
      push_cast [Nat.cast_sub this, Nat.cast_sub hL1]
      rw [hspanS]; push_cast; ring
    rw [e] at s2
    unfold IsSingletonAt height at *
    omega
  have hL2' : 2 * A ≤ L := by rw [hLeq] at hL2; exact hL2
  have hLg : 0 < L * g := Nat.mul_pos (by omega) hg
  have hcN : (r : ℤ) < span χ.parent := by
    have : r < span χ.parent := by omega
    exact_mod_cast this
  have win := core_windows_of_hasP hT (a := A) (by omega) hrg hL2
  have hcardR := refCard_of_hasP hT (a := A) (by omega) hrg hL2
  have hSc : IsConnectedSkew (χ.ω.compose χ.D) := hleg.isConnectedSkew_compose hDc
  have hp' : ((A * g : ℕ) : ℤ) = (A : ℤ) * g := by push_cast; ring
  have hr1 : (1 : ℤ) ≤ r := by omega
  rcases hcase with hca | hcd
  · have hmix : ¬ χ.ω.case.IsMixed := by simp [AttachCase.IsMixed, hca]
    rcases hline with hrow | hcol
    · have hB := ordBits_of_chart hnl hDc hca hph hM (ea := 0) (eb := 0) (Or.inl ⟨hrow, rfl, rfl⟩)
      rw [hpZ] at hB
      obtain ⟨hc1', hc2'⟩ := hB.confine_row hT hp' rfl rfl hr1
      obtain ⟨T, hact, hc, hk, h1, h2, h3, h4, f1, f2, f3, f4⟩ :=
        hB.template_row hr1 hcw rfl rfl win.1 win.2 hcardR hc2' hc1'
      obtain ⟨e1, e2, e3, e4⟩ := cap_extras hSc h1 h2 h3 h4 hr1 hcN hsing
      exact ⟨T, hact, hc, h1, h2, h3, h4, e1, e2, e3, e4, f1, f2, f3, f4,
        fun _ => by rw [hk]; decide, fun hd => absurd (hca.symm.trans hd) (by decide)⟩
    · have hB := ordBits_of_chart hnl hDc hca hph hM (ea := 1) (eb := 1) (Or.inr ⟨hcol, rfl, rfl⟩)
      rw [hpZ] at hB
      obtain ⟨hc1', hc2'⟩ := hB.confine_col hT hp' rfl rfl
      obtain ⟨T, hact, hc, hk, h1, h2, h3, h4, f1, f2, f3, f4⟩ :=
        hB.template_col hr1 hcw rfl rfl win.1 win.2 hcardR hc2' hc1'
      obtain ⟨e1, e2, e3, e4⟩ := cap_extras hSc h1 h2 h3 h4 hr1 hcN hsing
      exact ⟨T, hact, hc, h1, h2, h3, h4, e1, e2, e3, e4, f1, f2, f3, f4,
        fun _ => by rw [hk]; decide, fun hd => absurd (hca.symm.trans hd) (by decide)⟩
  · rcases hline with hrow | hcol
    · have hB := mixBits_of_chart hnl hDc hcd hph hM (e := 0) (Or.inl ⟨hrow, rfl⟩)
      rw [hpZ] at hB
      obtain ⟨hc0, hc1⟩ := hB.confine hT hp' hr1
      obtain ⟨T, hact, hc, hk, -, -, h1, h2, h3, h4, f1, f2, f3, f4⟩ :=
        hB.template (σ := s - ((χ.ω.widthZ) - r)) (τ := t) hr1 hcw
          (fun _ => rfl) (fun h => by omega) (fun _ => rfl) (fun h => by omega) win.1 win.2 hcardR
          (fun h => (hc0 h).2) (fun h => (hc0 h).1) (fun h => by omega) (fun h => by omega)
      obtain ⟨e1, e2, e3, e4⟩ := cap_extras hSc h1 h2 h3 h4 hr1 hcN hsing
      exact ⟨T, hact, hc, h1, h2, h3, h4, e1, e2, e3, e4, f1, f2, f3, f4,
        fun ha => absurd (hcd.symm.trans ha) (by decide), fun _ => hk⟩
    · have hB := mixBits_of_chart hnl hDc hcd hph hM (e := 1) (Or.inr ⟨hcol, rfl⟩)
      rw [hpZ] at hB
      obtain ⟨hc0, hc1⟩ := hB.confine hT hp' hr1
      obtain ⟨T, hact, hc, hk, -, -, h1, h2, h3, h4, f1, f2, f3, f4⟩ :=
        hB.template (σ := t - ((χ.ω.widthZ) - r)) (τ := s) hr1 hcw
          (fun h => by omega) (fun _ => rfl) (fun h => by omega) (fun _ => rfl) win.1 win.2 hcardR
          (fun h => by omega) (fun h => by omega) (fun h => (hc1 h).1) (fun h => (hc1 h).2)
      obtain ⟨e1, e2, e3, e4⟩ := cap_extras hSc h1 h2 h3 h4 hr1 hcN hsing
      exact ⟨T, hact, hc, h1, h2, h3, h4, e1, e2, e3, e4, f1, f2, f3, f4,
        fun ha => absurd (hcd.symm.trans ha) (by decide), fun _ => hk⟩

/-- **The producers of the cap template, for an actual comparison.**  The larger-period chart `χ`
of a comparison in the hard domain, in case (a) or (d), with `p = A g` and `span F = L g + r`. -/
theorem capTemplate_of_comparison_kind {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {A g L r : ℕ}
    (hcase : χ.ω.case = .a ∨ χ.ω.case = .d)
    (hdist : markKind χ.ω = .distinct) (hline : IsLine χ.D)
    (hp : c.p = A * g) (hA : 2 ≤ A)
    (hspan : span F = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hT : HasP χ.parent g r) :
    ∃ T : CapTemplate, T.Active ∧ T.c = r ∧
      T.capRows = Ucap χ.parent r ∧ T.capCols = Cplus χ.parent r ∧
      T.lowCapRows = Iminus χ.parent r ∧ T.lowCapCols = Vcap χ.parent r ∧
      (∀ u, 0 ≤ u → u < (r : ℤ) → 1 ≤ T.upperHeight u) ∧
      (∀ u, 0 ≤ u → u < (r : ℤ) → 1 ≤ T.lowerHeight u) ∧
      (r : ℤ) ∈ T.capRows ∧ (∀ y ∈ T.capCols, y < (r : ℤ)) ∧
      T.refRows = refRowsOf χ.parent ((A * g : ℕ) : ℤ) r ∧
      T.refCols = refColsOf χ.parent ((A * g : ℕ) : ℤ) r ∧
      T.lowRefRows = lowRowsOf χ.parent ((A * g : ℕ) : ℤ) r ∧
      T.lowRefCols = lowColsOf χ.parent ((A * g : ℕ) : ℤ) r ∧
      (χ.ω.case = .a → T.kind ≠ .mixed) ∧ (χ.ω.case = .d → T.kind = .mixed) := by
  obtain ⟨t0, hF⟩ := c.minF.2.1
  have hspanS : span χ.parent = L * g + r := by
    rw [← hspan, hF, span_translate]
  have hW : χ.ω.W.Nonempty := by
    by_contra hne
    have hW0 : χ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have : markKind χ.ω = .empty := by
      unfold markKind
      have : χ.ω.width = 0 := by simp [MarkedInner.width, span, contents, hW0]
      simp [this]
    rw [hdist] at this
    exact absurd this (by decide)
  have hperpos := c.minF.1.2.2.2.period_pos
  have hper : χ.ω.period = ((A * g : ℕ) : ℤ) := by
    have h1 : c.p = χ.period.toNat := rfl
    have h2 : χ.period = χ.ω.period := rfl
    omega
  exact capTemplate_of_chart_kind c.minF.1 hW hcase hline hper hA hspanS hr0 hrg hT

/-- **Cases (b) and (c), by whole antitransposition.**  For a chart in case (b) or (c) the
antitranspose `χ.ω.anti ∘ χ.D` of its parent is the parent of the chart `⟨χ.D, χ.ω.anti⟩` in case
(a) or (d) with the same outer, and the template is that of the antitransposed parent. -/
theorem capTemplate_of_chart_anti_kind {χ : Chart} {A g L r : ℕ} (hχ : χ.IsProperLegal)
    (hW : χ.ω.W.Nonempty) (hcase : χ.ω.case = .b ∨ χ.ω.case = .c) (hline : IsLine χ.D)
    (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) (hA : 2 ≤ A)
    (hspanS : span χ.parent = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hT : HasP χ.parent g r) :
    ∃ T : CapTemplate, T.Active ∧ T.c = r ∧
      T.capRows = Ucap (antitranspose χ.parent) r ∧ T.capCols = Cplus (antitranspose χ.parent) r ∧
      T.lowCapRows = Iminus (antitranspose χ.parent) r ∧
      T.lowCapCols = Vcap (antitranspose χ.parent) r ∧
      (∀ u, 0 ≤ u → u < (r : ℤ) → 1 ≤ T.upperHeight u) ∧
      (∀ u, 0 ≤ u → u < (r : ℤ) → 1 ≤ T.lowerHeight u) ∧
      (r : ℤ) ∈ T.capRows ∧ (∀ y ∈ T.capCols, y < (r : ℤ)) ∧
      T.refRows = refRowsOf (antitranspose χ.parent) ((A * g : ℕ) : ℤ) r ∧
      T.refCols = refColsOf (antitranspose χ.parent) ((A * g : ℕ) : ℤ) r ∧
      T.lowRefRows = lowRowsOf (antitranspose χ.parent) ((A * g : ℕ) : ℤ) r ∧
      T.lowRefCols = lowColsOf (antitranspose χ.parent) ((A * g : ℕ) : ℤ) r ∧
      (χ.ω.case = .b → T.kind ≠ .mixed) ∧ (χ.ω.case = .c → T.kind = .mixed) := by
  obtain ⟨hDc, hcard, hcardE, hleg⟩ := hχ
  let χ' : Chart := ⟨χ.D, χ.ω.anti⟩
  have hpar : χ'.parent = antitranspose χ.parent :=
    (antitranspose_compose_of_isLegal hleg hDc).symm
  have hχ' : χ'.IsProperLegal :=
    ⟨hDc, hcard, by
      show 2 ≤ (antitranspose χ.ω.E).card
      rw [card_antitranspose]; exact hcardE, isLegal_anti hleg hW⟩
  have hW' : χ'.ω.W.Nonempty := by
    show (antitranspose χ.ω.W).Nonempty
    exact hW.image _
  have hcase' : χ'.ω.case = .a ∨ χ'.ω.case = .d := by
    show χ.ω.case.anti = .a ∨ χ.ω.case.anti = .d
    rcases hcase with h | h <;> rw [h] <;> simp [AttachCase.anti]
  have hper' : χ'.ω.period = ((A * g : ℕ) : ℤ) := by
    show χ.ω.anti.period = _
    rw [period_anti]; exact hper
  have hspan' : span χ'.parent = L * g + r := by
    rw [hpar, span_antitranspose]; exact hspanS
  have hT' : HasP χ'.parent g r := by
    rw [hpar]; exact hasP_antitranspose hT
  have := capTemplate_of_chart_kind (χ := χ') hχ' hW' hcase' hline hper' hA hspan' hr0 hrg hT'
  rw [hpar] at this
  obtain ⟨T, hA', hc', h1, h2, h3, h4, hU, hL, hcap, hcols, e1, e2, e3, e4, k1, k2⟩ := this
  refine ⟨T, hA', hc', h1, h2, h3, h4, hU, hL, hcap, hcols, e1, e2, e3, e4, ?_, ?_⟩
  · intro hb
    exact k1 (by show χ.ω.case.anti = .a; rw [hb]; rfl)
  · intro hc
    exact k2 (by show χ.ω.case.anti = .d; rw [hc]; rfl)

end SkewRibbonPeriod.Response
