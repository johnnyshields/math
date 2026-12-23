-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/Assemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/Assemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/Assemble.lean (dependency closure of the cell admission)
import SkewGluing.CommonFactorGraph
import SkewRibbonPeriod.Reduction.Reduction
import SkewRibbonPeriod.Response.Producers.OrdBitsChart
import SkewRibbonPeriod.Response.Producers.MixBitsChart
import SkewRibbonPeriod.Response.Producers.TemplateD
import SkewRibbonPeriod.Response.Producers.CoreInputs
import SkewRibbonPeriod.Response.Producers.Confinement
import SkewRibbonPeriod.Response.Producers.Connectedness
import SkewRibbonPeriod.Response.Producers.CapDecomp

/-!
# The cap template of an actual comparison

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, the complete weak return frames, `eq:ordinary-references`,
`eq:vacancy-template`, `lem:phase-confinement`) and the cap connectedness feeding
`eq:cap-height-positive`.

For the larger-period chart `χ` of a comparison in the hard domain, in case (a) or (d), with the
periodic-height property `𝒫(g, c)` of its parent (`prop:whole-structure`; `HasP`, equivalently
`𝒯(g, c)` on the zero-free core by `hasT_coreDiagram_iff`), `capTemplate_of_comparison` produces
the `CapTemplate` whose upper cap lists are `(U_cap, C₊)` and lower cap lists `(I₋, V_cap)` of the
parent, with `Active`, and with both cap heights at least one on `[0, c)`.  The upper reference
frame is the window at `N - p - c` and the lower one the window at `p`; under `𝒫(g, c)` they share
their strict core and may differ in their common betas (`eq:vacancy-template`).  `𝒯(g, c)` on the
parent itself is not assumed: with a hard-domain comparison it is contradictory
(`false_of_hasT_parent`).

**Differs from the paper's route.**  Cases (b) and (c) are obtained from (a) and (d) by whole
antitransposition of the comparison, as in the paper, and are not treated here.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing SkewGluing.MarkedInner SkewRibbonPeriod

/-- The connectedness and range facts of a template whose cap lists are those of `S`. -/
theorem cap_extras {S : Diagram} (hS : IsConnectedSkew S) {T : CapTemplate} {c : ℤ}
    (hrows : T.capRows = Ucap S c) (hcols : T.capCols = Cplus S c)
    (lrows : T.lowCapRows = Iminus S c) (lcols : T.lowCapCols = Vcap S c) (hc1 : 1 ≤ c)
    (hcN : c < span S)
    (hsing : height S (minContent S + ((span S : ℤ) - c - 1)) = 1) :
    (∀ u, 0 ≤ u → u < c → 1 ≤ T.upperHeight u) ∧ (∀ u, 0 ≤ u → u < c → 1 ≤ T.lowerHeight u) ∧
      c ∈ T.capRows ∧ ∀ y ∈ T.capCols, y < c := by
  refine ⟨fun u hu0 huc => ?_, fun u hu0 huc => ?_, ?_, fun y hy => ?_⟩
  · rw [upperHeight_eq_height hS hrows hcols hc1 hcN hsing hu0 huc]
    exact height_pos_of_mem hS (by omega) (by omega)
  · rw [lowerHeight_eq_height hS lrows lcols hcN hu0 huc]
    exact height_pos_of_mem hS (by omega) (by omega)
  · rw [hrows]; exact Finset.mem_insert_self _ _
  · rw [hcols] at hy
    exact (Cplus_range (by omega) hy).2

/-- **The producers of the cap template, for a chart.**  For a proper legal chart `χ` with a
nonempty mark in case (a) or (d) on a line outer, of period `p = A g`, whose parent has the
periodic-height property `𝒫(g, c)` with `c = r` and span `L g + r`, there is a `CapTemplate` whose
upper cap lists `(U_cap, C₊)` and lower cap lists `(I₋, V_cap)` are those of the parent, with
`Active`, both cap heights at least one on `[0, c)`, `c ∈ U_cap` and every column of `C₊` below
`c`. -/
theorem capTemplate_of_chart {χ : Chart} {A g L r : ℕ} (hχ : χ.IsProperLegal)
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
      T.lowRefCols = lowColsOf χ.parent ((A * g : ℕ) : ℤ) r := by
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
      obtain ⟨T, hact, hc, -, h1, h2, h3, h4, f1, f2, f3, f4⟩ :=
        hB.template_row hr1 hcw rfl rfl win.1 win.2 hcardR hc2' hc1'
      obtain ⟨e1, e2, e3, e4⟩ := cap_extras hSc h1 h2 h3 h4 hr1 hcN hsing
      exact ⟨T, hact, hc, h1, h2, h3, h4, e1, e2, e3, e4, f1, f2, f3, f4⟩
    · have hB := ordBits_of_chart hnl hDc hca hph hM (ea := 1) (eb := 1) (Or.inr ⟨hcol, rfl, rfl⟩)
      rw [hpZ] at hB
      obtain ⟨hc1', hc2'⟩ := hB.confine_col hT hp' rfl rfl
      obtain ⟨T, hact, hc, -, h1, h2, h3, h4, f1, f2, f3, f4⟩ :=
        hB.template_col hr1 hcw rfl rfl win.1 win.2 hcardR hc2' hc1'
      obtain ⟨e1, e2, e3, e4⟩ := cap_extras hSc h1 h2 h3 h4 hr1 hcN hsing
      exact ⟨T, hact, hc, h1, h2, h3, h4, e1, e2, e3, e4, f1, f2, f3, f4⟩
  · rcases hline with hrow | hcol
    · have hB := mixBits_of_chart hnl hDc hcd hph hM (e := 0) (Or.inl ⟨hrow, rfl⟩)
      rw [hpZ] at hB
      obtain ⟨hc0, hc1⟩ := hB.confine hT hp' hr1
      obtain ⟨T, hact, hc, -, -, -, h1, h2, h3, h4, f1, f2, f3, f4⟩ :=
        hB.template (σ := s - ((χ.ω.widthZ) - r)) (τ := t) hr1 hcw
          (fun _ => rfl) (fun h => by omega) (fun _ => rfl) (fun h => by omega) win.1 win.2 hcardR
          (fun h => (hc0 h).2) (fun h => (hc0 h).1) (fun h => by omega) (fun h => by omega)
      obtain ⟨e1, e2, e3, e4⟩ := cap_extras hSc h1 h2 h3 h4 hr1 hcN hsing
      exact ⟨T, hact, hc, h1, h2, h3, h4, e1, e2, e3, e4, f1, f2, f3, f4⟩
    · have hB := mixBits_of_chart hnl hDc hcd hph hM (e := 1) (Or.inr ⟨hcol, rfl⟩)
      rw [hpZ] at hB
      obtain ⟨hc0, hc1⟩ := hB.confine hT hp' hr1
      obtain ⟨T, hact, hc, -, -, -, h1, h2, h3, h4, f1, f2, f3, f4⟩ :=
        hB.template (σ := t - ((χ.ω.widthZ) - r)) (τ := s) hr1 hcw
          (fun h => by omega) (fun _ => rfl) (fun h => by omega) (fun _ => rfl) win.1 win.2 hcardR
          (fun h => by omega) (fun h => by omega) (fun h => (hc1 h).1) (fun h => (hc1 h).2)
      obtain ⟨e1, e2, e3, e4⟩ := cap_extras hSc h1 h2 h3 h4 hr1 hcN hsing
      exact ⟨T, hact, hc, h1, h2, h3, h4, e1, e2, e3, e4, f1, f2, f3, f4⟩

/-- **The producers of the cap template, for an actual comparison.**  The larger-period chart `χ`
of a comparison in the hard domain, in case (a) or (d), with `p = A g` and `span F = L g + r`. -/
theorem capTemplate_of_comparison {n : ℕ} {F H : Diagram} {χ χ' : Chart}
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
      T.lowRefCols = lowColsOf χ.parent ((A * g : ℕ) : ℤ) r := by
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
  exact capTemplate_of_chart c.minF.1 hW hcase hline hper hA hspanS hr0 hrg hT

/-- **Cases (b) and (c), by whole antitransposition.**  For a chart in case (b) or (c) the
antitranspose `χ.ω.anti ∘ χ.D` of its parent is the parent of the chart `⟨χ.D, χ.ω.anti⟩` in case
(a) or (d) with the same outer, and the template is that of the antitransposed parent. -/
theorem capTemplate_of_chart_anti {χ : Chart} {A g L r : ℕ} (hχ : χ.IsProperLegal)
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
      T.lowRefCols = lowColsOf (antitranspose χ.parent) ((A * g : ℕ) : ℤ) r := by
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
  have := capTemplate_of_chart (χ := χ') hχ' hW' hcase' hline hper' hA hspan' hr0 hrg hT'
  rw [hpar] at this
  exact this

/-- **The cap pairs split into a disjoint core and their common part**, for a diagram with the
periodic-height property `𝒫(g, c)` and at least one full period.  Upper: `U_cap = {c} ∪ (I_c ∪ Z_c)`,
`C₊ = C_c ∪ Z_c`, with every member of `I_c ∪ Z_c` and `C_c ∪ Z_c` in `[0, c)`, the three parts
disjoint and `#I_c = #C_c`.  Lower: `V_cap = {0} ∪ (C_l ∪ Z_l)`, `I₋ = I_l ∪ Z_l`, members in
`[1, c]`, and `#I_l = #C_l`. -/
theorem cap_decomp_of_hasP {S : Diagram} {g r : ℕ} (hT : HasP S g r) (hr0 : 0 < r)
    (hL : 1 ≤ span S / g) :
    Ucap S r = insert (r : ℤ) (capIc S r ∪ capZc S r) ∧ Cplus S r = capCc S r ∪ capZc S r ∧
      (r : ℤ) ∉ capIc S r ∪ capZc S r ∧
      (∀ x ∈ capIc S r ∪ capZc S r, 0 ≤ x ∧ x < (r : ℤ)) ∧
      (∀ x ∈ capCc S r ∪ capZc S r, 0 ≤ x ∧ x < (r : ℤ)) ∧
      Disjoint (capIc S r) (capZc S r) ∧ Disjoint (capCc S r) (capZc S r) ∧
      Disjoint (capIc S r) (capCc S r) ∧ (capIc S r).card = (capCc S r).card ∧
      Vcap S r = insert 0 (capCl S r ∪ capZl S r) ∧ Iminus S r = capIl S r ∪ capZl S r ∧
      (∀ x ∈ capIl S r ∪ capZl S r, 1 ≤ x ∧ x ≤ (r : ℤ)) ∧
      (∀ x ∈ capCl S r ∪ capZl S r, 1 ≤ x ∧ x ≤ (r : ℤ)) ∧
      Disjoint (capIl S r) (capZl S r) ∧ Disjoint (capCl S r) (capZl S r) ∧
      Disjoint (capIl S r) (capCl S r) ∧ (capIl S r).card = (capCl S r).card := by
  have hspan := hasP_span hT
  have hS := hT.1
  have hg : 0 < g := by have := hT.2.1; omega
  obtain ⟨L, hLe⟩ : ∃ L : ℕ, span S / g = L := ⟨_, rfl⟩
  rw [hLe] at hspan hL
  have hLg : 0 < L * g := Nat.mul_pos (by omega) hg
  have hcN : (r : ℤ) < span S := by
    have : r < span S := by
      have h2 : span S = L * g + r := by exact_mod_cast hspan
      omega
    exact_mod_cast this
  have hr1 : (1 : ℤ) ≤ r := by omega
  have hsingU : height S (minContent S + ((span S : ℤ) - r - 1)) = 1 := by
    have s2 := (hT.2.2.2.2 (L - 1) (by rw [hLe]; omega)).2
    have e : ((((L - 1) + 1) * g - 1 : ℕ) : ℤ) = (span S : ℤ) - r - 1 := by
      have : 1 ≤ (L - 1 + 1) * g := by nlinarith
      push_cast [Nat.cast_sub this, Nat.cast_sub hL]
      rw [hspan]; push_cast; ring
    rw [e] at s2
    unfold IsSingletonAt height at *
    omega
  have hsingL : height S (minContent S + (r : ℤ)) = 1 := by
    have s1 := (hT.2.2.2.2 0 (by rw [hLe]; omega)).1
    have e : (((r + 0 * g : ℕ)) : ℤ) = (r : ℤ) := by push_cast; ring
    rw [e] at s1
    unfold IsSingletonAt height at *
    omega
  have hcle : (r : ℤ) ≤ span S := hcN.le
  exact ⟨Ucap_eq_insert hcle, Cplus_eq_union, c_notMem_cap hcle, fun x hx => capZc_range hcle hx,
    fun x hx => capZc_range' hcle hx, capIc_disjoint_Zc, capCc_disjoint_Zc, capIc_disjoint_Cc,
    capIc_card_eq hS hr1 hcN hsingU, Vcap_eq_insert, Iminus_eq_union,
    fun x hx => capZl_range hx, fun x hx => capZl_range' hx, capIl_disjoint_Zl,
    capCl_disjoint_Zl, capIl_disjoint_Cl, capIl_card_eq hS hr1 hcN hsingL⟩

end SkewRibbonPeriod.Response
