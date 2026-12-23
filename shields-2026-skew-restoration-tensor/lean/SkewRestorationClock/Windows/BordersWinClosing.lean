/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinClosing.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinCellSchur
import SkewRestorationClock.Windows.BordersWinSettingLH
import SkewRestorationClock.Windows.BordersWinClause3
import SkewRestorationClock.Probes.ParentCutsGeneric
import SkewRestorationClock.Probes.LargeHeightsHead
import SkewRestorationClock.Probes.ParentCutsRows

/-!
# `lem:windows` for a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, tex l. 539-541).

`windowsAgree_composite_inner`: a diagram that is a translate of `ω ∘ D` (width `w`, period `p`,
`ω` legal) agrees in its first and last `p`-diagonal windows with the inner `E` of the mark
(`compose_first_window`, `compose_last_window`).

`lem_windows_prime`: `lem:windows` for one large prime (same profile index); `lem_windows_prime_rows`:
the same for profiles of arbitrary indices (`Probes.profile_index_eq`); `lem_windows_chart_source`:
all large primes at once, with one `K`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip

variable {ω : MarkedInner} {p : ℕ}

/-- **The first and last `p`-diagonal windows of a composite are those of the inner.** -/
theorem windowsAgree_composite_inner {D Y : Diagram} {u : ℤ × ℤ} (hω : ω.IsLegal)
    (hD : IsConnectedSkew D) (hp : ω.period = p) (hY : Y = translate u (ω.compose D)) :
    WindowsAgree p Y ω.E := by
  have hC := MarkedInner.IsLegal.isConnectedSkew_compose hω hD
  have hne : (ω.compose D).Nonempty := hC.2.1
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspE : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
  have hsp := span_eq_of_isConnectedSkew hE
  have e1 : firstWindow p (ω.compose D) = (ω.compose D).filter fun x =>
      content x ≤ minContent ω.E + minContent D * ω.period + ω.period - 1 := by
    unfold firstWindow
    rw [MarkedInner.IsLegal.minContent_compose hω hD]
    exact Finset.filter_congr fun x _ => by omega
  have f1 : lastWindowP p (ω.compose D) = (ω.compose D).filter fun x =>
      minContent ω.E + maxContent D * ω.period + ω.width ≤ content x := by
    unfold lastWindowP
    rw [MarkedInner.IsLegal.maxContent_compose hω hD]
    exact Finset.filter_congr fun x _ => by omega
  have e2 : firstWindow p ω.E = ω.E.filter fun y => content y ≤ minContent ω.E + ω.period - 1 := by
    unfold firstWindow; exact Finset.filter_congr fun x _ => by omega
  have f2 : lastWindowP p ω.E = ω.E.filter fun y => minContent ω.E + ω.width ≤ content y := by
    unfold lastWindowP; exact Finset.filter_congr fun x _ => by omega
  refine ⟨⟨u + ω.origin D (sw D), ?_⟩, ⟨u + ω.origin D (ne D), ?_⟩⟩
  · rw [hY, firstWindow_translate hne, e1, MarkedInner.IsLegal.compose_first_window hω hD, e2,
      translate_translate_eq]
  · rw [hY, lastWindowP_translate hne, f1, MarkedInner.IsLegal.compose_last_window hω hD, f2,
      translate_translate_eq]

/-- **`lem:windows` for one large prime of a chart source** (tex l. 539-541).

Hypotheses: `P₁` is the profile of the source `F = ω ∘ D`, the parent of a proper legal chart `χ`
of pitch `p` and width `w` over a connected outer of span `M ≥ 2`; `P₂` is the profile of a mate `H`
(equal skew Schur functions; the same number of rows, which follows from the Schur equality,
`numRows_eq_of_cellSchur_eq`); `[A, B]` is a large positive component (`p ≤ B - A`) of the mate;
`hIH` is the induction hypothesis for the noncell components (each matched component of span above
`p + w` has a chart of pitch `p` and width `w`: `thm:pitch` below the area of the source, with
`prop:two-slots`).

Conclusions, for the `Setting` of the prime of the component (its occurrences in the mate and the
source):
* clause 1: every large interval opens on the pitch grid and closes at phase `w`
  (`OpensOnGridClosesAtPhase`);
* clause 2: its first and last `p`-diagonal windows agree with those of `H` (`WindowsAgree`);
* clause 3: there is one connected diagram `K` of span `p + w` such that every cell component of the
  `Setting` (span `p + w`) and the inner `E` of every chart of pitch `p` and width `w` of a
  noncell component is a translate of `K`.

Inputs: `hIH` (the induction hypothesis, with `prop:two-slots`, for the noncell components) and the
data of the chart source.  The statement of tex l. 235-236 (the span of a large prime is
`l p + w`, its start on the grid) is not an input: it is `LargeHeights` of the composite source
(`Strip.largeHeights_compose`, proved for every legal mark over a connected outer), used through
`setting_of_component_of_largeHeights` (`hsw`, `hsrc`) and `Probes.windows_of_chart_source`
(`ParentCuts`, `SourceEnds`).  Nothing is assumed of the mate beyond the Schur equality; the case
`w = 0` is covered (the windows are the whole inner; `eq_translate_of_windowsAgree` needs only
`w < p`).  Not part of this statement: a legal mark with inner `K` (the paper's remark after the
lemma, and the width-zero edge convention at tex l. 722), which `thm:pitch` uses and which is not a
clause of the lemma. -/
theorem lem_windows_prime {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w < p) (hspD : span χ.D = M) {A B : ℕ}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A)
    (hIH : ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k)) :
    ∃ S : Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell k)) ∧
      (∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) ∧
      ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + w ∧ WindowsAgree p K P₂.cells ∧
        ∀ k, 1 ≤ k → k ≤ S.O₂.r →
        (span (S.cellOf k) = p + w → ∃ u, S.cellOf k = translate u K) ∧
        ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p → χ'.ω.width = w →
          χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K := by
  have hch' := hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨u, hu⟩ := hch
  have hPF : ∃ v, χ.ω.compose χ.D = translate v P₁.cells := ⟨-u, eq_translate_symm hu⟩
  have hspP : Prof.span P₁ = span χ.D * p + χ.ω.width :=
    span_profile_composite P₁ hω hωp hD hu
  rw [hspD, hwid] at hspP
  obtain ⟨s', t', hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s' to ℕ using hs0
  lift t' to ℕ using ht0
  have hLH0 := Strip.largeHeights_compose hω hωp hp hph hD
  have hspan : span (χ.ω.compose χ.D) = Prof.span P₁ := by
    have := Strip.span_compose_nat hω hωp hD
    rw [hspP, hspD, hwid] at *
    omega
  rw [hspan, hwid] at hLH0
  have hLH : LargeHeights (χ.ω.compose χ.D) p w (Prof.span P₁) := hLH0
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  obtain ⟨S, -, -⟩ := setting_of_component_of_largeHeights (ω := χ.ω) hω hωp hwid hp hD hspD hPF
    hLH hS hP h0 hlarge
  -- the shape of the span of the prime
  obtain ⟨t, ht1, hst⟩ : ∃ t, 1 ≤ t ∧ B - A = t * p + w := by
    obtain ⟨c, hc⟩ := hsw_of_largeHeights hPF hLH hP h0 hlarge
    have h1 : (p : ℤ) ≤ ((B - A : ℕ) : ℤ) := by exact_mod_cast hlarge
    have hc1 : 1 ≤ c := by
      by_contra hlt
      have : c ≤ 0 := by omega
      have h2 : (0 : ℤ) ≤ p := by positivity
      have : (w : ℤ) < p := by exact_mod_cast hw
      nlinarith
    refine ⟨c.toNat, by omega, ?_⟩
    have hct : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have : ((B - A : ℕ) : ℤ) = ((c.toNat * p + w : ℕ) : ℤ) := by
      push_cast; rw [hct]; linarith
    exact_mod_cast this
  refine ⟨S, S.opensOnGridClosesAtPhase S.matchingC (by omega), ?_⟩
  have hW : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
    Probes.windows_of_chart_source S hχ hch' hper hwid hp hM hw (by omega)
      (by rw [Prof.span_cells (P := P₁)]; exact hspP) (by rw [hwid]; exact hLH) ht1
      (by rw [hwid]; exact hst)
  refine ⟨hW, ?_⟩
  have hr : 0 < S.O₂.r := S.O₂.r_pos
  have hcell : ∀ k, 1 ≤ k → k ≤ S.O₂.r →
      IsConnectedSkew (S.cellOf k) ∧ span (S.cellOf k) = B - A := by
    intro k hk1 hk2
    refine ⟨?_, ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have hi : i < S.O₂.r := by omega
      have : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
        simp only [Setting.cellOf, hi, dite_true]
      rw [this]; exact isConnectedSkew_compProfile _
    · rw [S.span_cellOf k hk2]; simp only [show k ≠ 0 by omega, ite_false]
  -- the inner of a chart of a component agrees with `H`
  have hinner : ∀ k, 1 ≤ k → k ≤ S.O₂.r → ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p →
      χ'.ω.width = w → χ'.IsChartOf (S.cellOf k) →
      IsConnectedSkew χ'.ω.E ∧ span χ'.ω.E = p + w ∧ WindowsAgree p χ'.ω.E P₂.cells := by
    intro k hk1 hk2 χ' hχ' hp' hw' hch2
    obtain ⟨t₂, ht₂⟩ := hch2
    have hω' : χ'.ω.IsLegal := hχ'.2.2.2
    have hωp' : χ'.ω.period = (p : ℤ) := by rw [← hp']; rfl
    have hspE : (span χ'.ω.E : ℤ) = χ'.ω.period + χ'.ω.width := hω'.1.span_eq
    refine ⟨hω'.1.1, ?_, ?_⟩
    · rw [hωp', hw'] at hspE; exact_mod_cast hspE
    · have hag := windowsAgree_composite_inner (p := p) hω' hχ'.1 hωp' ht₂
      exact hag.symm.trans (hW k hk2)
  have hex : ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + w ∧ WindowsAgree p K P₂.cells := by
    by_cases hs : B - A = p + w
    · exact ⟨S.cellOf 1, (hcell 1 le_rfl hr).1, by rw [(hcell 1 le_rfl hr).2, hs],
        hW 1 hr⟩
    · have hgt : p + w < span (S.cellOf 1) := by
        rw [(hcell 1 le_rfl hr).2]
        have : 2 ≤ t := by
          by_contra hlt
          have : t = 1 := by omega
          subst this
          apply hs; omega
        have := Nat.mul_le_mul_right p this
        omega
      obtain ⟨χ', h1, h2, h3, h4⟩ := hIH S 1 le_rfl hr hgt
      obtain ⟨a1, a2, a3⟩ := hinner 1 le_rfl hr χ' h1 h2 h3 h4
      exact ⟨χ'.ω.E, a1, a2, a3⟩
  obtain ⟨K, hK, hKs, hKa⟩ := hex
  refine ⟨K, hK, hKs, hKa, fun k hk1 hk2 => ⟨fun hsp => ?_, fun χ' h1 h2 h3 h4 => ?_⟩⟩
  · exact eq_translate_of_windowsAgree hK (hcell k hk1 hk2).1 (by omega : w < p) hKs hsp hKa
      (hW k hk2)
  · obtain ⟨a1, a2, a3⟩ := hinner k hk1 hk2 χ' h1 h2 h3 h4
    exact eq_translate_of_windowsAgree hK a1 (by omega : w < p) hKs a2 hKa a3

/-- **`lem_windows_prime` for profiles of arbitrary indices**: equal Schur functions force equal
indices (`Probes.profile_index_eq`). -/
theorem lem_windows_prime_rows {r₁ r₂ p w M : ℕ} {P₁ : Profile (r₁ + 1)} {P₂ : Profile (r₂ + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w < p) (hspD : span χ.D = M) {A B : ℕ}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A)
    (hIH : ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k)) :
    ∃ S : Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell k)) ∧
      (∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) ∧
      ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + w ∧ WindowsAgree p K P₂.cells ∧
        ∀ k, 1 ≤ k → k ≤ S.O₂.r →
        (span (S.cellOf k) = p + w → ∃ u, S.cellOf k = translate u K) ∧
        ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p → χ'.ω.width = w →
          χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K := by
  have hr : r₁ = r₂ := by
    have := Probes.profile_index_eq P₁ P₂ hS
    omega
  subst hr
  exact lem_windows_prime hS hχ hch hper hwid hp hM hw hspD h0 hlarge hIH

/-- **`lem:windows` for a chart source, all large primes at once** (tex l. 539-541).

Paper: "All large intervals on \(H\) open on the pitch grid and close at phase \(w\).  Their first
and last \(p\)-diagonal windows agree in order with those of \(H\).  In particular the inners of
all the noncell charts and the cell components themselves are a single literal diagram \(K\) up to
translation."

Hypotheses: the chart source `F = ω ∘ D` (profile `P₁`, proper legal chart `χ` of pitch `p`, width
`w < p`, outer of span `M ≥ 2`), a mate `H` (profile `P₂`, equal skew Schur function; the two
profile indices are independent, equal indices follow: `Probes.profile_index_eq`).  `hIH` is
exactly the sentence at tex l. 521: "The induction hypothesis and `prop:two-slots` give the matched
component an actual chart of pitch `p`, without specifying its marked inner" (for a large
component of span above `p + w`, i.e. `l ≥ 2`; at `l = 1` the component is a realization of
`s_E`, `cellSchur_mate_comp_eq_E`).

Conclusion: one connected diagram `K` of span `p + w` such that, for every large positive
component `[A, B]` of the mate (`p ≤ B - A`, every prime of span at least `p`), the `Setting` of
its prime has (1) every large interval opening on the pitch grid and closing at phase `w`, (2)
first and last `p`-diagonal windows agreeing with those of `H`, (3) every cell component and the
inner of every chart of every noncell component a translate of `K`.  Two diagrams of span
`p + w` that agree with `H` in their windows are translates (`eq_translate_of_windowsAgree`), which
is why one `K` serves all primes.  If the mate has no large component the statement is vacuous
and `K = ω.E`. -/
theorem lem_windows_chart_source {r₁ r₂ p w M : ℕ} {P₁ : Profile (r₁ + 1)} {P₂ : Profile (r₂ + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w < p) (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k)) :
    ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + w ∧
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        ∃ S : Setting p w (B - A) (compProfile h0).schur P₁ P₂,
          (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell k)) ∧
          (∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) ∧
          ∀ k, 1 ≤ k → k ≤ S.O₂.r →
            (span (S.cellOf k) = p + w → ∃ u, S.cellOf k = translate u K) ∧
            ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p → χ'.ω.width = w →
              χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K := by
  have key : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A),
      ∃ S : Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      (∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell k)) ∧
      (∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) ∧
      ∃ K : Diagram, IsConnectedSkew K ∧ span K = p + w ∧ WindowsAgree p K P₂.cells ∧
        ∀ k, 1 ≤ k → k ≤ S.O₂.r →
        (span (S.cellOf k) = p + w → ∃ u, S.cellOf k = translate u K) ∧
        ∀ χ' : Chart, χ'.IsProperLegal → χ'.period = p → χ'.ω.width = w →
          χ'.IsChartOf (S.cellOf k) → ∃ u, χ'.ω.E = translate u K :=
    fun A B h0 hl => lem_windows_prime_rows hS hχ hch hper hwid hp hM hw hspD h0 hl
      (hIH A B h0 hl)
  by_cases hex : ∃ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A
  · obtain ⟨A₀, B₀, h₀, hl₀⟩ := hex
    obtain ⟨S₀, -, -, K, hK, hKs, hKa, -⟩ := key A₀ B₀ h₀ hl₀
    refine ⟨K, hK, hKs, fun A B h0 hl => ?_⟩
    obtain ⟨S, c1, c2, K', hK', hK's, hK'a, hK'k⟩ := key A B h0 hl
    obtain ⟨u, hu⟩ := eq_translate_of_windowsAgree hK hK' (by omega : w < p) hKs hK's hKa hK'a
    refine ⟨S, c1, c2, fun k hk1 hk2 => ⟨fun hsp => ?_, fun χ' h1 h2 h3 h4 => ?_⟩⟩
    · obtain ⟨v, hv⟩ := (hK'k k hk1 hk2).1 hsp
      exact ⟨v + u, by rw [hv, hu, translate_translate_eq]⟩
    · obtain ⟨v, hv⟩ := (hK'k k hk1 hk2).2 χ' h1 h2 h3 h4
      exact ⟨v + u, by rw [hv, hu, translate_translate_eq]⟩
  · have hω : χ.ω.IsLegal := hχ.2.2.2
    have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    refine ⟨χ.ω.E, hω.1.1, ?_, fun A B h0 hl => absurd ⟨A, B, h0, hl⟩ hex⟩
    rw [hωp, hwid] at hspE
    exact_mod_cast hspE

end SkewRestorationClock.Windows
