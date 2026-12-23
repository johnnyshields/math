/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChartKids.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.TrialFromKids
import SkewRestorationClock.Strip.WordsMarkReading
import SkewRestorationClock.Strip.WordsMarkChild
import SkewRestorationClock.Windows.BordersWinClosing
import SkewRestorationClock.Domino.ChartLargeHeights

/-!
# The components of a `Setting` as composites over the mark of `K`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows` and the paragraph after it: "If a noncell occurs, its chart supplies a legal mark on
`K`.  Any other such mark reconciles at this pitch by the ordinary change of reading on its own
outer"), and the first sentence of «Calibration on the pitch grid» (all large components of the
mate have a common legally marked inner `K`).

For a `Setting` of a large prime, a legal mark `ωK` of period `p` on a diagram of span `p + w` whose
windows agree with those of the mate, and the windows of the components (`lem:windows`, second
clause) with the induction hypothesis for the noncell components:

* `cell_form`: every component is a translate of `ω'.compose D'` with `ω'` a legal mark of period
  `p` whose inner is a translate of `ωK.E` (a cell component, of span `p + w`, is the composite of
  `ωK` with a single cell);
* `hocc_of_windows`: every component is a translate of `ωK.compose D` (`markReading_legal`);
* `childSetting_of_windows`: the components are the children of the trial (`ChildSetting`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip

theorem span_singleton_diagram (c : ℤ × ℤ) : span ({c} : Diagram) = 1 := by
  unfold span contents
  simp

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

theorem cellOf_succ (S : Setting p w s f P₁ P₂) {k : ℕ} (hk : k < S.O₂.r) :
    S.cellOf (k + 1) = (compProfile (S.O₂.flags.comp k hk)).cells := by
  simp only [Setting.cellOf, hk, dite_true]

/-- **A component of a `Setting` is a composite over a legal mark whose inner is a translate of the
inner of the mark of `K`.** -/
theorem cell_form (S : Setting p w s f P₁ P₂) {ωK : MarkedInner} (hωK : ωK.IsLegal)
    (hperK : ωK.period = p) (hwp : w < p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hwin : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells)
    (hIH : ∀ k : ℕ, 1 ≤ k → k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {l : ℕ} (hl : 1 ≤ l) (hs : s = l * p + w) {k : ℕ} (hk : k < S.O₂.r) :
    ∃ (ω' : MarkedInner) (τ : ℤ × ℤ) (D' : Diagram) (v : ℤ × ℤ), ω'.IsLegal ∧
      ω'.period = ωK.period ∧ ω'.E = translate τ ωK.E ∧ ω'.width = w ∧ IsConnectedSkew D' ∧
      span D' = l ∧ S.cellOf (k + 1) = translate v (ω'.compose D') := by
  have hk1 : k + 1 ≤ S.O₂.r := hk
  have hcc : IsConnectedSkew (S.cellOf (k + 1)) := by
    rw [cellOf_succ S hk]; exact isConnectedSkew_compProfile _
  have hcsp : span (S.cellOf (k + 1)) = s := by
    rw [S.span_cellOf (k + 1) hk1]; simp
  have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
  have hwK : ωK.width = w := by
    rw [hKspan, hperK] at hspE
    exact_mod_cast (by omega : (ωK.width : ℤ) = w)
  by_cases hl1 : l = 1
  · subst hl1
    obtain ⟨u, hu⟩ := eq_translate_of_windowsAgree hωK.1.1 hcc hwp hKspan
      (by rw [hcsp, hs]; ring) hKwin (hwin (k + 1) hk1)
    refine ⟨ωK, 0, {(0, 0)}, u - ωK.origin {(0, 0)} (0, 0), hωK, rfl, ?_, hwK,
      isConnectedSkew_singleton _, span_singleton_diagram _, ?_⟩
    · rw [SkewGluing.translate_zero]
    · rw [hu, MarkedInner.compose_singleton', translate_translate_eq, sub_add_cancel]
  · have hl2 : 2 ≤ l := by omega
    have hbig : p + w < span (S.cellOf (k + 1)) := by
      rw [hcsp, hs]; nlinarith
    obtain ⟨χ', h1, h2, h3, h4⟩ := hIH (k + 1) (by omega) hk1 hbig
    obtain ⟨t₂, ht₂⟩ := h4
    have hω' : χ'.ω.IsLegal := h1.2.2.2
    have hωp' : χ'.ω.period = (p : ℤ) := by rw [← h2]; rfl
    have hspE' : (span χ'.ω.E : ℤ) = χ'.ω.period + χ'.ω.width := hω'.1.span_eq
    have hE'span : span χ'.ω.E = p + w := by
      rw [hωp', h3] at hspE'; exact_mod_cast hspE'
    have hag : WindowsAgree p χ'.ω.E P₂.cells :=
      (windowsAgree_composite_inner (p := p) hω' h1.1 hωp' ht₂).symm.trans (hwin (k + 1) hk1)
    obtain ⟨τ, hτ⟩ := eq_translate_of_windowsAgree hωK.1.1 hω'.1.1 hwp hKspan hE'span hKwin hag
    refine ⟨χ'.ω, τ, χ'.D, t₂, hω', by rw [hωp', hperK], hτ, h3, h1.1, ?_, ht₂⟩
    have := span_compose_nat hω' hωp' h1.1
    have h5 : span (S.cellOf (k + 1)) = span (χ'.ω.compose χ'.D) := by
      rw [ht₂, SkewGluing.span_translate]
      rfl
    rw [h5, this, h3] at hcsp
    rw [hs] at hcsp
    have : span χ'.D * p = l * p := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this

/-- **Every component of a `Setting` of span `t p + w` is a composite over the mark of `K`.** -/
theorem hocc_of_windows (S : Setting p w s f P₁ P₂) {ωK : MarkedInner} (hωK : ωK.IsLegal)
    (hperK : ωK.period = p) (hwp : w < p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hwin : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells)
    (hIH : ∀ k : ℕ, 1 ≤ k → k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {t N : ℕ} (ht : 1 ≤ t) (hs : s = t * p + w) (htN : t < N) :
    ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (ωK.compose D) := by
  intro k hk
  obtain ⟨ω', τ, D', v, hω', hp', hE, hw', hD', hsp, hcell⟩ :=
    cell_form S hωK hperK hwp hKspan hKwin hwin hIH ht hs hk
  obtain ⟨Di, hDi, hsDi, hc⟩ := markReading_legal hωK hω' hE hp' hD'
  refine ⟨Di, v + τ, t, hDi, hsDi.trans hsp, htN, le_rfl, ?_⟩
  rw [← cellOf_succ S hk, hcell, hc, translate_translate_eq]

/-- **Every component of a `Setting` of span `l p + w` is a child of the trial**: the child
`ChildSetting` over a legal mark whose inner is a translate of the inner of the mark of `K`. -/
theorem childSetting_of_windows (S : Setting p w s f P₁ P₂) {ωK : MarkedInner}
    (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwp : w < p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hwin : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells)
    (hIH : ∀ k : ℕ, 1 ≤ k → k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {l : ℕ} (hl : 1 ≤ l) (hs : s = l * p + w) {k a : ℕ} (hk : k < S.O₂.r)
    (ha : S.O₂.a (k + 1) = a * p) :
    ∃ (ω' : MarkedInner) (τ : ℤ × ℤ) (D' : Diagram), ω'.IsLegal ∧ ω'.period = ωK.period ∧
      ω'.E = translate τ ωK.E ∧ IsConnectedSkew D' ∧ span D' = l ∧ ChildSetting P₂ ω' p D' a := by
  obtain ⟨ω', τ, D', v, hω', hp', hE, hw', hD', hsp, hcell⟩ :=
    cell_form S hωK hperK hwp hKspan hKwin hwin hIH hl hs hk
  refine ⟨ω', τ, D', hω', hp', hE, hD', hsp, ?_⟩
  unfold ChildSetting
  rw [hw']
  exact ⟨n₁, s, f, P₁, S, k, v, hk, ha, hcell, by rw [hsp, hs]⟩

end SkewRestorationClock.Grid
