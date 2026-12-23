/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ExtensionFull.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.ChartChildren
import SkewRestorationClock.Grid.TrialFromKids
import SkewRestorationClock.Strip.WordsExtensionMate

/-!
# `lem:extension` for a chart source and any Schur mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`): "If the ratio in one read is gridded strictly before a large interval
`[a p, (a + l) p + w]`, it is gridded through that interval."

`lem_extension_chart_source`: the source is a proper legal chart `F`, the mate `H` any Schur mate,
the trial is the layout of the large positive components of `H` on their actual coarse children over
a legal mark `ωK` of the common inner `K`; the hypotheses are the induction hypothesis `hIH` of the
paper for the noncell components and `ωK`.  Both reads (`ratioP`, and `ratioM` over the half-turned
mate) satisfy `ExtendsThrough` for every large positive component.

`lem_extension_free_chart_source`: the second sentence of the lemma, across a free cut head "already
known to be one of the neutral choices through `K`": the head has the words of a composite over `ωK`
with an outer `A` of equal bits at the head and `H` is cut after it (`extendsThrough_free_mate`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino

/-- **`lem:extension` for a chart source and any Schur mate.** -/
theorem lem_extension_chart_source {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) :
    ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' M a Dk ∧
      ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
      ExtendsThrough p w (LargeComp P₂.rotate p w)
        (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span P₁ = M * p + w := by
    have h := Prof.span_cells (P := P₁)
    exact h.symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  have hwK : ωK.width = w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hKspan, hperK] at hspE
    exact_mod_cast (by omega : (ωK.width : ℤ) = w)
  have hωKp : ωK.period = (p : ℤ) := hperK
  obtain ⟨-, hcharts⟩ := chart_source_children hS hχ hch hper hwid hspD hIH hωK hperK hKspan hKwin
  have hkids := hkids_of_charts (P₂ := P₂) (w := w) hωK hperK hcharts
  obtain ⟨r', a, Dk, hlay, hchd, hchildren⟩ :=
    exists_trial_layout P₂ (ω := ωK) hp0 (by omega) hspP₂ hkids
  have hR := rowOuter_connected (M + 1) (by omega)
  have hspR := span_rowOuter (M + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (by omega)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi
  have hspP₂K : Prof.span P₂ = M * p + ωK.width := by rw [hwK]; exact hspP₂
  obtain ⟨hextp, hextm⟩ := lem_extension_of_layout (P₂ := P₂) hωK hωKp hp2 hR hlay hspR
    (by omega) hRrow hspP₂K hchd (by rw [hwK]; exact hchildren)
  rw [hwK] at hextp hextm
  exact ⟨r', a, Dk, hlay, hextp, hextm⟩

/-- **`lem:extension` across a free cut head** of the mate, for the forward ratio of any trial outer
`T`: at a free head `a` (`large a l` has `l = 0`) the mate has the words of the head of a composite
`ωK ∘ A` (a model outer `A` of span `M`), is cut at `a p + w + 1`, and the outer bits of `A` at `a`
are equal. -/
theorem lem_extension_free_chart_source {n : ℕ} {P₂ : Profile n} {ω : MarkedInner} {p : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {R T A : Diagram} {M N : ℕ}
    (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hA : IsConnectedSkew A)
    (hspR : span R = N) (hspT : span T = M) (hspA : span A = M) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (free : ℕ → ℕ → Prop)
    (hfree : ∀ a l, free a l → l = 0 ∧ 0 < a ∧ a < M ∧ a * p + ω.width < Prof.span P₂ ∧
      IsCut (Prof.properPaddedInverse P₂) (a * p + ω.width + 1) ∧
      (wordY A a = 1 ↔ wordX A a = 1) ∧
      ∀ j ≤ ω.width, wordX P₂.cells (a * p + j) = wordX (ω.compose A) (a * p + j) ∧
        wordY P₂.cells (a * p + j) = wordY (ω.compose A) (a * p + j)) :
    ExtendsThrough p ω.width free (ratioP P₂ (ω.compose T)) :=
  extendsThrough_free_mate hω hper hf hR hT hA hspR hspT hspA hMN hRrow free hfree

end SkewRestorationClock.Grid
