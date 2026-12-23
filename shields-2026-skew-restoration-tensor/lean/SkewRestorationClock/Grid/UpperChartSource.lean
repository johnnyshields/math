/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/UpperChartSource.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.PrivateReturnPaired

/-!
# The upper triangles of `lem:private-return` for a chart source and any Schur mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): the greatest-displacement trace argument of `lem:stationary` telescopes
over the single chain `I_0, …, I_{M-1}` with zero source value, "giving all upper entries without
assuming equality at the ends of any shorter run".

`source_chain_facts`: the source `F = ω ∘ D` of a chart, on the index set of the mate, has the strip
restrictions of both readings (`StripHyp`), the stationary principal blocks `stp`, `stm` and the head
starts crossing zero, from the coframe input of a long row.

`upper_chart_source`: for a chart source with a nonribbon outer and any Schur mate, under `hIH`, `hlarge`
and the legal mark `ωK` of `K`, the upper triangles of the changes of the principal blocks of both
readings of the proper board of the mate between consecutive private windows vanish
(`Probes.blockChange_paired`).  The layouts of the two readings come from the calibration
(`readingLayoutsP_of_calibration`); the end blocks agree by `lem:windows`
(`mateEndBlocks_of_nonribbon_chart`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino PowerSeries

/-- **The source board of a chart on the index set `m`**, with the strip data of both readings. -/
theorem source_chain_facts {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)} (hS : P₁.schur = P₂.schur)
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hw2 : w + 2 ≤ p) (m : ℕ)
    (hm₁ : Prof.span P₁ = m) (hm₂ : Prof.span P₂ = m) (hm0 : 0 < m) :
    ∃ (LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (CF IF : Finset (Fin (m + 1))),
      IsPaddedInverse (mulMat m jtSeries) LF CF IF ∧ 0 ∉ CF ∧ Fin.last m ∉ IF ∧
      coeff m (valueV m LF jtSeries) =
        coeff m (valueV m (hm₂ ▸ Prof.properPaddedInverse P₂) jtSeries) ∧
      StripHyp (projOp m LF jtSeries) (compN LF) p w M ∧
      StripHyp (projOp m (antiT LF) jtSeries) (compN (antiT LF)) p w M ∧
      (∀ i ≤ M - 1, blk (projOp m LF jtSeries) ((w + 1) + i * p) ((w + 1) + i * p)
        (p - w - 2 + 1) = blk (projOp m LF jtSeries) (w + 1) (w + 1) (p - w - 2 + 1)) ∧
      (∀ i ≤ M - 1, blk (projOp m (antiT LF) jtSeries) ((w + 1) + i * p) ((w + 1) + i * p)
        (p - w - 2 + 1) = blk (projOp m (antiT LF) jtSeries) (w + 1) (w + 1) (p - w - 2 + 1)) := by
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hD' : IsConnectedSkew χ.D := hχ.1
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD] at hM2
  obtain ⟨u, hu⟩ := hch
  have hcellsF : P₁.cells = translate u (χ.ω.compose χ.D) := hu
  have hcp : cellProfile (χ.ω.compose χ.D) = ⟨r + 1, P₁⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm hcellsF)
  have hR := rowOuter_connected (M + 1) (by omega)
  have hspR := span_rowOuter (M + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (by omega)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s0 to ℕ using hs0
  lift t0 to ℕ using ht0
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases (MarkedInner.isLegal_rotate hω)
  obtain ⟨⟨hs1, -, ht1, -⟩, -⟩ := MarkedInner.HasPhases.facts (MarkedInner.isLegal_rotate hω) hph'
  lift s1 to ℕ using hs1
  lift t1 to ℕ using ht1
  have hRr := isConnectedSkew_rotate hR
  have hspRr : span (rotate (rowOuter (M + 1) (by omega))) = M + 1 := by rw [span_rotate]; exact hspR
  have hcA : CoframeOf χ.ω (rowOuter (M + 1) (by omega)) χ.D p :=
    coframeOf_of_long_row hω hωp hp2 hph hR hspR hRrow
      (by rw [Domino.span_cellProfile hD', hspD]; omega) hph' hspRr
      (wordY_rotate_row hR hspR hRrow)
      (by rw [Domino.span_cellProfile (isConnectedSkew_rotate hD'), span_rotate, hspD]; omega)
  have hdata := composite_data_of_coframe (p := p) (M := M) (N := M + 1) (w := w) hω hωp hp2 hwid
    hw2 hD' hspD (by omega) hR hspR (by omega) hRrow hcA
  obtain ⟨S1, S2, st1, st2, -⟩ := hdata
  have hcast : ∀ c : (Σ n, Profile n), c = ⟨r + 1, P₁⟩ →
      (StripHyp (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
          (compN (Prof.properPaddedInverse c.2)) p w M ∧
        StripHyp (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
          (compN (antiT (Prof.properPaddedInverse c.2))) p w M ∧
        (∀ i ≤ M - 1, blk (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
            ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) =
          blk (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
            (w + 1) (w + 1) (p - w - 2 + 1)) ∧
        (∀ i ≤ M - 1, blk (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
            ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) =
          blk (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
            (w + 1) (w + 1) (p - w - 2 + 1))) →
      (StripHyp (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries)
          (compN (Prof.properPaddedInverse P₁)) p w M ∧
        StripHyp (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries)
          (compN (antiT (Prof.properPaddedInverse P₁))) p w M ∧
        (∀ i ≤ M - 1, blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries)
            ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) =
          blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries)
            (w + 1) (w + 1) (p - w - 2 + 1)) ∧
        (∀ i ≤ M - 1, blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries)
            ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) =
          blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries)
            (w + 1) (w + 1) (p - w - 2 + 1))) := by
    intro c hc h
    subst hc
    exact h
  obtain ⟨T1, T2, T3, T4⟩ := hcast _ hcp ⟨S1, S2, st1, st2⟩
  subst hm₁
  refine ⟨Prof.properPaddedInverse P₁, _, _, Prof.isPaddedInverse_properPaddedInverse (P := P₁),
    Prof.properPadded_zero_notMem (P := P₁), Prof.properPadded_last_notMem (P := P₁), ?_, T1, T2, T3,
    T4⟩
  exact chi_eq_of_schur_eq P₁ P₂ rfl hm₂ hS hm0

/-- **The upper triangles of the changes of the principal blocks of the mate between consecutive private
windows**, for a chart source with a nonribbon outer and any Schur mate: plain and turned reading. -/
theorem upper_chart_source {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hw2 : w + 2 ≤ p)
    (hD : ¬ IsRibbon χ.D)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) :
    (∀ i < M - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
        blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0) ∧
    (∀ i < M - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
        blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0) := by
  have hwK : ωK.width = w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hKspan, hperK] at hspE
    exact_mod_cast (by omega : (ωK.width : ℤ) = w)
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hspD] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w := (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  have hm0 : 0 < Prof.span P₂ := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  obtain ⟨hgrid, -⟩ := chart_source_children hS hχ hch hper hwid hspD hIH hωK hperK hKspan hKwin
  obtain ⟨t, ht1, hmaxA, hmaxl, r', a, Dk, hlay, hchd, hchildren, hgP, hgM, -, -⟩ :=
    calibration_layout_nofree hS hχ hch hper hwid hspD hlarge hIH hωK hperK hKspan hKwin
  obtain ⟨Lp, Lm⟩ := readingLayoutsP_of_calibration hS hχ hch hper hwid hspD hgrid hωK hperK hwK
    hlay hchd hchildren hmaxl hgP hgM
  obtain ⟨LF, CF, IF, hF, h0F, hlastF, hχ', SFp, SFm, stp, stm⟩ :=
    source_chain_facts hS hχ hch hper hwid hspD hw2 (Prof.span P₂) (hspP₁.trans hspP₂.symm) rfl hm0
  obtain ⟨K, -, -, -, hΔ, -⟩ := mateEndBlocks_of_nonribbon_chart (M := M) hS hχ hch hper hwid hp2
    hM2 hw2 hspD hspF hD hIH
  exact blockChange_paired hF (Prof.isPaddedInverse_properPaddedInverse (P := P₂)) h0F
    (Prof.properPadded_zero_notMem P₂) hlastF (Prof.properPadded_last_notMem P₂) hχ' hw2 hM2
    hspP₂ SFp SFm Lp Lm stp stm hΔ

end SkewRestorationClock.Grid
