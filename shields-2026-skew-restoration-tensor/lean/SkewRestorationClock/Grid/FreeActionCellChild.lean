/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCellChild.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionNestedUnit
import SkewRestorationClock.Grid.FreeActionStripEnd

/-!
# The terminal head of an outer of span `a`: the strip derivative modulo the prime

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`): "an incident child has strip derivative by `eq:strip`, even at its
terminal by the vanishing correction and fixed monic."

`cellChild` is the `ChildDlog` of `diagU (ω ∘ A)`, `a = span A`, with the neutral head of the row strip
`ω ∘ R` as `Bm`.  The two signals are congruent modulo the prime through the span `S = a p + w` of
`ω ∘ A` (`nested_unit_diff`: the selection of the strip below `S` is that of `A` plus one row `S` and
one column, and `U_strip - U_A = -χ_A · α` with `χ_A = [z^S](𝓗 U_A)` the terminal value of the
board of `A`, small at the prime, and `α` a column of the padded inverse of the strip, regular).  The
logarithmic derivatives are then congruent (`logDeriv_congr_tan`, for a direction that is local and
keeps the prime up to a small term), and the strip's is exact (`dlog_head`).  This works for every
`a = span A`, including `a = 1` where `TermData` does not exist.  `Dir` is a `Direction`'s local part,
the variation on the strip board and the vanishing below the head.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- **The terminal child of an outer `A` with the head of the strip `ω ∘ R`.** -/
noncomputable def cellChild {p N : ℕ} (fpr : Lambda) (hf : Prime fpr) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hMN : span A < N)
    (hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose A)).2 + 1))
    {cs r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)}
    (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
    (hrS : r.val = Prof.span (cellProfile (ω.compose A)).2)
    (hcs : cs ∉ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
      (castE hSm))
    (hr : r ∉ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
      (castE hSm))
    (hC : (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert cs ((Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
        (castE hSm)))
    (hI : (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert r ((Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
        (castE hSm)))
    (hentc : ∀ x y, FLoc fpr (bdL (ω.compose A) x y))
    (hlocs : LocSeries fpr (Prof.span (cellProfile (ω.compose A)).2) (diagU (ω.compose R)))
    (hα : ∀ k : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1),
      k.val ≤ Prof.span (cellProfile (ω.compose A)).2 → FLoc fpr (bdL (ω.compose R) k r))
    (hφ : FSmall fpr (coeff (Prof.span (cellProfile (ω.compose A)).2)
      (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries))) :
    ChildDlog fpr p (span A) where
  n := ω.width
  U := diagU (ω.compose A)
  Bm := neutralHead ω R p (span A)
  Dir D f := LocDer fpr D ∧ FSmall fpr (D (algebraMap Lambda LambdaField fpr)) ∧
    IsVariation D (Prof.span (cellProfile (ω.compose R)).2) jtSeries f ∧
    ∀ l, l < span A * p → coeff l f = 0
  dlog D f h j := by
    obtain ⟨hloc, hDf, hvar, hz⟩ := h
    obtain ⟨hLs, h0s, hlasts⟩ := bdL_facts (ω.compose R)
    obtain ⟨hLc, h0c, hlastc⟩ := bdL_facts (ω.compose A)
    have hCA := hω.isConnectedSkew_compose hA
    have hCR := hω.isConnectedSkew_compose hR
    have hmA : Prof.span (cellProfile (ω.compose A)).2 = span A * p + ω.width := by
      rw [span_bd hCA, span_compose_nat hω hp hA]
    have hmR : Prof.span (cellProfile (ω.compose R)).2 = N * p + ω.width := by
      rw [span_bd hCR, span_compose_nat hω hp hR, hspR]
    have hNp : span A * p ≤ N * p := Nat.mul_le_mul_right p hMN.le
    have hw : span A * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
      omega
    -- the strip's derivative is exact
    have hcut' : IsCut (bdL (ω.compose R)) (span A * p + (ω.width + 1)) := by
      have : span A * p + (ω.width + 1) = Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
      rw [this]; exact hcut
    have hstrip := dlog_head hLs h0s hlasts hvar hw hcut' hz j
    -- the congruence of the signals through the span of `ω ∘ A`
    have hs : SmallSeries fpr (Prof.span (cellProfile (ω.compose A)).2)
        (diagU (ω.compose A) - diagU (ω.compose R)) := by
      intro d hd
      have hdm : d < Prof.span (cellProfile (ω.compose R)).2 + 1 := by omega
      have := nested_unit_diff hSm (g := jtSeries) hLc hLs hcut hcs hr hrS hC hI ⟨d, hdm⟩ hd
      rw [map_sub]
      have e : coeff d (diagU (ω.compose A)) - coeff d (diagU (ω.compose R)) =
          coeff (Prof.span (cellProfile (ω.compose A)).2)
            (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) *
            bdL (ω.compose R) ⟨d, hdm⟩ r := by
        change coeff d (unitU _ (bdL (ω.compose A)) jtSeries) -
          coeff d (unitU _ (bdL (ω.compose R)) jtSeries) = _
        simp only at this
        linear_combination -this
      rw [e]
      exact FSmall.mul_reg hf hφ (hα ⟨d, hdm⟩ hd)
    have hXl : LocSeries fpr (Prof.span (cellProfile (ω.compose A)).2) (diagU (ω.compose A)) :=
      fun d hd => locSeries_unitU_of_entries hf hentc d hd
    have hcongr := logDeriv_congr_tan hf D hloc hDf (constantCoeff_diagU _) (constantCoeff_diagU _)
      hXl hlocs hs (span A * p + (j : ℕ)) (by omega)
    rw [map_sub] at hcongr
    have e2 : coeff (span A * p + (j : ℕ)) ((diagU (ω.compose R))⁻¹ * serD D (diagU (ω.compose R))) =
        -(neutralHead ω R p (span A) *ᵥ fun i : Fin (ω.width + 1) =>
          coeff (span A * p + (i : ℕ)) f) j := hstrip
    have e3 : coeff (span A * p + (j : ℕ)) ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) +
        (neutralHead ω R p (span A) *ᵥ fun i : Fin (ω.width + 1) =>
          coeff (span A * p + (i : ℕ)) f) j =
        (coeff (span A * p + (j : ℕ)) ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) -
          coeff (span A * p + (j : ℕ)) ((diagU (ω.compose R))⁻¹ *
            serD D (diagU (ω.compose R)))) := by
      rw [e2]; ring
    rw [e3]
    exact hcongr

end SkewRestorationClock.Grid
