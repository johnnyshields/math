/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCellU.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionCellRegular

/-!
# The terminal child of a one-cell outer from the difference of the units

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`): "an incident child has strip derivative by `eq:strip`, even at its
terminal by the vanishing correction and fixed monic."

`cellChildU`, `cellChildU'`, `StripEnd.ofTerminalU'` are `cellChild`, `cellChild'`, `StripEnd.ofTerminal'`
with the nesting of the selections replaced by its consequence for the units: below the span `S` of the
board of `A` the units of the strip and of `A` differ by `- χ_A α`, `χ_A` the terminal value of the
board of `A` and `α` the column `r` of the padded inverse of the strip (`nested_unit_diff` for a
nested selection, `swap_unit_diff` for an exchanged row, `eq_unit_diff` for equal selections).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- **The terminal child of an outer `A` with the head of the strip `ω ∘ R`.** -/
noncomputable def cellChildU {p N : ℕ} (fpr : Lambda) (hf : Prime fpr) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hMN : span A < N)
    (hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose A)).2 + 1))
    (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
    {r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)}
    (hrS : r.val ≤ Prof.span (cellProfile (ω.compose A)).2)
    (hdiff : ∀ k : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1),
      k.val ≤ Prof.span (cellProfile (ω.compose A)).2 →
      coeff (k : ℕ) (unitU _ (bdL (ω.compose R)) jtSeries) -
        coeff (k : ℕ) (unitU _ (bdL (ω.compose A)) jtSeries) =
      -(coeff (Prof.span (cellProfile (ω.compose A)).2)
        (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) *
          bdL (ω.compose R) k r))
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
      have := hdiff ⟨d, hdm⟩ hd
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

/-- **The regularity hypotheses of `cellChildU` are automatic.** -/
theorem cellChildU_regular {p N : ℕ} (fpr : Lambda) (hf : Prime fpr) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hMN : span A < N) (Sp : ℕ+)
    (hSp : (Sp : ℕ) = Prof.span (cellProfile (ω.compose A)).2) (hSf : Sp ∈ fpr.vars)
    (hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose A)).2 + 1))
    (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
    {r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)}
    (hrS : r.val ≤ Prof.span (cellProfile (ω.compose A)).2)
    (hφ : FSmall fpr (coeff (Prof.span (cellProfile (ω.compose A)).2)
      (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries))) :
    (∀ x y, FLoc fpr (bdL (ω.compose A) x y)) ∧
    LocSeries fpr (Prof.span (cellProfile (ω.compose A)).2) (diagU (ω.compose R)) ∧
    (∀ k : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1),
      k.val ≤ Prof.span (cellProfile (ω.compose A)).2 → FLoc fpr (bdL (ω.compose R) k r)) := by
  obtain ⟨hLs, h0s, hlasts⟩ := bdL_facts (ω.compose R)
  obtain ⟨hLc, h0c, hlastc⟩ := bdL_facts (ω.compose A)
  have hentc : ∀ x y, FLoc fpr (bdL (ω.compose A) x y) := fun x y =>
    floc_of_letterFree hSf (letterFree_padded_lt (S := Sp) hLc (fun i hi c hc => by
      have hi' : i ≠ Fin.last _ := fun h => hlastc (h ▸ hi)
      have := Fin.val_lt_last hi'
      omega) x y)
  have hLt := truncM_padded (Prof.span (cellProfile (ω.compose A)).2) hLs hcut
  have hentS : ∀ x y, FLoc fpr (truncM (Prof.span (cellProfile (ω.compose A)).2)
      (bdL (ω.compose R)) x y) := fun x y =>
    floc_of_letterFree hSf (letterFree_padded_lt (S := Sp) hLt (fun i hi c hc => by
      have h1 := (Finset.mem_filter.1 hi).2
      have h2 : c ≠ 0 := fun h => h0s (h ▸ (Finset.mem_filter.1 hc).1)
      have h3 : 0 < c.val := Nat.pos_of_ne_zero (fun h => h2 (Fin.ext h))
      omega) x y)
  have hα : ∀ k : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1),
      k.val ≤ Prof.span (cellProfile (ω.compose A)).2 → FLoc fpr (bdL (ω.compose R) k r) := by
    intro k hk
    have := hentS k r
    simpa [truncM, hk, hrS] using this
  have hlocs : LocSeries fpr (Prof.span (cellProfile (ω.compose A)).2) (diagU (ω.compose R)) := by
    intro d hd
    have hdm : d < Prof.span (cellProfile (ω.compose R)).2 + 1 := by omega
    have e := coeff_unitU_trunc (g := jtSeries) hcut ⟨d, hdm⟩ hd
    change FLoc fpr (coeff d (unitU _ (bdL (ω.compose R)) jtSeries))
    rw [show d = ((⟨d, hdm⟩ : Fin _) : ℕ) from rfl, e]
    exact locSeries_unitU_of_entries hf hentS d (by omega)
  exact ⟨hentc, hlocs, hα⟩

/-- **The terminal child with the regularity derived.** -/
noncomputable def cellChildU' {p N : ℕ} (fpr : Lambda) (hf : Prime fpr) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hMN : span A < N) (Sp : ℕ+)
    (hSp : (Sp : ℕ) = Prof.span (cellProfile (ω.compose A)).2) (hSf : Sp ∈ fpr.vars)
    (hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose A)).2 + 1))
    (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
    {r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)}
    (hrS : r.val ≤ Prof.span (cellProfile (ω.compose A)).2)
    (hdiff : ∀ k : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1),
      k.val ≤ Prof.span (cellProfile (ω.compose A)).2 →
      coeff (k : ℕ) (unitU _ (bdL (ω.compose R)) jtSeries) -
        coeff (k : ℕ) (unitU _ (bdL (ω.compose A)) jtSeries) =
      -(coeff (Prof.span (cellProfile (ω.compose A)).2)
        (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) *
          bdL (ω.compose R) k r))
    (hφ : FSmall fpr (coeff (Prof.span (cellProfile (ω.compose A)).2)
      (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries))) :
    ChildDlog fpr p (span A) :=
  cellChildU fpr hf hω hp hA hR hspR hMN hcut hSm hrS hdiff
    (cellChildU_regular fpr hf hω hp hA hR hspR hMN Sp hSp hSf hcut hSm hrS hφ).1
    (cellChildU_regular fpr hf hω hp hA hR hspR hMN Sp hSp hSf hcut hSm hrS hφ).2.1
    (cellChildU_regular fpr hf hω hp hA hR hspR hMN Sp hSp hSf hcut hSm hrS hφ).2.2
    hφ

/-- **A terminal outer as a `StripEnd`, with the regularity derived.** -/
noncomputable def StripEnd.ofTerminalU' {p N s t : ℕ} {fpr : Lambda} (hf : Prime fpr)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) (hph : ω.HasPhases s t)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMN : span A < N) (ha1 : 1 ≤ span A)
    (Sp : ℕ+)
    (hSp : (Sp : ℕ) = Prof.span (cellProfile (ω.compose A)).2) (hSf : Sp ∈ fpr.vars)
    (hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose A)).2 + 1))
    (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
    {r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)}
    (hrS : r.val ≤ Prof.span (cellProfile (ω.compose A)).2)
    (hdiff : ∀ k : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1),
      k.val ≤ Prof.span (cellProfile (ω.compose A)).2 →
      coeff (k : ℕ) (unitU _ (bdL (ω.compose R)) jtSeries) -
        coeff (k : ℕ) (unitU _ (bdL (ω.compose A)) jtSeries) =
      -(coeff (Prof.span (cellProfile (ω.compose A)).2)
        (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) *
          bdL (ω.compose R) k r))
    (hφ : FSmall fpr (coeff (Prof.span (cellProfile (ω.compose A)).2)
      (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries))) :
    StripEnd fpr p (span A) :=
  { ω := ω, A := A, R := R
    C := cellChildU' fpr hf hω hp hA hR hspR hMN Sp hSp hSf hcut hSm hrS hdiff hφ
    s := s, t := t, N := N
    hω := hω, hp := hp, hf2 := hf2, hph := hph, hA := hA, hR := hR, hspR := hspR, hRrow := hRrow
    ha1 := ha1, haN := hMN, hn := rfl, hU := rfl
    hBm := by unfold cellChildU'; exact castMat_self _ _ }

end SkewRestorationClock.Grid
