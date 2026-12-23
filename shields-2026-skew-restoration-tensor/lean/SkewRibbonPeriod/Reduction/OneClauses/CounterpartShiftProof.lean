-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/OneClauses/CounterpartShiftProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/OneClauses/CounterpartShiftProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/OneClauses/CounterpartShiftProof.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.OneClauses.CounterpartBands
import SkewRibbonPeriod.Reduction.One.WideRowOrdinary

/-!
# The shift of the distinct counterpart of the one-coincident source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "The wider side has an original row outer and actual
phases `s = t + k g`, `0 ≤ t ≤ u`. ... The row coding has only the initial `t` correction and
terminal `M a g + s = L g + t` correction.  Both are outside the internal marked bands."

`coincidentCounterpartShift` is `CoincidentCounterpartShift`, unconditionally: the source frame is
the ribbon-outer `CoinFrame` (the source outer is a line only after the indicator argument), its
core gives the charge of the counterpart (`sourceCore_of_coinFrame`, `wide_row_side`), so the
counterpart is a wide row composite, and `shiftOn_of_wide_row` is the shift.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **`CoincidentCounterpartShift`**, unconditionally. -/
theorem coincidentCounterpartShift : CoincidentCounterpartShift := by
  intro n F H χ χ' c P Q S κ ρ χS A B g hyp hnd1 hnd2 T hTQ hTS hHT
  obtain ⟨hside, hk, hk', hSP, hSD, cf, hA, hB, hcop, hug, hPS, hspS⟩ := hyp
  obtain ⟨hκ, hρ, hPn, hs⟩ := twoSide_data c hside
  obtain ⟨A', B', g', hA', hB', hA2, hB2, hcop', hu2, hug', hPS', hspS', hph, heq, hwu, -⟩ :=
    coin_frame_arith c.joint hκ hρ hPn hs (by rw [hk']; decide) hnd1 hnd2 hSP cf
  have e1 : A * g = A' * g' := by exact_mod_cast hA.symm.trans hA'
  have e2 : B * g = B' * g' := by exact_mod_cast hB.symm.trans hB'
  have hgg : g = g' := by
    have := congrArg₂ Nat.gcd e1 e2
    rwa [Nat.gcd_mul_right, Nat.gcd_mul_right, hcop, hcop', one_mul, one_mul] at this
  subst hgg
  have hg : 0 < g := by omega
  have hAA : A = A' := Nat.eq_of_mul_eq_mul_right hg e1
  have hBB : B = B' := Nat.eq_of_mul_eq_mul_right hg e2
  subst hAA hBB
  have hPc : IsConnectedSkew P := connected_of_isChartOf hκ.1 hκ.2.1
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ.1 hρ.2.1
  have hm2 : 2 ≤ span κ.D := two_le_span_of_two_le_card hκ.1.1 hκ.1.2.1
  have hj2 : 2 ≤ span ρ.D := two_le_span_of_two_le_card hρ.1.1 hρ.1.2.1
  have hcf : CoinFrame S χS ((A * g : ℕ) : ℤ) κ.ω.width (span κ.D) := by
    rw [← hA]; exact cf
  have hSC := sourceCore_of_coinFrame c.joint hcf hu2 hm2 hph.1 hSP hPc hPn
  obtain ⟨ω, D, s, t, hω, hD, hrow, hD2, hTX, hper, hphs, htu, huw, hst⟩ :=
    wide_row_side c.joint hSC hA2 hB2 hcop hu2 hug hspS hSP hPc hρ.1 hρ.2.1 hs hB hPS hTQ
      (by rw [hk']; decide) (by rw [hk']; decide)
  have hspQ : span Q = span κ.D * A * g + κ.ω.width := by
    rw [← span_eq_of_cellSchur_eq hPc hQc hs, ← span_of_transport hSP, hspS]
  have hspT : span T = span κ.D * A * g + κ.ω.width := by rw [span_of_transport hTQ, hspQ]
  have hBL : B ≤ span κ.D * A := by
    have hw := hwu hk'
    have h1 : span ρ.D * B * g ≤ span κ.D * A * g := by omega
    have h2 : 2 * (B * g) ≤ span ρ.D * B * g := by
      have : 2 * (B * g) ≤ span ρ.D * (B * g) := Nat.mul_le_mul_right _ hj2
      linarith [mul_assoc (span ρ.D) B g]
    have h3 : B * g < span κ.D * A * g := by
      have : 0 < B * g := Nat.mul_pos (by omega) hg
      omega
    exact (Nat.lt_of_mul_lt_mul_right h3).le
  exact shiftOn_of_wide_row hg (by omega) hBL hω hD hrow hD2 hTX hper hphs htu huw hst hspT

end SkewRibbonPeriod
