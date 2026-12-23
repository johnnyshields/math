-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/WideShiftOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/WideShiftOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/WideShiftOne.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.One.WideShift
import SkewRibbonPeriod.Reduction.CounterpartBand

/-!
# `CounterpartShiftOne` from the wide row form

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "The wider side has an original row outer and actual
phases `s = t + k g`, `0 ≤ t ≤ u`. ... The row coding has only the initial `t` correction and
terminal `M a g + s = L g + t` correction.  Both are outside the internal marked bands."

`OneCoincidentWideRow` is the one named input: the counterpart is a transport of `ω ∘ D` with `D` a
row, `ω` of period `B g` and width at least `u`, phases `s`, `t` with `t ≤ u` and
`w - u ≤ s - t`.  (The paper has `w = u + k g` and `s = t + k g`.)  Given it,
`counterpartShiftOne_of` follows from `row_phase_shift`: the span of the counterpart is `L g + u`,
so the window `[u, (L - B) g)` lies inside `[u, (m - 1) P + (s - t))`.

Conditional on `OneCoincidentWideRow`.  Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **The wide counterpart is a row composite with the phases of the paper.** -/
def OneCoincidentWideRow : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → OneCoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ T, CounterpartOf c S T B g →
      ∃ (ω : MarkedInner) (D : Diagram) (s t : ℤ), ω.IsLegalNonempty ∧ IsConnectedSkew D ∧
        IsRowDiagram D ∧ 2 ≤ span D ∧ IsTransportOf T (ω.compose D) ∧ ω.period = ((B * g : ℕ) : ℤ) ∧
        ω.IsPhases s t ∧ t ≤ (u : ℤ) ∧ (u : ℤ) ≤ ω.width ∧ (ω.width : ℤ) - u ≤ s - t

/-- The counterpart has the span of the source. -/
theorem span_counterpart {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {S T : Diagram} {B g : ℕ} (hT : CounterpartOf c S T B g) : span T = span S := by
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have e : span F = span H := span_eq_of_cellSchur_eq hFc hHc c.schur
  obtain ⟨t, t', ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ := hT <;>
    simp only [span_translate, span_antitranspose, e]

/-- **The shift of a wide row counterpart.**  A transport `T` of `ω ∘ D`, `D` a row of at least two
cells, with `t ≤ u` and `w - u ≤ s - t`, and span `L g + u` with `B ≤ L`, is invariant under a
vector of content `B g` on `[u, (L - B) g)`. -/
theorem shiftOn_of_wide_row {T : Diagram} {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    {B g u L : ℕ} (hg : 0 < g) (hB : 1 ≤ B) (hBL : B ≤ L) (hω : ω.IsLegalNonempty)
    (hD : IsConnectedSkew D) (hrow : IsRowDiagram D) (hm2 : 2 ≤ span D)
    (hTX : IsTransportOf T (ω.compose D)) (hper : ω.period = ((B * g : ℕ) : ℤ))
    (hph : ω.IsPhases s t) (htu : t ≤ (u : ℤ)) (huw : (u : ℤ) ≤ ω.width)
    (hst : (ω.width : ℤ) - u ≤ s - t) (hspT : span T = L * g + u) :
    ShiftOn T (B * g) u ((L - B) * g) := by
  have hspX : span T = span (ω.compose D) := span_of_transport hTX
  have hsc := span_compose hD hω.1
  rw [← hspX, hspT, hper] at hsc
  push_cast at hsc
  obtain ⟨v, hv, hsh⟩ := row_phase_shift (S := ω.compose D) (ω := ω) (D := D) (P := B * g)
    (u := u) (m := span D) (t0 := 0) hω hD hrow rfl hm2 hper hph htu
    (by rw [SkewGluing.translate_zero])
  have hX : (ω.compose D).Nonempty := by
    have := hω.1.isConnectedSkew_compose hD
    exact this.2.1
  have hcast : ((((L - B) * g : ℕ)) : ℤ) = (L : ℤ) * g - (B : ℤ) * g := by
    push_cast [Nat.cast_sub hBL]; ring
  have hmm : (((span D - 1) * (B * g) : ℕ) : ℤ) = ((span D : ℤ) - 1) * ((B : ℤ) * g) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ span D)]; ring
  refine ShiftOn.of_transport hX ⟨v, hv, fun y h1 h2 => hsh y h1 ?_⟩ hTX
  rw [hcast] at h2
  rw [hmm]
  nlinarith

/-- **`CounterpartShiftOne`** from the wide row form. -/
theorem counterpartShiftOne_of (h : OneCoincidentWideRow) : CounterpartShiftOne := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hone hsrc T hT
  obtain ⟨ω, D, s, t, hω, hD, hrow, hm2, hTX, hper, hph, htu, huw, hst⟩ :=
    h c S χS A B g u m j k L r hnd hone hsrc T hT
  have hfr := hsrc.frame
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
  have hspT : span T = L * g + u := by rw [span_counterpart c hT, hfr.span_eq]
  have hsc := span_compose hD hω.1
  rw [← span_of_transport hTX, hspT, hper] at hsc
  push_cast at hsc
  have hBL : B ≤ L := by
    by_contra hlt
    have : L * g < B * g := Nat.mul_lt_mul_of_pos_right (by omega) hg
    have h2 : ((span D : ℕ) : ℤ) ≥ 2 := by exact_mod_cast hm2
    have h3 : ((L * g : ℕ) : ℤ) < ((B * g : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h3
    have h4 : (0 : ℤ) < (B : ℤ) * g := by
      have := hfr.B_two
      have : (0 : ℤ) < B := by exact_mod_cast (by omega : 0 < B)
      have : (0 : ℤ) < g := by exact_mod_cast hg
      positivity
    nlinarith
  exact shiftOn_of_wide_row hg (by have := hfr.B_two; omega) hBL hω hD hrow hm2 hTX hper hph htu
    huw hst hspT

end SkewRibbonPeriod
