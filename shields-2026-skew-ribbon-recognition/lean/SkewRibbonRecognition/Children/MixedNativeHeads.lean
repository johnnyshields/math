/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedActiveClock

/-!
# The genuine heads of an active mixed pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`.

The positive-shift alternative of `ph:mixed-native` uses both paired cofaces. A genuine
head cannot be the period, since the row at the period is absent.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

private theorem mixed_head_ne_period {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d)
    {s t : ℤ} (hph : μ.HasPhases s t) {S : Diagram} (hS : IsConnectedSkew S)
    (hSN : span S ≤ span μ.E) (hXS : ∀ x ≤ span S, closedX S x = closedX μ.E x) :
    (span S : ℤ) ≠ μ.period := by
  intro he
  have hp0 : Xw μ.E μ.period = 0 := by
    simpa only [add_zero, Xw_zero] using mixed_Xw_high hl hc hph (x := 0) le_rfl (by positivity)
  have hp : μ.period ∉ betaX μ.E := fun hm => by
    have := ((mem_betaX_iff_Xw hl.1.1 _).mp hm).2.2
    omega
  have htop := hXS (span S) le_rfl
  rw [closedX_of_betaX hS le_rfl, closedX_of_betaX hl.1.1 hSN, ite_eq_left (span_mem_betaX hS), he,
    ite_eq_right hp] at htop
  contradiction

/-- The two genuine connected heads in the positive case of `ph:mixed-native`. The bounds
keep the two inputs and the two shifted targets separate. -/
theorem mixed_heads_of_CF0 {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d)
    {s t δ j k : ℤ} (hph : μ.HasPhases s t) (_hδ : 0 < δ)
    (hjk : j + k = μ.period + s + t + δ) (h : MixedCF0 μ s t j k) :
    ∃ Sk Sj : Diagram, IsConnectedSkew Sk ∧ IsConnectedSkew Sj ∧
      (∀ x ≤ span Sk, closedX Sk x = closedX μ.E x) ∧
      (∀ x ≤ span Sj, closedX Sj x = closedX μ.E x) ∧
      k ≤ (span Sk : ℤ) ∧ (span μ.E : ℤ) - (j - δ) ≤ span Sk ∧
      j ≤ (span Sj : ℤ) ∧ (span μ.E : ℤ) - (k - δ) ≤ span Sj ∧
      (((span Sk : ℤ) > μ.period ∨ (span Sj : ℤ) > μ.period) ∨
        ((span Sk : ℤ) < μ.period ∧ (span Sj : ℤ) < μ.period ∧ PrivateMixed μ δ j k)) := by
  obtain ⟨c, hj, hk, hvj, hvk, hqa, hqaN, hb, hqa', hqaN', hb', he, he'⟩ := h
  obtain ⟨Sk, Tk, NWk, DWk, Pk, Qk, Hk, Lk, bk, kk, ξk, hbK, hkK, hLHk, _, hHkN,
    hLbk, hkHk, hbrk, hSk, _, hSkH, _, hXSk, _⟩ := mixed_children hl hc hph hk hvk hqa hqaN hb he
  obtain ⟨Sj, Tj, NWj, DWj, Pj, Qj, Hj, Lj, bj, jj, ξj, hbJ, hjJ, hLHj, _, hHjN,
    hLbj, hjHj, hbrj, hSj, _, hSjH, _, hXSj, _⟩ := mixed_children hl hc hph hj hvj hqa' hqaN' hb' he'
  have hspan := (period_span hl).2
  have hkS : k ≤ (span Sk : ℤ) := by omega
  have hjS : j ≤ (span Sj : ℤ) := by omega
  have hkb : (span μ.E : ℤ) - (j - δ) ≤ span Sk := by omega
  have hjb : (span μ.E : ℤ) - (k - δ) ≤ span Sj := by omega
  have hkn := mixed_head_ne_period hl hc hph hSk (by omega) (by simpa only [hSkH] using hXSk)
  have hjn := mixed_head_ne_period hl hc hph hSj (by omega) (by simpa only [hSjH] using hXSj)
  refine ⟨Sk, Sj, hSk, hSj, (by simpa only [hSkH] using hXSk), (by simpa only [hSjH] using hXSj),
    hkS, hkb, hjS, hjb, ?_⟩
  by_cases hhigh : (span Sk : ℤ) > μ.period ∨ (span Sj : ℤ) > μ.period
  · exact Or.inl hhigh
  · push Not at hhigh
    refine Or.inr ⟨by omega, by omega, hvj, hvk, by omega, by omega, by omega, by omega,
      by omega, by omega⟩

end SkewRibbonRecognition
