/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsWords

/-!
# The original no-live no-tail fiber

Reconstruct the native marked inner from the first proper mark of the unchanged
mate. Then return its actual chart, establish both strict occupied-area bounds,
and apply the prescribed-key consumer at the original area.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- On a ribbon outer, the absence of every original internal live HH port
is exactly the all-east (row) condition. One of the two tied port words suffices. -/
theorem ordinary_no_tail_source_row_iff_no_live {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hph : ω.IsPhases ω.widthZ 0)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) :
    IsRowDiagram D ↔ ∀ j : ℤ, 0 < j → j < span D →
      Xw (ω.compose D) (j * ω.period + ω.widthZ) = 0 := by
  have hp (j : ℤ) (h0 : 0 < j) (hJ : j < span D) :
      Xw (ω.compose D) (j * ω.period + ω.widthZ) = Xw D j := by
    have h := congrArg Prod.fst (hω.ports_a hD ha hph j h0.le hJ.le)
    simpa only [ha, portDecode] using h
  constructor
  · intro hrow j h0 hj
    have h1 : 1 ≤ j := by omega
    rw [hp j h0 hj, Xw_of_mem h1 hj]
    exact (SkewRibbonPeriod.words_row hD hrow h1 hj).2
  · intro hzero
    have hz (j : ℕ) (h1 : 1 ≤ j) (hj : j < span D) : wordA D j = 0 ∧ wordB D j = 0 := by
      have h1Z : (1 : ℤ) ≤ j := by exact_mod_cast h1
      have hjZ : (j : ℤ) < span D := by exact_mod_cast hj
      have h0Z : (0 : ℤ) < j := by omega
      have hb := (hp (j : ℤ) h0Z hjZ).symm.trans (hzero (j : ℤ) h0Z hjZ)
      rw [Xw_of_mem h1Z hjZ] at hb
      exact ⟨(SkewRibbonPeriod.words_eq_of_ribbon hD hI h1Z hjZ).trans hb, hb⟩
    let R := fromBits (span D) (fun _ => 0) (fun _ => 0)
    have hN : 0 < span D := by have := span_pos hD; omega
    have hbd : IsBitData (span D) (fun _ => 0) (fun _ => 0) :=
      ⟨hN, fun _ _ _ => ⟨Or.inl rfl, Or.inl rfl⟩, fun _ _ => by simp [heightWord],
        by simp [heightWord]⟩
    have hR : IsConnectedSkew R := isConnectedSkew_fromBits hbd
    have hs : span R = span D := span_fromBits hbd
    obtain ⟨v, hv⟩ := eq_translate_of_bits hR hD hs
      (fun k hk hl => by
        rw [show R = fromBits (span D) (fun _ => 0) (fun _ => 0) from rfl,
          bitA_fromBits hbd hk (by rwa [hs] at hl)]
        exact (hz k hk (by rwa [hs] at hl)).1.symm)
      (fun k hk hl => by
        rw [show R = fromBits (span D) (fun _ => 0) (fun _ => 0) from rfl,
          bitB_fromBits hbd hk (by rwa [hs] at hl)]
        exact (hz k hk (by rwa [hs] at hl)).2.symm)
    rw [hv]
    exact SkewRibbonPeriod.isRowDiagram_translate v
      (SkewRibbonPeriod.isRowDiagram_fromBits_zero fun _ _ _ => ⟨rfl, rfl⟩)

/-- The no-live part of `rs:ordinary-no-tails`: every specified connected mate of
an original positive ordinary HH source with neither true tail and a row outer
has an actual same-period proper HH chart and belongs to the prescribed fiber.
There is no live-pole hypothesis. -/
theorem ordinary_no_tail_no_live_prescribed_fiber {a : ℕ}
    (hJ : SkewAreaInduction.JointPackage a) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hω : χ.ω.IsLegalNonempty) (hcase : χ.ω.case = .a)
    (hphase : χ.ω.IsPhases χ.ω.widthZ 0) (hrow : IsRowDiagram χ.D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) (harea : F.card = a + 1) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = χ.period ∧
      ψ.ω.case = .a ∧ ψ.ω.HasPhases χ.ω.widthZ 0 ∧
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ a) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ a) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let M := span χ.D
  have hpZ : (p : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hp₀ : 2 ≤ p := hχ.1.two_le_period
  have hp : (2 : ℤ) ≤ χ.ω.period := by rw [← hpZ]; exact_mod_cast hp₀
  have hwZ : (w : ℤ) = χ.ω.widthZ := rfl
  have hw : 0 < w := by
    have hc := hω.width_pos
    rw [← hwZ] at hc
    exact_mod_cast (show (0 : ℤ) < w by omega)
  have hpw : w < p := by
    exact_mod_cast (show (w : ℤ) < p by rw [hwZ, hpZ]; exact hω.width_lt_period)
  have hM : 2 ≤ M := two_le_span_of_two_le_card hχ.1.1 hχ.1.2.1
  have hI : SkewRibbonPeriod.interior χ.D = ∅ :=
    (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hχ.1.1.1).mpr
      (SkewRibbonPeriod.card_eq_span_of_line (Or.inl hrow))
  have hs : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    obtain ⟨v, hv⟩ := hχ.2.1
    rw [hv, cellSchur_translate] at hwhole
    exact hwhole
  obtain ⟨hspan, hc, hcut, hwrd⟩ := ordinary_no_tail_no_live_words hω hcase hp hphase
    hχ.1.1 hχ.1.2.1 hrow hI hH hs
  obtain ⟨ψ, hproper, hchart, hper, hca, hph, hD, hE, hFiber⟩ :=
    ordinary_no_tails_fiber_of_native_words hJ hχ hH hwhole harea hM hw hpw hspan hc hcut hwrd
  exact ⟨ψ, hproper, hchart, hper.trans hpZ, hca, hph, hD, hE, hFiber⟩

end SkewRestorationBash
