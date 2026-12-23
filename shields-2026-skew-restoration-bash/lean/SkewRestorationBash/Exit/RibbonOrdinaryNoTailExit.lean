/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailFields
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailPartition

/-!
# The live HH no-tail exit from the interior marked words

With the private words, the fixed rows and columns and both cap words proved for the mate of a
source with a live site, the chart of the mate needs one more input: the interior marked words
at every grid window.  `LiveMarkedWords` states exactly that input, and the exit follows from
it by the native-word chart construction.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The interior marked words of the mate repeat at every grid window of a source with a live
site on a non-row ribbon outer. -/
def LiveMarkedWords : Prop :=
  ∀ (ω : MarkedInner) (D H : Diagram), ω.IsLegalNonempty → ω.case = .a → 2 ≤ ω.period →
    ω.IsPhases ω.widthZ 0 → IsConnectedSkew D → SkewRibbonPeriod.interior D = ∅ →
    2 ≤ D.card → ¬ IsRowDiagram D → IsConnectedSkew H →
    cellSchur (ω.compose D) = cellSchur H →
    ∀ j r : ℤ, 0 ≤ j → j ≤ (span D : ℤ) → 0 < r → r < (ω.width : ℤ) →
      Xw H (j * (ω.period.toNat : ℤ) + r) = Xw H r ∧
        Yw H (j * (ω.period.toNat : ℤ) + r) = Yw H r

/-- The live HH no-tail exit, conditional only on the interior marked words. -/
theorem ribbonHHNoTailLiveExit_of_markedWords (hm : LiveMarkedWords) :
    RibbonHHNoTailLiveExit := by
  intro F H χ hχ hR hca hrow hH hs
  obtain ⟨hω, _, hph, hI⟩ := hR
  have hs' : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    obtain ⟨v, hv⟩ := hχ.2.1
    rw [hv, cellSchur_translate] at hs
    exact hs
  have hp₀ : 2 ≤ χ.ω.period := by
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    have h2 : 2 ≤ χ.ω.period.toNat := hχ.1.two_le_period
    omega
  have hD₂ : 2 ≤ χ.D.card := hχ.1.2.1
  have hD := hχ.1.1
  have hF' := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp₀ hD hI
  have hw : 0 < χ.ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (χ.ω.width : ℤ) := by change 0 < χ.ω.widthZ; omega
    exact_mod_cast h
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (χ.ω.width : ℤ) < (χ.ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  have hM : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hD₂
  have hspanH : span H = span χ.D * χ.ω.period.toNat + χ.ω.width :=
    (span_eq_of_cellSchur_eq hF' hH hs').symm.trans hspan
  obtain ⟨cH, _⟩ := ordinary_ribbon_mate_grid_cuts hF' hH hs' hspan hwp cf cfr
  obtain ⟨⟨_, hcutw, _⟩, _⟩ := ordinary_no_tail_true_caps hω hca hp₀ hph hD hH hs'
  have hcut : HasPhysicalSquareCutBefore H χ.ω.width := hcutw
  have hpriv := ribbon_hh_no_tail_live_private_words hω hca hp₀ hph hD hI hD₂ hrow hH hs'
  obtain ⟨hfr, hfc, hfirst, hlast⟩ :=
    ribbon_hh_no_tail_live_fixed_words hω hca hp₀ hph hD hI hD₂ hrow hH hs'
  have hmk := hm χ.ω χ.D H hω hca hp₀ hph hD hI hD₂ hrow hH hs'
  obtain ⟨ψ, hproper, hchart, _, _, _, hWspan, _⟩ :=
    ordinary_no_tails_chart_of_native_words hH hM hw hwp hspanH cH hcut
      ⟨hmk, hpriv, hfr, hfc, hfirst, hlast⟩
  refine ⟨ψ, hproper, hchart, ?_⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h0 : span ψ.ω.W = 0 := by rw [hne]; simp [span, contents]
  omega

end SkewRestorationBash
