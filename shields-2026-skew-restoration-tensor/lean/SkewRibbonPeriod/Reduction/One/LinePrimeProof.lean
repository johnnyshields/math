-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/LinePrimeProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/LinePrimeProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/LinePrimeProof.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.One.LineMarkHeights
import SkewRibbonPeriod.Reduction.One.PairHeights
import SkewRibbonPeriod.Reduction.ZeroOffsetDescent
import SkewRibbonPeriod.Reduction.FreshDescent.LineShape
import SkewRibbonPeriod.Empty.ZeroRemainderHeights
import SkewRibbonPeriod.Empty.SeamHeights
import SkewRibbonPeriod.Fold.LineOuter

/-!
# `𝒫` on a line-marked composite forces a ribbon or a line outer

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`).

A legal line mark with nonempty copy is ordinary with two distinct phases (offset zero would force
width zero).  Over a ribbon outer, the height of the composite between the two phases changes with
the step type of the ribbon (`height_compose_strip`), and `𝒫(g, v)` with `g` dividing the period
makes the heights `P`-periodic away from the two ends, so all interior steps agree and the outer is a
line.  An empty mark composes a ribbon to a ribbon.

**Differs from the paper's route.**  The paper reads the phase shift at a corner off the coding
table; here it is the phase formula `ordLo_formula` / `ordHi_formula` specialized to a ribbon outer.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- A connected ribbon whose consecutive steps all agree is a line. -/
theorem isLine_of_steps_eq {D : Diagram} (hD : IsConnectedSkew D) (hDi : interior D = ∅)
    (h : ∀ j : ℤ, 1 ≤ j → j + 1 < (span D : ℤ) →
      diagLo D (minContent D + j - 1) - diagLo D (minContent D + j) =
        diagLo D (minContent D + (j + 1) - 1) - diagLo D (minContent D + (j + 1))) :
    IsLine D := by
  have hsp := span_eq_of_isConnectedSkew hD
  by_cases hm : 2 ≤ span D
  · have hc : ∀ k : ℕ, 1 ≤ k → k < span D →
        diagLo D (minContent D + k - 1) - diagLo D (minContent D + k) =
          diagLo D (minContent D + 1 - 1) - diagLo D (minContent D + 1) := by
      intro k hk1 hk2
      induction k, hk1 using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [← ih (by omega)]
        have := h (k : ℤ) (by exact_mod_cast hk) (by omega)
        push_cast at this ⊢
        rw [← this]
    have hDD : ∀ x : ℤ, minContent D ≤ x → x ≤ maxContent D → diagHi D x = diagLo D x :=
      fun x h1 h2 => (diag_singleton_of_ribbon' hD hDi h1 h2).symm
    exact isLine_of_isLineOuter (isLineOuter_of_const_bits hD hm rfl
      (α := diagLo D (minContent D + 1 - 1) - diagLo D (minContent D + 1))
      (β := diagLo D (minContent D + 1 - 1) - diagLo D (minContent D + 1))
      (fun k hk1 hk2 => by
        have := hc k hk1 hk2
        simp only [wordA, bitA]
        rw [← this])
      (fun k hk1 hk2 => by
        have := hc k hk1 hk2
        simp only [wordB, bitB]
        rw [hDD _ (by omega) (by omega), hDD _ (by omega) (by omega), ← this]))
  · have hcard := (interior_eq_empty_iff_card_eq_span hD.1).1 hDi
    have h1 : D.card ≤ 1 := by omega
    left
    obtain ⟨x, hx⟩ := hD.2.1
    exact ⟨x.1, fun y hy => by
      have := Finset.card_le_one.1 h1 y hy x hx
      rw [this]⟩

/-- Equal phases give zero read-outer offset. -/
theorem readoutOffset_eq_zero_of_phases_eq {η : MarkedInner} (hn : η.IsLegalNonempty) {s : ℤ}
    (hph : η.IsPhases s s) : readoutOffset η = 0 := by
  unfold readoutOffset
  split_ifs
  · have hna : η.anti.IsLegalNonempty :=
      ⟨SkewGluing.MarkedInner.isLegal_anti hn.1 hn.2, by
        rw [SkewGluing.MarkedInner.anti_W]; exact hn.2.image _⟩
    rw [ordTheta_eq_phases hna (hn.isPhases_anti hph)]
    omega
  · rw [ordTheta_eq_phases hn hph]
    omega

/-- **`LinePrimeHeights`.** -/
theorem linePrimeHeights : LinePrimeHeights := by
  intro F H χ' χ₂ D v hF hH hs h1 h2 h3 h4 h5 h6 h7 h8 hd hP
  obtain ⟨t, ht⟩ := h4
  have hω : χ₂.ω.IsLegal := h3.2.2.2
  have hD : IsConnectedSkew χ₂.D := h3.1
  have hDi : interior χ₂.D = ∅ := interior_eq_empty_of_cellSchur h1.1 hD h7 h8
  have hlE : IsLine χ₂.ω.E := by rw [h6]; exact h5
  have hEi : interior χ₂.ω.E = ∅ :=
    (interior_eq_empty_iff_card_eq_span h3.2.2.2.1.1.1).2 (card_eq_span_of_line hlE)
  have hper : (D : ℤ) ∣ χ₂.ω.period := by rw [h6]; exact hd
  by_cases hW : χ₂.ω.W = ∅
  · left
    rw [ht]
    exact (interior_translate_eq_empty t).2
      (ribbon_compose_empty (ω := χ₂.ω) ⟨hω, hW⟩ hEi hD hDi)
  · right
    by_contra hnl
    have hWn : χ₂.ω.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    have hl : χ₂.ω.IsLegalNonempty := ⟨hω, hWn⟩
    have hmix : ¬ χ₂.ω.case.IsMixed := not_mixed_of_line hω h3.2.2.1 hlE
    obtain ⟨s, t0, hph⟩ := hl.exists_phases
    have hne : s ≠ t0 := by
      intro hst
      subst hst
      have h0 := readoutOffset_eq_zero_of_phases_eq hl hph
      have hw := width_eq_zero_of_line hω hmix hlE h0
      exact hW (W_eq_empty_of_width_zero hw)
    have hP' : HasPHeights (χ₂.ω.compose χ₂.D) D v := by
      refine HasPHeights.untranslate t ?_
      rw [ht] at hP; exact hP
    apply hnl
    exact isLine_of_steps_eq hD hDi fun j hj1 hj2 =>
      step_eq_of_hasP hl hmix hph hne hD hDi hP' hper hj1 hj2

/-- **`CounterpartHeightsOne`**, unconditionally. -/
theorem counterpartHeightsOne : CounterpartHeightsOne := counterpartHeightsOne_of linePrimeHeights

end SkewRibbonPeriod
