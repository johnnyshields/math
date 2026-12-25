/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DivisorComparison.lean (cited tensor)
import SkewRestorationTensor.ChartWordBounds
import SkewRestorationTensor.DiscreteSelectors

/-!
# Area reduction for the common-divisor alternative

The discrete selector supplies both smaller proper charts, without changing either mark.
The divisor word test then transports a pitch from either smaller chart to its original parent.
The two remaining geometric inputs to `thm:divisor` are the nondiscrete corner comparison and the
comparison beginning with a domino outer.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewMarkedFactor

/-- Literal inner agreement allows a translation and a common half-turn convention. -/
def SameInnerUpToTurn (E K : Diagram) : Prop :=
  ∃ t, K = translate t E ∨ K = translate t (rotate E)

/-- Matched smaller charts that retain both marked inners, after fixing the two readings. -/
def CornerComparisonStep : Prop :=
  ∀ χ θ : Chart, χ.IsProperLegal → θ.IsProperLegal → χ.period = θ.period →
    cellSchur χ.parent = cellSchur θ.parent → ¬ DiscreteInterior χ.D →
    ∃ χ' θ' : Chart, χ'.IsProperLegal ∧ θ'.IsProperLegal ∧
      χ'.ω = χ.ω ∧ θ'.ω = θ.ω ∧ cellSchur χ'.parent = cellSchur θ'.parent ∧
      χ'.parent.card < χ.parent.card

/-- The smaller divisor is required only once the source outer is a domino and the inner of
its equal-pitch mate differs up to turn. -/
def DominoComparisonStep : Prop :=
  ∀ (χ θ : Chart) (p : ℕ), χ.IsProperLegal → θ.IsProperLegal →
    χ.period = p → θ.period = p → cellSchur χ.parent = cellSchur θ.parent →
    χ.D.card = 2 → ¬ SameInnerUpToTurn χ.ω.E θ.ω.E →
    ∃ g, g ∣ p ∧ 1 < g ∧ g < p ∧ HasProperPitch χ.parent g ∧ HasProperPitch θ.parent g

private theorem chart_parent_pitch_iff {χ : Chart} {p g : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hg : 1 < g) (hgp : g < p) (hd : g ∣ p) :
    HasProperPitch χ.parent g ↔ HasProperPitch χ.ω.E g :=
  properPitch_parent_iff_inner (hχ.2.2.2.isConnectedSkew_compose hχ.1) hχ
    ⟨0, translate_zero.symm⟩ hp hg hgp hd

/-- The area descent at a fixed pitch requires only the domino comparison at that pitch. -/
theorem compare_chart_pair_of_corner_and_domino_at (corner : CornerComparisonStep) {p : ℕ}
    (domino : ∀ C H : Chart, C.IsProperLegal → H.IsProperLegal →
      C.period = p → H.period = p → cellSchur C.parent = cellSchur H.parent →
      C.D.card = 2 → ¬ SameInnerUpToTurn C.ω.E H.ω.E →
      ∃ g, g ∣ p ∧ 1 < g ∧ g < p ∧ HasProperPitch C.parent g ∧ HasProperPitch H.parent g)
    {χ θ : Chart}
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hp : χ.period = p) (hp' : θ.period = p)
    (hS : cellSchur χ.parent = cellSchur θ.parent) :
    cellSchur χ.ω.E = cellSchur θ.ω.E ∧
      (¬ SameInnerUpToTurn χ.ω.E θ.ω.E → ∃ g, g ∣ p ∧ 1 < g ∧ g < p ∧
        HasProperPitch χ.parent g ∧ HasProperPitch θ.parent g ∧
        HasProperPitch χ.ω.E g ∧ HasProperPitch θ.ω.E g) := by
  refine ⟨chart_inner_schur_eq_of_mixed_corner (fun C H hC hH hper hs _ hI =>
    corner C H hC hH hper hs hI) hχ hθ (hp.trans hp'.symm) hS, ?_⟩
  have go : ∀ (n : ℕ) (C H : Chart), C.parent.card = n → C.IsProperLegal → H.IsProperLegal →
      C.period = p → H.period = p → cellSchur C.parent = cellSchur H.parent →
      ¬ SameInnerUpToTurn C.ω.E H.ω.E →
      ∃ g, g ∣ p ∧ 1 < g ∧ g < p ∧ HasProperPitch C.parent g ∧ HasProperPitch H.parent g := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro C H harea hC hH hCp hHp he hne
      have reduce (C' H' : Chart) (hC' : C'.IsProperLegal) (hH' : H'.IsProperLegal)
          (hωC : C'.ω = C.ω) (hωH : H'.ω = H.ω)
          (he' : cellSchur C'.parent = cellSchur H'.parent) (hlt : C'.parent.card < n) :
          ∃ g, g ∣ p ∧ 1 < g ∧ g < p ∧ HasProperPitch C.parent g ∧ HasProperPitch H.parent g := by
        have hCp' : C'.period = p := by simpa only [Chart.period, hωC] using hCp
        have hHp' : H'.period = p := by simpa only [Chart.period, hωH] using hHp
        obtain ⟨g, hd, hg, hgp, hF, hG⟩ := ih _ hlt C' H' rfl hC' hH' hCp' hHp' he'
          (by simpa only [hωC, hωH] using hne)
        have hE := (chart_parent_pitch_iff hC' hCp' hg hgp hd).mp hF
        have hK := (chart_parent_pitch_iff hH' hHp' hg hgp hd).mp hG
        rw [hωC] at hE
        rw [hωH] at hK
        exact ⟨g, hd, hg, hgp, (chart_parent_pitch_iff hC hCp hg hgp hd).mpr hE,
          (chart_parent_pitch_iff hH hHp hg hgp hd).mpr hK⟩
      by_cases ha : C.D.card = 2
      · exact domino C H hC hH hCp hHp he ha hne
      · by_cases hI : DiscreteInterior C.D
        · have hcard : 2 < C.D.card := by have := hC.2.1; omega
          obtain ⟨X, Y, _, _, hX, hY, hEq, _, hless⟩ :=
            (discrete_chart_selectors hC hH hI (hCp.trans hHp.symm) he).2.2.2 hcard
          have hpos : 0 < C.period.toNat := by
            change 0 < C.ω.period.toNat
            have := hC.2.2.2.period_pos
            omega
          exact reduce ⟨X, C.ω⟩ ⟨Y, H.ω⟩ hX hY rfl rfl hEq (by
            change (C.ω.compose X).card < n
            omega)
        · obtain ⟨C', H', hC', hH', hωC, hωH, he', hlt⟩ :=
            corner C H hC hH (hCp.trans hHp.symm) he hI
          exact reduce C' H' hC' hH' hωC hωH he' (hlt.trans_eq harea)
  intro hne
  obtain ⟨g, hd, hg, hgp, hF, hH⟩ := go _ χ θ rfl hχ hθ hp hp' hS hne
  exact ⟨g, hd, hg, hgp, hF, hH, (chart_parent_pitch_iff hχ hp hg hgp hd).mp hF,
    (chart_parent_pitch_iff hθ hp' hg hgp hd).mp hH⟩

/-- The actual marked area descent reduces the one-step divisor alternative to corner transport
and domino comparison. The inner equality needs corner transport only in the mixed branch. -/
theorem compare_chart_pair_of_corner_and_domino (corner : CornerComparisonStep)
    (domino : DominoComparisonStep) {χ θ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hp : χ.period = p) (hp' : θ.period = p)
    (hS : cellSchur χ.parent = cellSchur θ.parent) :
    cellSchur χ.ω.E = cellSchur θ.ω.E ∧
      (¬ SameInnerUpToTurn χ.ω.E θ.ω.E → ∃ g, g ∣ p ∧ 1 < g ∧ g < p ∧
        HasProperPitch χ.parent g ∧ HasProperPitch θ.parent g ∧
        HasProperPitch χ.ω.E g ∧ HasProperPitch θ.ω.E g) :=
  compare_chart_pair_of_corner_and_domino_at corner (fun C H => domino C H p) hχ hθ hp hp' hS

end SkewRestorationTensor
