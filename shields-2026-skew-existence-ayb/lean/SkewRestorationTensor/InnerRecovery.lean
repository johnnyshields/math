/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/InnerRecovery.lean (cited tensor)
import SkewMarkedFactor.DiscreteMixedRecovery

/-!
# Inner recovery from equal marked parents

The inner Schur equality, mark-type comparison, and mixed phase equality used in
`lem:selectors`. The ordinary branch does not require discreteness.
-/

namespace SkewRestorationTensor

open SkewGluing SkewMarkedFactor

private theorem readout_legal {χ : Chart} (h : χ.IsProperLegal) : χ.IsProperReadoutLegal :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.readoutLegal⟩

private theorem parent_schur_eq {F H : Diagram} {χ ψ : Chart}
    (hF : χ.IsChartOf F) (hH : ψ.IsChartOf H) (h : cellSchur F = cellSchur H) :
    cellSchur χ.parent = cellSchur ψ.parent := by
  obtain ⟨t, ht⟩ := hF
  obtain ⟨u, hu⟩ := hH
  rwa [ht, hu, cellSchur_translate, cellSchur_translate] at h

/-- For a supplied ordinary chart the inner Schur equality holds without a restriction on the
interior of the outer. -/
theorem ordinary_chart_inner_schur_eq {F H : Diagram} {χ ψ : Chart}
    (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal) (hF : χ.IsChartOf F) (hH : ψ.IsChartOf H)
    (hp : χ.period = ψ.period) (hs : cellSchur F = cellSchur H) (ho : ¬ χ.ω.case.IsMixed) :
    cellSchur χ.ω.E = cellSchur ψ.ω.E :=
  (ordinary_inner_eq_at_period ⟨readout_legal hχ, ho⟩ (readout_legal hψ)
    (parent_schur_eq hF hH hs).symm hp.symm).symm

/-- Equal parents at one pitch and a discrete source interior give equal inner functions and
matching mark types. The mixed phase difference is compared in the positive-phase reading. -/
theorem discrete_chart_inner_recovery {F H : Diagram} {χ ψ : Chart}
    (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal) (hF : χ.IsChartOf F) (hH : ψ.IsChartOf H)
    (hp : χ.period = ψ.period) (hs : cellSchur F = cellSchur H) (hI : DiscreteInterior χ.D) :
    cellSchur χ.ω.E = cellSchur ψ.ω.E ∧ (χ.ω.case.IsMixed ↔ ψ.ω.case.IsMixed) ∧
      (χ.ω.case.IsMixed → ∀ ⦃s t s' t' : ℤ⦄,
        χ.ω.dForm.IsPhases s t → ψ.ω.dForm.IsPhases s' t' → s - t = s' - t') := by
  have hS := parent_schur_eq hF hH hs
  obtain ⟨htype, heq⟩ := discrete_inner_eq_at_period (readout_legal hχ) (readout_legal hψ)
    hI hS.symm hp.symm
  refine ⟨heq.symm, htype, ?_⟩
  intro hm s t s' t' ha hb
  exact (mixed_factor_recovery_discrete hχ.2.2.2 hψ.2.2.2 hm (htype.mp hm)
    hχ.1 hψ.1 hI ha hb hp hS).2.2.2.1

/-- The two supplied charts have equal inner functions once corner transport reduces any
nondiscrete mixed outer to a smaller pair with the same marks. The ordinary and discrete
branches are discharged by actual inner recovery, not induction inputs. -/
theorem chart_inner_schur_eq_of_mixed_corner
    (corner : ∀ χ ψ : Chart, χ.IsProperLegal → ψ.IsProperLegal → χ.period = ψ.period →
      cellSchur χ.parent = cellSchur ψ.parent → χ.ω.case.IsMixed → ¬ DiscreteInterior χ.D →
      ∃ χ' ψ' : Chart, χ'.IsProperLegal ∧ ψ'.IsProperLegal ∧
        χ'.ω = χ.ω ∧ ψ'.ω = ψ.ω ∧ cellSchur χ'.parent = cellSchur ψ'.parent ∧
        χ'.parent.card < χ.parent.card)
    {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hp : χ.period = ψ.period) (hs : cellSchur χ.parent = cellSchur ψ.parent) :
    cellSchur χ.ω.E = cellSchur ψ.ω.E := by
  have go : ∀ (n : ℕ) (C H : Chart), C.parent.card = n → C.IsProperLegal → H.IsProperLegal →
      C.period = H.period → cellSchur C.parent = cellSchur H.parent →
        cellSchur C.ω.E = cellSchur H.ω.E := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro C H harea hC hH hp' hS
      have hc : C.IsChartOf C.parent := ⟨0, translate_zero.symm⟩
      have hh : H.IsChartOf H.parent := ⟨0, translate_zero.symm⟩
      by_cases hM : C.ω.case.IsMixed
      · by_cases hI : DiscreteInterior C.D
        · exact (discrete_chart_inner_recovery hC hH hc hh hp' hS hI).1
        · obtain ⟨C', H', hc', hh', hωC, hωH, hS', hlt⟩ := corner C H hC hH hp' hS hM hI
          have hp'' : C'.period = H'.period := by
            unfold Chart.period at hp' ⊢
            rw [hωC, hωH, hp']
          rw [← hωC, ← hωH]
          exact ih _ (hlt.trans_eq harea) C' H' rfl hc' hh' hp'' hS'
      · exact ordinary_chart_inner_schur_eq hC hH hc hh hp' hS hM
  exact go _ χ ψ rfl hχ hψ hp hs

end SkewRestorationTensor
