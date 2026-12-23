-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HighFromSmall.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HighFromSmall.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HighFromSmall.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.TemplateSum
import SkewRibbonPeriod.Main.FilterWindows.PZero

/-!
# The scalar high equations of a two-ended template from the small sum

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `prop:clocks`, `eq:cap-high`, `eq:complementary`).

For an actual ordinary template with both ends present, the scalar high equations `ConstHighBoth`
follow from the sum identity `template_sum_zero` once the sum of the constant coefficients of the
two return numerators is `O(ν⁻¹)` (`TemplateSmall`, the Boolean limit at `e_R = e_L = 0`) and the
larger chart is ordinary (`zero_at_p_source`): the quotients of the return numerators by the cap
series exist because the cap series have constant coefficient one (`exists_quotient`), and carry the
constant coefficients of the numerators.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- **A quotient of a power series by a series of constant coefficient one.** -/
theorem exists_quotient {K : Type*} [Field K] (N l : PowerSeries K)
    (hl : PowerSeries.constantCoeff l = 1) :
    ∃ Tq : PowerSeries K, Tq * l = N ∧ PowerSeries.coeff 0 Tq = PowerSeries.coeff 0 N := by
  have hne : PowerSeries.constantCoeff l ≠ 0 := by rw [hl]; exact one_ne_zero
  refine ⟨N * l⁻¹, by rw [mul_assoc, mul_comm l⁻¹ l, PowerSeries.mul_inv_cancel _ hne, mul_one], ?_⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, PowerSeries.constantCoeff_inv, hl, inv_one, mul_one]

section Both

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **`ConstHighBoth` from the small sum.**  For an actual template with both ends, if the sum of
the constant coefficients of the return numerators of every projection pair is `O(ν⁻¹)`, the
scalar high equations hold. -/
theorem constHighBoth_of_small (x : CapCtx c A B g L r σ τ) (hχ : ¬ χ.ω.case.IsMixed)
    (S : Diagram) (hS : S = F ∨ S = antitranspose F) (hz : ClockZero S B g L σ τ)
    (T : CapTemplate) (d : ActualBase S r A g σ τ T) {hc : T.c ∈ T.I₀}
    {hc' : T.reflectT.c ∈ T.reflectT.I₀}
    (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (hsm : ∀ y yR yL yLR : ℤ → HahnSeries ℤ LamK,
      (capSetup T d.hA.up hc).IsProj (ProjSetup.capRhs T.c) y →
      (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ
        hCZ).IsProj ((capSetup T d.hA.up hc).capResidual T.c y) yR →
      (capSetup T.reflectT (T.reflectT_activeUp d.hA) hc').IsProj
        (ProjSetup.capRhs T.reflectT.c) yL →
      (coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).IsProj
      ((capSetup T.reflectT (T.reflectT_activeUp d.hA) hc').capResidual T.reflectT.c yL) yLR →
      Small 1 (PowerSeries.coeff 0 ((coreSetup T
          (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer
          T.c yR) +
      PowerSeries.coeff 0 ((coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        T.reflectT.c yLR))) :
    ConstHighBoth T d.hA hc hc'
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ hIZ' hCZ' := by
  intro y yR yL yLR h1 h2 h3 h4
  obtain ⟨alp, hWp⟩ := zero_at_p_source c hχ x.hDl S hS
  rw [x.hpA] at hWp
  have hsum := template_sum_zero x S hS _ alp hz hWp T d hIZ hCZ hIZ' hCZ' y yR yL yLR h1 h2 h3 h4
    (hsm y yR yL yLR h1 h2 h3 h4)
  obtain ⟨TR, hTR, hTR0⟩ := exists_quotient _ _ ((capSetup T d.hA.up hc).capL_const y
    (capSetup_rows_lt T d.hA.up hc))
  obtain ⟨TL, hTL, hTL0⟩ := exists_quotient _ _
    ((capSetup T.reflectT (T.reflectT_activeUp d.hA) hc').capL_const yL
      (capSetup_rows_lt T.reflectT (T.reflectT_activeUp d.hA) hc'))
  refine ⟨TR, TL, hTR, hTL, scalarHigh_iff.mpr ?_⟩
  rw [hTR0, hTL0]
  exact hsum

end Both

end SkewRibbonPeriod
