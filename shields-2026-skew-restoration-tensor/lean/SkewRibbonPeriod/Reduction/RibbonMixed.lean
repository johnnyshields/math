-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RibbonMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RibbonMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RibbonMixed.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonComposite

/-!
# The corner law for a mixed mark with a row outer

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:coprime-exit`: "if it is positive and `D` is a row, then `F` itself is a
ribbon by the corner law"), for the mixed attachment cases.

In case (d) with a ribbon inner, both tail displacements vanish, so on a row outer the first row of
every diagonal class of the composite equals its last row.  Case (c) is the rotation of case (d).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem interior_rotate_eq_empty {X : Diagram} (h : interior X = ∅) :
    interior (SkewGluing.rotate X) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  unfold interior at hx
  simp only [Finset.mem_filter, mem_rotate] at hx
  have : -x - eCell ∈ interior X := by
    unfold interior
    simp only [Finset.mem_filter]
    refine ⟨?_, by simpa using hx.1⟩
    have e : -x - eCell = -(x + eCell) := by abel
    rw [e]; exact hx.2
  rw [h] at this; simp at this

theorem isRowDiagram_rotate {D : Diagram} (h : IsRowDiagram D) :
    IsRowDiagram (SkewGluing.rotate D) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨-r, fun x hx => ?_⟩
  have := hr _ (mem_rotate.mp hx)
  simp only [Prod.fst_neg] at this
  omega

/-- **Case (d).**  A ribbon composed with a positive case-(d) mark on a ribbon inner, along a row,
is a ribbon. -/
theorem ribbon_compose_row_d {ω : MarkedInner} (h : ω.IsLegalNonempty) (hc : ω.case = .d)
    (hE : interior ω.E = ∅) {D : Diagram} (hD : IsConnectedSkew D) (hrow : IsRowDiagram D) :
    interior (ω.compose D) = ∅ := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hEc := h.1.1.1
  have hspE := h.1.1.span_eq
  have hcE := h.1.1.contents_eq
  obtain ⟨s, t, hph⟩ := h.exists_phases
  have hlt : t < s := h.phases_lt (Or.inr hc) hph
  obtain ⟨r0, hr0⟩ := hrow
  have hwz : (ω.width : ℤ) = ω.widthZ := rfl
  have sing : ∀ a : ℤ, 0 ≤ a → a ≤ ω.period + ω.widthZ - 1 → ω.lo a = ω.hi a := by
    intro a h0 h1
    unfold lo hi
    apply diag_singleton_of_ribbon hEc hE
    rw [hcE, Finset.mem_Icc]; omega
  have hdiag : ∀ J, minContent D ≤ J → J ≤ maxContent D → diagLo D J = diagHi D J := by
    intro J h1 h2
    have hm : J ∈ contents D := by
      rw [(isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff]; exact ⟨h1, h2⟩
    have e1 := hr0 _ (diagLo_mem hm)
    have e2 := hr0 _ (diagHi_mem hm)
    simp only at e1 e2
    omega
  have hO : ∀ J, minContent D ≤ J → J ≤ maxContent D → ω.oRowLo D J = J * ω.rowShift := by
    intro J h1 h2
    simp [oRowLo, hc, hdiag J h1 h2]
  -- both tail displacements vanish
  have hshift : ∀ a : ℤ, 0 ≤ a → a ≤ ω.widthZ - 1 →
      ω.lo (a + ω.period) = ω.rowShift + ω.hi a := by
    intro a h0 h1
    have f := d_E_facts h hc hph h0 h1
    have e := sing a h0 (by omega)
    have e' := sing (a + ω.period) (by omega) (by omega)
    unfold dHi at f
    omega
  refine interior_eq_empty_of_classRows (mix_classRows h hD hc hph hlt) ?_
  intro J a ha0 haq hv
  have hsa : ω.lo a = ω.hi a := sing a ha0 (by omega)
  unfold mixLo mixHi
  by_cases hJ : minContent D ≤ J ∧ J ≤ maxContent D
  · simp only [hJ, and_self, ite_true]
    have r1 := hO J hJ.1 hJ.2
    by_cases hov : a < ω.widthZ ∧ minContent D ≤ J - 1 ∧ J - 1 ≤ maxContent D
    · simp only [hov, and_self, ite_true]
      have r2 := hO (J - 1) hov.2.1 hov.2.2
      have hs := hshift a ha0 (by omega)
      have hdd : diagHi D (J - 1) = diagHi D J := by
        have hm1 : J - 1 ∈ contents D := by
          rw [(isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff]; exact ⟨hov.2.1, hov.2.2⟩
        have hm : J ∈ contents D := by
          rw [(isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff]; exact ⟨hJ.1, hJ.2⟩
        have e1 := hr0 _ (diagHi_mem hm1)
        have e2 := hr0 _ (diagHi_mem hm)
        simp only at e1 e2
        omega
      simp only [hdd, sub_self, zero_ne_one, and_false, ite_false]
      have e : (J - 1) * ω.rowShift = J * ω.rowShift - ω.rowShift := by ring
      rw [r1, r2, e]
      omega
    · simp only [hov, ite_false]
      rw [r1]
      omega
  · simp only [hJ, ite_false]
    have hv' : J = maxContent D + 1 ∧ a < ω.widthZ := by
      unfold ValidClass at hv; omega
    have hmM : minContent D ≤ maxContent D := minContent_le (maxContent_mem hD.2.1)
    have r2 := hO (J - 1) (by omega) (by omega)
    have hs := hshift a ha0 (by omega)
    have e : (J - 1) * ω.rowShift = J * ω.rowShift - ω.rowShift := by ring
    rw [r2, e]
    omega

/-- **Mixed marks.**  A ribbon composed with a positive mixed mark on a ribbon inner, along a row,
is a ribbon. -/
theorem ribbon_compose_row_mixed {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hmix : ω.case.IsMixed) (hE : interior ω.E = ∅) {D : Diagram} (hD : IsConnectedSkew D)
    (hrow : IsRowDiagram D) : interior (ω.compose D) = ∅ := by
  rcases hmix with hc | hd
  · have hr : ω.rotate.case = .d := by rw [rotate_case, hc]; rfl
    have hE' : interior ω.rotate.E = ∅ := interior_rotate_eq_empty hE
    have := ribbon_compose_row_d h.rotate hr hE' (isConnectedSkew_rotate hD)
      (isRowDiagram_rotate hrow)
    rw [rotate_compose hD.2.1] at this
    have h2 := interior_rotate_eq_empty this
    rwa [SkewGluing.rotate_rotate] at h2
  · exact ribbon_compose_row_d h hd hE hD hrow

/-- Any positive mark, ordinary or mixed. -/
theorem ribbon_compose_row_any {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hE : interior ω.E = ∅) {D : Diagram} (hD : IsConnectedSkew D) (hrow : IsRowDiagram D) :
    interior (ω.compose D) = ∅ := by
  by_cases hmix : ω.case.IsMixed
  · exact ribbon_compose_row_mixed h hmix hE hD hrow
  · exact ribbon_compose_row_ord h hmix hE hD hrow

/-- **`prop:coprime-exit`, positive mark (ordinary or mixed) with a row outer.** -/
theorem comparison_false_row_outer_any (hR : RibbonPeriodAgreement) {n : ℕ} {F H : Diagram}
    {χ χ' : Chart} (c : Comparison n F H χ χ') (hE : interior χ.ω.E = ∅)
    (hW : χ.ω.IsLegalNonempty) (hrow : IsRowDiagram χ.D) : False := by
  obtain ⟨t, ht⟩ := c.minF.2.1
  refine comparison_false_of_ribbon hR c ?_
  rw [ht]
  exact (interior_translate_eq_empty t).2 (ribbon_compose_row_any hW hE c.minF.1.1 hrow)

end SkewRibbonPeriod
