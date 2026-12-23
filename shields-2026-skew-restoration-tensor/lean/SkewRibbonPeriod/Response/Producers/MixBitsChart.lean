-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/MixBitsChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/MixBitsChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/MixBitsChart.lean (dependency closure of the cell admission)
import SkewGluing.Coding
import SkewRibbonPeriod.Geometry.CompositeCoding
import SkewRibbonPeriod.Response.Producers.CapBitsD
import SkewRibbonPeriod.Response.Producers.LineBits

/-!
# The bit facts of a mixed-(d) composite with a line outer

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, the complete coding table, mixed-(d) rows): the structure `MixBits`
holds for the composite `D ∘_ω E` of a case-(d) mark with a line outer `D` of at least two cells.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing SkewGluing.MarkedInner SkewRibbonPeriod

/-- The first-row class step at the residue `0` of the second block of a case-(d) composite is
one, when `t ≥ 1`. -/
theorem mix_classBitLo_bot {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalNonempty)
    (hD : IsConnectedSkew D) (hc : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) (ht : 1 ≤ t)
    (hM : 2 ≤ span D) :
    classBitLo ω.period (ω.mixLo D) (minContent D + 1) 0 = 1 := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hlt := h.phases_lt (Or.inr hc) hph
  have hspD := span_eq_of_isConnectedSkew hD
  have hmM : minContent D + 1 ≤ maxContent D := by omega
  have hv : ValidClass (minContent D) (maxContent D) ω.widthZ (minContent D + 1) 0 :=
    Or.inl ⟨by omega, hmM⟩
  have hv0 : ValidClass (minContent D) (maxContent D) ω.widthZ (minContent D) (ω.period - 1) :=
    Or.inl ⟨le_refl _, by omega⟩
  have he := D_end_singleton hD (x := minContent D) (Or.inl rfl)
  unfold classBitLo
  simp only [ite_true, add_sub_cancel_right]
  rw [mixLo_formula h hD hc hph (by omega) hv0, mixLo_formula h hD hc hph (le_refl _) hv]
  have F := mix_lo_data h hc hph (a := 1) (by omega) (by omega)
  have uc := h.upper_caps_H (h.attach.2.2.2 hc).2
  simp only [MarkedInner.dLo, MarkedInner.dHi, Int.zero_add] at uc
  obtain ⟨-, -, F3, -, -, F5, -⟩ := F
  obtain ⟨-, -, -, -, -, F36⟩ := F3
  simp only [Int.sub_self, Int.zero_add, Int.add_zero] at F5 F36
  have hp : (minContent D + 1) * ω.rowShift = minContent D * ω.rowShift + ω.rowShift := by ring
  unfold mixGLo profM profS
  simp only [add_sub_cancel_right, add_zero]
  split_ifs
  all_goals omega

/-- The first-row class step at the residue `w` of the last full block of a case-(d) composite is
zero, when `s < w`. -/
theorem mix_classBitLo_top {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalNonempty)
    (hD : IsConnectedSkew D) (hc : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    (hsw : s < ω.widthZ) (hM : 2 ≤ span D) :
    classBitLo ω.period (ω.mixLo D) (maxContent D) ω.widthZ = 0 := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hlt := h.phases_lt (Or.inr hc) hph
  have hspD := span_eq_of_isConnectedSkew hD
  have hmM : minContent D + 1 ≤ maxContent D := by omega
  have hv : ValidClass (minContent D) (maxContent D) ω.widthZ (maxContent D) ω.widthZ :=
    Or.inl ⟨by omega, le_refl _⟩
  have hv1 := validClass_pred hv
  have he := D_end_singleton hD (x := maxContent D) (Or.inr rfl)
  unfold classBitLo
  simp only [show ω.widthZ ≠ 0 by omega, ite_false]
  rw [mixLo_formula h hD hc hph (by omega) hv1, mixLo_formula h hD hc hph (by omega) hv]
  have F := mix_lo_data h hc hph (a := ω.widthZ) (by omega) (le_refl _)
  obtain ⟨-, -, F3, -, F4, F5, -⟩ := F
  obtain ⟨-, -, -, -, F35, -⟩ := F3
  unfold mixGLo profM profS
  split_ifs
  all_goals omega

/-- `MixBits` for a case-(d) legal nonempty mark and a connected outer line.  The interface bit is
`e = 0` for a row and `e = 1` for a column. -/
theorem mixBits_of_chart {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalNonempty)
    (hD : IsConnectedSkew D) (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    (hM : 2 ≤ span D) {e : ℤ}
    (hline : (IsRowDiagram D ∧ e = 0) ∨ (IsColumnDiagram D ∧ e = 1)) :
    MixBits (ω.compose D) ω.period ω.widthZ t s (span D) e := by
  have hmM : minContent D ≤ maxContent D := minContent_le (maxContent_mem hD.2.1)
  have hspD := span_eq_of_isConnectedSkew hD
  have hlt := h.phases_lt (Or.inr hcd) hph
  have hc := mix_classRows h hD hcd hph hlt
  have hmin := h.minContent_compose' hD
  have hN := h.span_compose_eq hD
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hω := h.1
  have hHP : ω.HasPhases s t := Or.inr ⟨h.2, hph⟩
  have hf : 2 ≤ ω.period := by omega
  have hpe := h.periodExcept_d hD hcd hph
  have hcaps := h.caps_d hD hcd hph
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hsp1 : ((span (ω.compose D) - 1 : ℕ) : ℤ) = (span (ω.compose D) : ℤ) - 1 := by
    have hm0 := mul_nonneg (by omega : (0 : ℤ) ≤ maxContent D - minContent D + 1)
      (by omega : (0 : ℤ) ≤ ω.period)
    have : 1 ≤ span (ω.compose D) := by omega
    omega
  have vM : ∀ a, ValidClass (minContent D) (maxContent D) ω.widthZ (maxContent D) a :=
    fun a => Or.inl ⟨hmM, le_refl _⟩
  have v1 : ValidClass (minContent D) (maxContent D) ω.widthZ (minContent D + 1) 0 :=
    Or.inl ⟨by omega, by omega⟩
  have bitint : ∀ j : ℤ, 1 ≤ j → j < (span D : ℤ) →
      wordA D j = e ∧ wordB D j = e := by
    intro j h1 h2
    rcases hline with ⟨hr, rfl⟩ | ⟨hcl, rfl⟩
    · exact wordA_row hD hr h1 h2
    · exact wordA_col hD hcl h1 h2
  have hhole := fun {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < span D) =>
    compose_holes hω hHP hD hf hj1 hj2
  refine ⟨?_, by omega, hw, hq, ⟨ht1, ht2⟩, ⟨hs1, hs2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hN, hspD]
  · intro x hx1 hx2 hxt hxs
    have := hpe.1 x (by
      simp only [Finset.mem_Icc]
      rw [hsp1, hd]; omega) (by simp [holesA, hcd, hd]; omega)
    rw [hd] at this; exact this.symm
  · intro x hx1 hx2
    have := hpe.2 x (by
      simp only [Finset.mem_Icc]
      rw [hsp1, hd]; omega) (by simp [holesB, hcd])
    rw [hd] at this; exact this.symm
  · exact hcaps.1
  · exact hcaps.2.1
  · exact hcaps.2.2.1
  · exact hcaps.2.2.2.1
  · exact hcaps.2.2.2.2.1
  · intro j hj1 hj2
    lift j to ℕ using (by omega)
    have hh := (hhole (j := j) (by omega) (by omega)).1 t (by simp [holesA, hcd])
    simp only [hcd, true_and, or_true, if_true] at hh
    rw [hh]; exact (bitint j (by omega) (by omega)).1
  · intro j hj1 hj2
    lift j to ℕ using (by omega)
    have hh := (hhole (j := j) (by omega) (by omega)).1 s (by simp [holesA, hcd])
    have hne : ¬ (s = t) := by omega
    simp only [hcd, hne, and_false, or_false, reduceCtorEq, if_false] at hh
    rw [hh, (bitint j (by omega) (by omega)).2]
  · intro hsw
    have hk : (span (ω.compose D) : ℤ) - ω.period =
        (maxContent D - minContent D) * ω.period + ω.widthZ := by rw [hN]; ring
    rw [hc.wordA_class' hmin hk (by omega) hq (vM _) (fun h0 => by omega)]
    exact mix_classBitLo_top h hD hcd hph hsw hM
  · exact hcaps.2.2.2.2.2
  · intro ht0
    have hk : ω.period = ((minContent D + 1) - minContent D) * ω.period + 0 := by ring
    rw [hc.wordA_class' hmin hk (by omega) (by omega) v1 (fun h0 => by omega)]
    exact mix_classBitLo_bot h hD hcd hph (by omega) hM
  · rcases hline with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

end SkewRibbonPeriod.Response
