-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/OrdBitsChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/OrdBitsChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/OrdBitsChart.lean (dependency closure of the cell admission)
import SkewGluing.Coding
import SkewRibbonPeriod.Geometry.CompositeCoding
import SkewRibbonPeriod.Response.Producers.CapBitsA
import SkewRibbonPeriod.Response.Producers.LineBits

/-!
# The bit facts of an ordinary-(a) composite with a line outer

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `lem:phase-confinement`'s coding substitution and the complete
coding table): the structure `OrdBits` holds for the composite `D ∘_ω E` of an ordinary-(a) mark
with a line outer `D` of at least two cells.

The periodicity comes from `shields-2026-skew-gluing.tex#eq:gluing-holes`, the cap bits from
`shields-2026-skew-gluing.tex#eq:gluing-caps`, the interface bits from the coding table of the
composite read on the line outer, and the native bits of `E` at the residues `0` and `w` from
the class formulas.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing SkewGluing.MarkedInner SkewRibbonPeriod

/-- `OrdBits` for an ordinary-(a) legal nonempty mark and a connected outer line.  The interface
bits are `ea = eb = 0` for a row and `ea = eb = 1` for a column. -/
theorem ordBits_of_chart {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalNonempty)
    (hD : IsConnectedSkew D) (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t)
    (hM : 2 ≤ span D) {ea eb : ℤ}
    (hline : (IsRowDiagram D ∧ ea = 0 ∧ eb = 0) ∨ (IsColumnDiagram D ∧ ea = 1 ∧ eb = 1)) :
    OrdBits (ω.compose D) ω.period ω.widthZ t s (span D) ea eb := by
  have hmix : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hca]
  have hz := (ordT_eq_zero_iff hmix).mpr hca
  have hmM : minContent D ≤ maxContent D := minContent_le (maxContent_mem hD.2.1)
  have hspD := span_eq_of_isConnectedSkew hD
  have hc := ord_classRows h hD hmix
  have hmin := h.minContent_compose' hD
  have hN := h.span_compose_eq hD
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hω := h.1
  have hHP : ω.HasPhases s t := Or.inr ⟨h.2, hph⟩
  have hf : 2 ≤ ω.period := by omega
  have hpe := h.periodExcept_ordinary hD hmix hph
  have hcaps := h.caps_a hD hca hph
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hsp1 : ((span (ω.compose D) - 1 : ℕ) : ℤ) = (span (ω.compose D) : ℤ) - 1 := by
    have hm0 := mul_nonneg (by omega : (0 : ℤ) ≤ maxContent D - minContent D + 1)
      (by omega : (0 : ℤ) ≤ ω.period)
    have : 1 ≤ span (ω.compose D) := by omega
    omega
  have hdata := ord_data h hmix hph (a := ω.widthZ) (by omega) (le_refl _)
  have cl := ord_caps_lo h hD hmix hph
  have vm : ∀ a, ValidClass (minContent D) (maxContent D) ω.widthZ (minContent D) a :=
    fun a => Or.inl ⟨le_refl _, hmM⟩
  have vM : ∀ a, ValidClass (minContent D) (maxContent D) ω.widthZ (maxContent D) a :=
    fun a => Or.inl ⟨hmM, le_refl _⟩
  have v1 : ValidClass (minContent D) (maxContent D) ω.widthZ (minContent D + 1) 0 :=
    Or.inl ⟨by omega, by omega⟩
  have bitint : ∀ j : ℤ, 1 ≤ j → j < (span D : ℤ) →
      wordA D j = ea ∧ wordB D j = eb := by
    intro j h1 h2
    rcases hline with ⟨hr, rfl, rfl⟩ | ⟨hcl, rfl, rfl⟩
    · exact wordA_row hD hr h1 h2
    · exact wordA_col hD hcl h1 h2
  have hhole := fun {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < span D) =>
    compose_holes hω hHP hD hf hj1 hj2
  have dA := hdata.2.2.2.2.2.2.2 rfl
  have d5 := hdata.2.2.2.2.1 hz
  have hexA : ∀ a : ℤ, a ≠ t → (ω.ordT = 0 → a ≠ t) ∧ (ω.ordT = 1 → a ≠ s) :=
    fun a ha => ⟨fun _ => ha, fun h1 => by omega⟩
  have hexB : ∀ a : ℤ, a ≠ s → (ω.ordT = 0 → a ≠ s) ∧ (ω.ordT = 1 → a ≠ t) :=
    fun a ha => ⟨fun _ => ha, fun h1 => by omega⟩
  refine ⟨?_, by omega, hw, hq, ⟨ht1, ht2⟩, ⟨hs1, hs2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hN, hspD]
  · intro x hx1 hx2 hxt
    have := hpe.1 x (by
      simp only [Finset.mem_Icc]
      rw [hsp1, hd]; omega) (by simpa [holesA, hca, hd] using hxt)
    rw [hd] at this; exact this.symm
  · intro x hx1 hx2 hxs
    have := hpe.2 x (by
      simp only [Finset.mem_Icc]
      rw [hsp1, hd]; omega) (by simpa [holesB, hca, hd] using hxs)
    rw [hd] at this; exact this.symm
  · exact hcaps.1
  · exact hcaps.2.1
  · exact hcaps.2.2.1
  · exact hcaps.2.2.2
  · intro j hj1 hj2
    lift j to ℕ using (by omega)
    have hh := (hhole (j := j) (by omega) (by omega)).1 t (by simp [holesA, hca])
    simp only [hca, true_or, if_true] at hh
    rw [hh]; exact (bitint j (by omega) (by omega)).1
  · intro j hj1 hj2
    lift j to ℕ using (by omega)
    have hh := (hhole (j := j) (by omega) (by omega)).2 s (by simp [holesB, hca])
    simp only [hca, true_or, if_true] at hh
    rw [hh]; exact (bitint j (by omega) (by omega)).2
  · -- topA
    have hk : (span (ω.compose D) : ℤ) - ω.period =
        (maxContent D - minContent D) * ω.period + ω.widthZ := by rw [hN]; ring
    rw [hc.wordA_class' hmin hk (by omega) hq (vM _) (fun h0 => by omega),
      ord_classBitLo h hD hmix hph (by omega) hq (vM _) (fun h0 => by omega)
        (hexA _ (by omega)), if_neg (by omega)]
    have := (dA.1 hz).2.1
    omega
  · -- topB
    intro hsw
    have hk : (span (ω.compose D) : ℤ) - ω.period =
        (maxContent D - minContent D) * ω.period + ω.widthZ := by rw [hN]; ring
    rw [hc.wordB_class' hmin hk (by omega) hq (vM _) (fun h0 => by omega),
      ord_classBitHi h hD hmix hph (by omega) hq (vM _) (fun h0 => by omega)
        (hexB _ (by omega)), if_neg (by omega)]
    have h1 := (dA.1 hz).2.2
    have h2 := (d5.2.2.1 (by omega))
    omega
  · -- botB
    have hk : ω.period = ((minContent D + 1) - minContent D) * ω.period + 0 := by ring
    rw [hc.wordB_class' hmin hk (by omega) (by omega) v1 (fun h0 => by omega),
      ord_classBitHi h hD hmix hph (by omega) (by omega) v1 (fun h0 => by omega) (hexB _ (by omega)),
      if_pos rfl]
  · -- botA
    intro ht0
    have hk : ω.period = ((minContent D + 1) - minContent D) * ω.period + 0 := by ring
    rw [hc.wordA_class' hmin hk (by omega) (by omega) v1 (fun h0 => by omega),
      ord_classBitLo h hD hmix hph (by omega) (by omega) v1 (fun h0 => by omega) (hexA _ (by omega)),
      if_pos rfl]
  · rcases hline with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp
  · rcases hline with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp

end SkewRibbonPeriod.Response
