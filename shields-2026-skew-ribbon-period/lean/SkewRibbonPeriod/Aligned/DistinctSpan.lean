/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.CellOnlyRealization
import SkewRibbonPeriod.Aligned.GenSpan
import SkewRibbonPeriod.Aligned.AlignedClosing
import SkewRibbonPeriod.Aligned.DistinctRealization
import SkewRibbonPeriod.Aligned.DistinctLeadingProof

/-!
# The span of the distinct-phase realization

Formalizes the clause "of span `R`" of `prop:distinct-realization` in
`shields-2026-skew-ribbon-period.tex` (`app:aligned`).

For a connected diagram the generator span of its function is its span: every generator occurring
in `s_J` has index at most `span J`, and `h_{span J}` occurs with degree one.  Hence a polynomial
of generator span `R` that is the function of a connected diagram, up to sign, is the function of
one of span `R`.

* `distinct_realization`: `DistinctRealization` with no remaining hypothesis;
* `genSpan_cellSchur`: `genSpan (cellSchur J) = span J` for a connected `J`;
* `span_of_canonical`: the span of a realizing diagram is the generator span of `P`;
* `distinct_realization_span`: `prop:distinct-realization` with the span clause.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- **`prop:distinct-realization`**, unconditionally: `lem:distinct-leading` is proved. -/
theorem distinct_realization : DistinctRealization :=
  distinct_realization_of_leading distinct_leading

/-- The generator span of the function of a connected diagram is its span. -/
theorem genSpan_cellSchur {J : Diagram} (hJ : IsConnectedSkew J) :
    genSpan (cellSchur J) = span J := by
  apply le_antisymm
  · refine genSpan_le fun k hk => ?_
    have hs := cellSchur_mem_smallGens hJ.1
    unfold smallGens at hs
    rw [mem_supported] at hs
    have := hs (show k ∈ ((cellSchur J).vars : Set ℕ+) from Finset.mem_coe.2 hk)
    simpa using this
  · rcases Nat.eq_zero_or_pos (span J) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hdeg := degreeOf_cellSchur_span hJ ⟨span J, hpos⟩ rfl
      have hmem : (⟨span J, hpos⟩ : ℕ+) ∈ (cellSchur J).vars :=
        mem_vars_iff_degreeOf_ne_zero.2 (fun h => one_ne_zero (hdeg.symm.trans h))
      exact le_genSpan hmem

/-- The span of a realizing diagram is the generator span of the polynomial it realizes. -/
theorem span_of_canonical {P : Lambda} {J : Diagram} (hJ : IsConnectedSkew J)
    (hP : P = cellSchur J ∨ P = -cellSchur J) : span J = genSpan P := by
  rcases hP with rfl | rfl
  · exact (genSpan_cellSchur hJ).symm
  · rw [genSpan_neg]; exact (genSpan_cellSchur hJ).symm

/-- **`prop:distinct-realization`, with the span clause.**  At distinct fine phases the polynomial
`P` of `prop:full-image` is, up to sign, the function of an actual connected diagram of span `R`. -/
theorem distinct_realization_span (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ)
    (P L : Lambda) (R : ℕ+) (hset : AlignedSetting n F H χ') (hyp : FullImageHyp F H χ χ' k b u)
    (hR : (R : ℕ) = k + b) (hdata : FullImageData χ χ' u P L R) (hdist : DistinctPhases χ'.ω) :
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = R ∧ (P = cellSchur J ∨ P = -cellSchur J) := by
  obtain ⟨J, hJ, hP⟩ := distinct_realization n F H χ χ' k b u P L R
    hset hyp hR hdata hdist
  exact ⟨J, hJ, by rw [span_of_canonical hJ hP, hdata.2.2.1], hP⟩

end SkewRibbonPeriod
