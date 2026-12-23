-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/QuotientResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/QuotientResidue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/QuotientResidue.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.QuotientLiteral
import SkewRibbonPeriod.Aligned.LiftSection.ResidueCore

/-!
# The residue data of a list-level core quotient

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): "The core lists on this residue are exactly
`q X_{J₀} + ρ`".

If the lists of `E` divisible by `q` are `q` times the lists of a connected `J` of span `R`, and `E`
has span `R q`, then `ResidueData q R J₀ E` holds for the zero-free core `J₀` of `J`: a residue
entry is a common beta, or `q` times a list entry of the core; and the core entries are in the
lists of `E` and off the other list.  Composed with `class_quotient_lists` this is the residue data
of the capped core quotient at an empty fine mark.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **Residue data from a list-level quotient.** -/
theorem ResidueData.of_listQuot {q R : ℕ} {J E : Diagram} (hq : 0 < q) (hJ : IsConnectedSkew J)
    (hspanJ : span J = R) (hE : IsConnectedSkew E) (hspanE : span E = R * q)
    (h : ListQuot E q J) : ResidueData q R (coreDiagram J) E := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨hq, coreDiagram_isConnectedSkew hJ, ?_, hE, hspanE, ?_, ?_, ?_, ?_⟩
  · rw [span_coreDiagram hJ, hspanJ]
  · intro x hx hd
    obtain ⟨x', hx', rfl⟩ := (h.1 x).1 ⟨hx, hd⟩
    by_cases hy : x' ∈ betaY J
    · exact Or.inl ((h.2 _).2 ⟨x', hy, rfl⟩).1
    · right
      refine ⟨x', ?_, rfl⟩
      rw [betaX_coreDiagram hJ]
      exact Finset.mem_sdiff.2 ⟨hx', hy⟩
  · intro y hy hd
    obtain ⟨y', hy', rfl⟩ := (h.2 y).1 ⟨hy, hd⟩
    by_cases hx : y' ∈ betaX J
    · exact Or.inl ((h.1 _).2 ⟨y', hx, rfl⟩).1
    · right
      refine ⟨y', ?_, rfl⟩
      rw [betaY_coreDiagram hJ]
      exact Finset.mem_sdiff.2 ⟨hy', hx⟩
  · intro x' hx'
    rw [betaX_coreDiagram hJ] at hx'
    obtain ⟨hx, hy⟩ := Finset.mem_sdiff.1 hx'
    refine ⟨((h.1 _).2 ⟨x', hx, rfl⟩).1, fun hmem => hy ?_⟩
    obtain ⟨y', hy', e⟩ := (h.2 _).1 ⟨hmem, ⟨x', rfl⟩⟩
    rwa [mul_left_cancel₀ hq0 e]
  · intro y' hy'
    rw [betaY_coreDiagram hJ] at hy'
    obtain ⟨hy, hx⟩ := Finset.mem_sdiff.1 hy'
    refine ⟨((h.2 _).2 ⟨y', hy, rfl⟩).1, fun hmem => hx ?_⟩
    obtain ⟨x', hx', e⟩ := (h.1 _).1 ⟨hmem, ⟨y', rfl⟩⟩
    rwa [mul_left_cancel₀ hq0 e]

/-- **The residue data of the class quotient at an empty fine mark.**  Under the hypotheses of
`prop:class-quotient` with `w_f = 0`, the source `E = χ₁.ω.E` carries `ResidueData` for the core
`J₀` of a connected `J` of span `k + b`. -/
theorem class_quotient_residueData {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart} {k b : ℕ}
    (H : QuotientHyp n χ₁ χ₂ k b) (h0 : χ₂.ω.width = 0) :
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = k + b ∧
      ListQuot χ₁.ω.E χ₂.period J ∧
      ResidueData χ₂.period.toNat (k + b) (coreDiagram J) χ₁.ω.E := by
  obtain ⟨J, hJc, hs, hL⟩ := class_quotient_lists hJ H
  have hL := hL h0
  refine ⟨J, hJc, hs, hL, ?_⟩
  have hqZ : (χ₂.period.toNat : ℤ) = χ₂.period := H.proper₂.period_toNat
  have hq : 0 < χ₂.period.toNat := by
    have := H.proper₂.two_le_period; omega
  have hspan : (span χ₁.ω.E : ℤ) = ((k + b) * χ₂.period.toNat : ℕ) := by
    rw [H.span_E h0]; push_cast; rw [hqZ]
  refine ResidueData.of_listQuot hq hJc hs H.proper₁.2.2.2.1.1 (by exact_mod_cast hspan) ?_
  rwa [← hqZ] at hL

end SkewRibbonPeriod
