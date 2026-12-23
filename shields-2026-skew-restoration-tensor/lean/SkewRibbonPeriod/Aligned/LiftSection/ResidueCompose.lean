-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/ResidueCompose.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/ResidueCompose.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/ResidueCompose.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.ResidueCore

/-!
# The residue class of the beta lists of an empty composite

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): for a legal empty mark `ω` of period `q` and a connected
diagram `D`, the entries of `X_{ω ∘ D}` divisible by `q` are exactly `q X_D`, and likewise for the
lower list (`residue_betaX_compose`, `residue_betaY_compose`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

/-- **The residue class of the upper list of an empty composite.** -/
theorem residue_betaX_compose (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) (x : ℤ) :
    (x ∈ betaX (ω.compose D) ∧ ω.period ∣ x) ↔ ∃ x' ∈ betaX D, x = ω.period * x' := by
  have hE : IsConnectedSkew (ω.compose D) := h.1.isConnectedSkew_compose hD
  have hp := h.period_pos
  have hpc := h.1.period_toNat_cast
  have hspan := span_compose_empty h hD
  have hspanZ : (span (ω.compose D) : ℤ) = span D * ω.period := by
    rw [hspan]; push_cast; rw [hpc]
  have hDpos : 1 ≤ (span D : ℤ) := span_pos hD
  rw [betaX_iff_word hE]
  constructor
  · rintro ⟨hx, k, rfl⟩
    rcases hx with hx | ⟨h1, h2, h3⟩
    · refine ⟨span D, (betaX_iff_word hD _).2 (Or.inl rfl), ?_⟩
      rw [hspanZ] at hx; nlinarith
    · rw [hspanZ] at h2
      have hk1 : 1 ≤ k := by nlinarith
      have hk2 : k < span D := by nlinarith
      refine ⟨k, (betaX_iff_word hD _).2 (Or.inr ⟨hk1, hk2, ?_⟩), rfl⟩
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      have := (word_compose_empty_join h hD (j := j) (by omega) (by omega)).2
      have e : ((j * ω.period.toNat : ℕ) : ℤ) = ω.period * j := by push_cast; rw [hpc]; ring
      rw [e] at this
      rw [← this]; exact h3
  · rintro ⟨x', hx', rfl⟩
    refine ⟨?_, x', by ring⟩
    rcases (betaX_iff_word hD _).1 hx' with rfl | ⟨h1, h2, h3⟩
    · left; rw [hspanZ]; ring
    · right
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, x' = j := ⟨x'.toNat, by omega⟩
      have := (word_compose_empty_join h hD (j := j) (by omega) (by omega)).2
      have e : ((j * ω.period.toNat : ℕ) : ℤ) = ω.period * j := by push_cast; rw [hpc]; ring
      rw [e] at this
      refine ⟨by nlinarith, ?_, by rw [this]; exact h3⟩
      rw [hspanZ]; nlinarith

/-- **The residue class of the lower list of an empty composite.** -/
theorem residue_betaY_compose (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) (y : ℤ) :
    (y ∈ betaY (ω.compose D) ∧ ω.period ∣ y) ↔ ∃ y' ∈ betaY D, y = ω.period * y' := by
  have hE : IsConnectedSkew (ω.compose D) := h.1.isConnectedSkew_compose hD
  have hp := h.period_pos
  have hpc := h.1.period_toNat_cast
  have hspan := span_compose_empty h hD
  have hspanZ : (span (ω.compose D) : ℤ) = span D * ω.period := by
    rw [hspan]; push_cast; rw [hpc]
  have hDpos : 1 ≤ (span D : ℤ) := span_pos hD
  rw [betaY_iff_word hE]
  constructor
  · rintro ⟨hy, k, rfl⟩
    rcases hy with hy | ⟨h1, h2, h3⟩
    · exact ⟨0, (betaY_iff_word hD _).2 (Or.inl rfl), by nlinarith⟩
    · rw [hspanZ] at h2
      have hk1 : 1 ≤ k := by nlinarith
      have hk2 : k < span D := by nlinarith
      refine ⟨k, (betaY_iff_word hD _).2 (Or.inr ⟨hk1, hk2, ?_⟩), rfl⟩
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      have := (word_compose_empty_join h hD (j := j) (by omega) (by omega)).1
      have e : ((j * ω.period.toNat : ℕ) : ℤ) = ω.period * j := by push_cast; rw [hpc]; ring
      rw [e] at this
      rw [← this]; exact h3
  · rintro ⟨y', hy', rfl⟩
    refine ⟨?_, y', by ring⟩
    rcases (betaY_iff_word hD _).1 hy' with rfl | ⟨h1, h2, h3⟩
    · left; ring
    · right
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, y' = j := ⟨y'.toNat, by omega⟩
      have := (word_compose_empty_join h hD (j := j) (by omega) (by omega)).1
      have e : ((j * ω.period.toNat : ℕ) : ℤ) = ω.period * j := by push_cast; rw [hpc]; ring
      rw [e] at this
      refine ⟨by nlinarith, ?_, by rw [this]; exact h3⟩
      rw [hspanZ]; nlinarith

end SkewRibbonPeriod
