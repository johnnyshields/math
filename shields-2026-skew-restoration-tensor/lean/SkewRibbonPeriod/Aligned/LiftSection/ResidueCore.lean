-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/ResidueCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/ResidueCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/ResidueCore.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.SourceLists
import SkewRibbonPeriod.Core.CoreDiagram
import SkewRibbonPeriod.Empty.SeamWords

/-!
# The beta lists of the zero-free core

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): the core of a connected diagram deletes exactly the
common betas.

For a connected diagram `E`, the zero-free core `coreDiagram E` has the lists
`X_E ∖ Y_E` and `Y_E ∖ X_E` (`betaX_coreDiagram`, `betaY_coreDiagram`), so that
`X_E = X_{E₀} ⊔ (X_E ∩ Y_E)` and `Y_E = Y_{E₀} ⊔ (X_E ∩ Y_E)`
(`betaX_eq_core_union`, `betaY_eq_core_union`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem betaX_iff_word {S : Diagram} (hS : IsConnectedSkew S) (x : ℤ) :
    x ∈ betaX S ↔ x = span S ∨ (1 ≤ x ∧ x < span S ∧ wordB S x = 1) :=
  mem_xi_iff_word hS x

theorem betaY_iff_word {S : Diagram} (hS : IsConnectedSkew S) (y : ℤ) :
    y ∈ betaY S ↔ y = 0 ∨ (1 ≤ y ∧ y < span S ∧ wordA S y = 1) :=
  mem_zeta_iff_word hS y

theorem wordA_coreDiagram {S : Diagram} (hS : IsConnectedSkew S) {k : ℕ} (h1 : 1 ≤ k)
    (h2 : k < span S) : wordA (coreDiagram S) (k : ℤ) = coreA S k := by
  have hb := isBitData_core hS
  unfold wordA
  exact bitA_fromBits hb h1 h2

theorem wordB_coreDiagram {S : Diagram} (hS : IsConnectedSkew S) {k : ℕ} (h1 : 1 ≤ k)
    (h2 : k < span S) : wordB (coreDiagram S) (k : ℤ) = coreB S k := by
  have hb := isBitData_core hS
  unfold wordB
  exact bitB_fromBits hb h1 h2

/-- The words of a connected diagram are bits. -/
theorem word_bit {S : Diagram} (hS : IsConnectedSkew S) {k : ℕ} (h1 : 1 ≤ k) (h2 : k < span S) :
    (wordA S (k : ℤ) = 0 ∨ wordA S (k : ℤ) = 1) ∧ (wordB S (k : ℤ) = 0 ∨ wordB S (k : ℤ) = 1) :=
  (isBitData_of_isConnectedSkew hS).2.1 k h1 h2

theorem coreB_eq_one_iff {S : Diagram} (hS : IsConnectedSkew S) {k : ℕ} (h1 : 1 ≤ k)
    (h2 : k < span S) :
    coreB S k = 1 ↔ wordB S (k : ℤ) = 1 ∧ wordA S (k : ℤ) ≠ 1 := by
  have := word_bit hS h1 h2
  unfold coreB
  omega

theorem coreA_eq_one_iff {S : Diagram} (hS : IsConnectedSkew S) {k : ℕ} (h1 : 1 ≤ k)
    (h2 : k < span S) :
    coreA S k = 1 ↔ wordA S (k : ℤ) = 1 ∧ wordB S (k : ℤ) ≠ 1 := by
  have := word_bit hS h1 h2
  unfold coreA
  omega

/-- **The upper list of the core.**  The core `E₀` of a connected `E` has `X_{E₀} = X_E ∖ Y_E`. -/
theorem betaX_coreDiagram {E : Diagram} (hE : IsConnectedSkew E) :
    betaX (coreDiagram E) = betaX E \ betaY E := by
  have hC := coreDiagram_isConnectedSkew hE
  have hsp := span_coreDiagram hE
  have hpos : 1 ≤ (span E : ℤ) := span_pos hE
  ext x
  rw [Finset.mem_sdiff, betaX_iff_word hC, betaX_iff_word hE, betaY_iff_word hE, hsp]
  constructor
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · refine ⟨Or.inl rfl, ?_⟩
      rintro (h | ⟨-, h, -⟩) <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, by omega⟩
      have h1' : 1 ≤ k := by omega
      have h2' : k < span E := by omega
      rw [wordB_coreDiagram hE h1' h2', coreB_eq_one_iff hE h1' h2'] at h3
      refine ⟨Or.inr ⟨h1, h2, h3.1⟩, ?_⟩
      rintro (h | ⟨-, -, h⟩)
      · omega
      · exact h3.2 h
  · rintro ⟨(rfl | ⟨h1, h2, h3⟩), hn⟩
    · exact Or.inl rfl
    · right
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, by omega⟩
      have h1' : 1 ≤ k := by omega
      have h2' : k < span E := by omega
      refine ⟨h1, h2, ?_⟩
      rw [wordB_coreDiagram hE h1' h2', coreB_eq_one_iff hE h1' h2']
      exact ⟨h3, fun h => hn (Or.inr ⟨h1, h2, h⟩)⟩

/-- **The lower list of the core.**  `Y_{E₀} = Y_E ∖ X_E`. -/
theorem betaY_coreDiagram {E : Diagram} (hE : IsConnectedSkew E) :
    betaY (coreDiagram E) = betaY E \ betaX E := by
  have hC := coreDiagram_isConnectedSkew hE
  have hsp := span_coreDiagram hE
  have hpos : 1 ≤ (span E : ℤ) := span_pos hE
  ext y
  rw [Finset.mem_sdiff, betaY_iff_word hC, betaY_iff_word hE, betaX_iff_word hE, hsp]
  constructor
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · refine ⟨Or.inl rfl, ?_⟩
      rintro (h | ⟨h, -, -⟩) <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat, by omega⟩
      have h1' : 1 ≤ k := by omega
      have h2' : k < span E := by omega
      rw [wordA_coreDiagram hE h1' h2', coreA_eq_one_iff hE h1' h2'] at h3
      refine ⟨Or.inr ⟨h1, h2, h3.1⟩, ?_⟩
      rintro (h | ⟨-, -, h⟩)
      · omega
      · exact h3.2 h
  · rintro ⟨(rfl | ⟨h1, h2, h3⟩), hn⟩
    · exact Or.inl rfl
    · right
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat, by omega⟩
      have h1' : 1 ≤ k := by omega
      have h2' : k < span E := by omega
      refine ⟨h1, h2, ?_⟩
      rw [wordA_coreDiagram hE h1' h2', coreA_eq_one_iff hE h1' h2']
      exact ⟨h3, fun h => hn (Or.inr ⟨h1, h2, h⟩)⟩

/-- **Core lists, upper.**  `X_E = X_{E₀} ⊔ (X_E ∩ Y_E)`, the union being disjoint. -/
theorem betaX_eq_core_union {E : Diagram} (hE : IsConnectedSkew E) :
    betaX E = betaX (coreDiagram E) ∪ (betaX E ∩ betaY E) ∧
      Disjoint (betaX (coreDiagram E)) (betaX E ∩ betaY E) := by
  rw [betaX_coreDiagram hE]
  refine ⟨?_, ?_⟩
  · ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx hx'
    exact hx.2 hx'.2

/-- **Core lists, lower.**  `Y_E = Y_{E₀} ⊔ (X_E ∩ Y_E)`, the union being disjoint. -/
theorem betaY_eq_core_union {E : Diagram} (hE : IsConnectedSkew E) :
    betaY E = betaY (coreDiagram E) ∪ (betaX E ∩ betaY E) ∧
      Disjoint (betaY (coreDiagram E)) (betaX E ∩ betaY E) := by
  rw [betaY_coreDiagram hE]
  refine ⟨?_, ?_⟩
  · ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx hx'
    exact hx.2 hx'.1

end SkewRibbonPeriod
