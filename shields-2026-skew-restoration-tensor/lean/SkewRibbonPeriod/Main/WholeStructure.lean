-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/WholeStructure.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/WholeStructure.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/WholeStructure.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreDiagram
import SkewRibbonPeriod.Geometry.CompositeCoding
import SkewGluing.OrdinaryDrift

/-!
# The periodic-core property on the whole core and the height property on the parent

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `prop:whole-structure`, the passage from the whole cores to the
original parents).

`HasP S D v` is the property `𝒫(D, v)` of a connected diagram `S` of span `N = L D + v`,
`0 ≤ v < D`: the diagonal heights have `D`-periodic increments `A_k - B_k` on the open middle
`v < k < L D`, and the diagonals `v + j D` and `(j + 1) D - 1` are singletons for `0 ≤ j < L`.

`hasT_coreDiagram_iff` shows that `𝒯(D, v)` on the zero-free core of `S` is exactly `𝒫(D, v)` on
`S`.  Deleting the common betas keeps every height and the span, and the core bits at `k` are
determined by the height increment `A_k - B_k` of `S`.  This is the step of `prop:whole-structure`
that carries the periodic-core property of the whole cores to the original parents; `𝒯(D, v)` on
the parents themselves is not asserted, since their boundary words are what
`thm:scalar-synchronization` synchronizes.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The property `𝒫(D, v)`: periodic height increments on the open middle and the two singleton
families. -/
def HasP (S : Diagram) (D v : ℕ) : Prop :=
  IsConnectedSkew S ∧ v < D ∧ span S = (span S / D) * D + v ∧
    (∀ k : ℕ, v < k → k + D < (span S / D) * D →
      wordA S ((k + D : ℕ) : ℤ) - wordB S ((k + D : ℕ) : ℤ) = wordA S k - wordB S k) ∧
    ∀ j : ℕ, j < span S / D →
      IsSingletonAt S ((v + j * D : ℕ) : ℤ) ∧ IsSingletonAt S ((((j + 1) * D - 1 : ℕ)) : ℤ)

section

variable {S : Diagram}

/-- The boundary words of the core are the core bits on the interior positions. -/
theorem words_coreDiagram (hS : IsConnectedSkew S) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < span S) :
    wordA (coreDiagram S) k = coreA S k ∧ wordB (coreDiagram S) k = coreB S k :=
  ⟨bitA_fromBits (isBitData_core hS) hk1 hk, bitB_fromBits (isBitData_core hS) hk1 hk⟩

/-- The core has the diagonal heights of `S`. -/
theorem height_coreDiagram (hS : IsConnectedSkew S) {n : ℕ} (hn : n < span S) :
    height (coreDiagram S) (minContent (coreDiagram S) + n) = height S (minContent S + n) := by
  have hC := coreDiagram_isConnectedSkew hS
  have hsp := span_coreDiagram hS
  rw [← ordFold_heightWord_wA_wB hC n (by rw [hsp]; exact hn),
    ← ordFold_heightWord_wA_wB hS n hn]
  have e : heightWord (ordFold_wA (coreDiagram S)) (ordFold_wB (coreDiagram S)) n =
      heightWord (coreA S) (coreB S) n := by
    unfold heightWord
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    obtain ⟨h1, h2⟩ := words_coreDiagram hS (k := m + 1) (by omega) (by omega)
    simp only [ordFold_wA, ordFold_wB]
    push_cast at h1 h2 ⊢
    rw [h1, h2]
  rw [e, heightWord_core]
  rfl

theorem isSingletonAt_coreDiagram (hS : IsConnectedSkew S) {n : ℕ} (hn : n < span S) :
    IsSingletonAt (coreDiagram S) (n : ℤ) ↔ IsSingletonAt S (n : ℤ) := by
  rw [isSingletonAt_iff_height, isSingletonAt_iff_height, height_coreDiagram hS hn]

/-- Two positions carry equal core bits exactly when they carry equal height increments. -/
theorem coreBits_eq_iff (k l : ℕ) :
    (coreA S k = coreA S l ∧ coreB S k = coreB S l) ↔
      wordA S k - wordB S k = wordA S l - wordB S l := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [← coreA_sub_coreB, ← coreA_sub_coreB, h1, h2]
  · intro h
    unfold coreA coreB
    rw [h]
    exact ⟨rfl, by rw [show wordB S l - wordA S l = -(wordA S l - wordB S l) by ring,
      show wordB S k - wordA S k = -(wordA S k - wordB S k) by ring, h]⟩

/-- **`prop:whole-structure`, from the whole core to the parent.**  `𝒯(D, v)` on the zero-free
core of a connected diagram is exactly `𝒫(D, v)` on the diagram. -/
theorem hasT_coreDiagram_iff (hS : IsConnectedSkew S) {D v : ℕ} :
    HasT (coreDiagram S) D v ↔ HasP S D v := by
  have hC := coreDiagram_isConnectedSkew hS
  have hsp := span_coreDiagram hS
  unfold HasT HasP
  rw [hsp]
  have hper : ∀ k : ℕ, v < k → k + D < (span S / D) * D → span S = (span S / D) * D + v →
      ((wordA (coreDiagram S) ((k + D : ℕ) : ℤ) = wordA (coreDiagram S) k ∧
        wordB (coreDiagram S) ((k + D : ℕ) : ℤ) = wordB (coreDiagram S) k) ↔
      wordA S ((k + D : ℕ) : ℤ) - wordB S ((k + D : ℕ) : ℤ) = wordA S k - wordB S k) := by
    intro k hk hkD hN
    obtain ⟨a1, b1⟩ := words_coreDiagram hS (k := k + D) (by omega) (by omega)
    obtain ⟨a2, b2⟩ := words_coreDiagram hS (k := k) (by omega) (by omega)
    rw [a1, b1, a2, b2]
    exact coreBits_eq_iff (S := S) (k + D) k
  have hsing : ∀ j : ℕ, j < span S / D → v < D → span S = (span S / D) * D + v →
      ((IsSingletonAt (coreDiagram S) ((v + j * D : ℕ) : ℤ) ∧
        IsSingletonAt (coreDiagram S) ((((j + 1) * D - 1 : ℕ)) : ℤ)) ↔
      (IsSingletonAt S ((v + j * D : ℕ) : ℤ) ∧
        IsSingletonAt S ((((j + 1) * D - 1 : ℕ)) : ℤ))) := by
    intro j hj hvD hN
    have hjD : (j + 1) * D ≤ (span S / D) * D := Nat.mul_le_mul_right _ hj
    have h1 : v + j * D < span S := by nlinarith
    have h2 : (j + 1) * D - 1 < span S := by omega
    rw [isSingletonAt_coreDiagram hS h1, isSingletonAt_coreDiagram hS h2]
  constructor
  · rintro ⟨-, hvD, hN, hP, hJ⟩
    exact ⟨hS, hvD, hN, fun k hk hkD => (hper k hk hkD hN).mp (hP k hk hkD),
      fun j hj => (hsing j hj hvD hN).mp (hJ j hj)⟩
  · rintro ⟨-, hvD, hN, hP, hJ⟩
    exact ⟨hC, hvD, hN, fun k hk hkD => (hper k hk hkD hN).mpr (hP k hk hkD),
      fun j hj => (hsing j hj hvD hN).mpr (hJ j hj)⟩

end

end SkewRibbonPeriod
