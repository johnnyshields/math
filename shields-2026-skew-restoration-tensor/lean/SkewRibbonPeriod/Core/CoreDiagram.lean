-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreDiagram.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreDiagram.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreDiagram.lean (dependency closure of the cell admission)
import SkewGluing.Coding
import SkewGluing.FoldSupplied.Basics
import SkewRibbonPeriod.Fold.GenericBits

/-!
# The zero-free core of a connected diagram

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`).

The membership words of a connected skew diagram `S` of span `N` are its boundary bits
`(A_k, B_k)`, `1 ≤ k < N`.  Deleting every common beta replaces the pair by
`((A_k - B_k)_+, (B_k - A_k)_+)` and preserves the height word (`eq:intro-bits`).  `coreDiagram S`
is the diagram with these words and southwest cell `(0, 0)`.

* `coreDiagram_isConnectedSkew`, `span_coreDiagram`: it is connected skew of the span of `S`.
* `heightWord_core`: it has the heights of `S`; hence `card_coreDiagram`: the area of `S`.
* `coreA_mul_coreB`: its two words have no common one, i.e. no common beta.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The core bit words of a diagram. -/
def coreA (S : Diagram) (k : ℕ) : ℤ := max (wordA S k - wordB S k) 0

def coreB (S : Diagram) (k : ℕ) : ℤ := max (wordB S k - wordA S k) 0

/-- The zero-free core of a connected skew diagram, southwest-normalized. -/
def coreDiagram (S : Diagram) : Diagram := fromBits (span S) (coreA S) (coreB S)

theorem coreA_sub_coreB (S : Diagram) (k : ℕ) : coreA S k - coreB S k = wordA S k - wordB S k := by
  unfold coreA coreB; omega

theorem coreA_mul_coreB (S : Diagram) (k : ℕ) : coreA S k * coreB S k = 0 := by
  unfold coreA coreB
  rcases le_total (wordA S k) (wordB S k) with h | h
  · simp [max_eq_right (by omega : wordA S k - wordB S k ≤ 0)]
  · simp [max_eq_right (by omega : wordB S k - wordA S k ≤ 0)]

theorem heightWord_core (S : Diagram) (n : ℕ) :
    heightWord (coreA S) (coreB S) n =
      heightWord (fun k : ℕ => wordA S (k : ℤ)) (fun k : ℕ => wordB S (k : ℤ)) n := by
  unfold heightWord
  congr 1
  exact Finset.sum_congr rfl fun i _ => coreA_sub_coreB S (i + 1)

theorem isBitData_core {S : Diagram} (hS : IsConnectedSkew S) :
    IsBitData (span S) (coreA S) (coreB S) := by
  have h := isBitData_of_isConnectedSkew hS
  obtain ⟨hN, hb, hp, hl⟩ := h
  refine ⟨hN, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
  · have := hb k h1 h2
    simp only at this
    obtain ⟨h3, h4⟩ := this
    simp only [coreA, coreB, wordA, wordB]
    omega
  · rw [heightWord_core]; exact hp k hk
  · rw [heightWord_core]; exact hl

theorem coreDiagram_isConnectedSkew {S : Diagram} (hS : IsConnectedSkew S) :
    IsConnectedSkew (coreDiagram S) :=
  isConnectedSkew_fromBits (isBitData_core hS)

theorem span_coreDiagram {S : Diagram} (hS : IsConnectedSkew S) :
    span (coreDiagram S) = span S :=
  span_fromBits (isBitData_core hS)

theorem card_coreDiagram {S : Diagram} (hS : IsConnectedSkew S) :
    (coreDiagram S).card = S.card := by
  have h1 := FoldSupplied.card_fromBits (isBitData_core hS)
  have h2 := FoldSupplied.card_eq_sum_heightWord hS
  have : ((coreDiagram S).card : ℤ) = (S.card : ℤ) := by
    rw [coreDiagram, h1, h2]
    exact Finset.sum_congr rfl fun n _ => heightWord_core S n
  exact_mod_cast this

end SkewRibbonPeriod
