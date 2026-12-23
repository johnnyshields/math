-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreZeroFree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreZeroFree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreZeroFree.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreSlotsA
import SkewRibbonPeriod.Core.CoreFull

/-!
# The core of a connected diagram is zero-free

Supports `lem:marked-core` and `prop:core-full` in `shields-2026-skew-ribbon-period.tex`, section
"Strict descent and actual realization" (`sec:descent`).

`zeroFreeDiagram_coreDiagram`: the diagram `coreDiagram S` of a connected skew diagram `S` is a
translate of the cells of a profile with disjoint beta lists.  The two membership words of a
profile are the diagram words on the internal steps, and the core words have no common one.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation SkewJacobiNegative MarkedInnerFacts

theorem zeroFreeDiagram_coreDiagram {S : Diagram} (hS : IsConnectedSkew S) :
    ZeroFreeDiagram (coreDiagram S) := by
  have hX : IsConnectedSkew (coreDiagram S) := coreDiagram_isConnectedSkew hS
  obtain ⟨n, R, u, hu⟩ := exists_profile_cells hX
  refine ⟨n, R, u, ?_, hu⟩
  intro i j hij
  set m : ℤ := R.xi i with hm
  have hB : Profile.wordB R m = 1 := by
    unfold Profile.wordB
    exact if_pos ⟨i, rfl⟩
  have hA : Profile.wordA R m = 1 := by
    unfold Profile.wordA
    exact if_pos ⟨j, hij.symm⟩
  obtain ⟨s1, s2⟩ := Profile.wordB_support R hB
  obtain ⟨s3, s4⟩ := Profile.wordA_support R hA
  have hspan : (span (coreDiagram S) : ℤ) = R.xi 0 := by
    rw [hu, span_translate]; exact profileCells_span R
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have hkN : k < span S := by
    have h1 := span_coreDiagram hS
    have : (k : ℤ) < span (coreDiagram S) := by omega
    omega
  have hk1 : 1 ≤ k := by omega
  have hwA : wordA (coreDiagram S) (k : ℤ) = Profile.wordA R m := by
    rw [hu, wordA_translate (profileCells_connected R) u (by omega) (by
      rw [profileCells_span]; omega)]
    unfold wordA
    rw [Profile.minContent_profileCells, zero_add, ← hk]
    exact Profile.bitA_profileCells R (by omega) (by omega)
  have hwB : wordB (coreDiagram S) (k : ℤ) = Profile.wordB R m := by
    rw [hu, wordB_translate (profileCells_connected R) u (by omega) (by
      rw [profileCells_span]; omega)]
    unfold wordB
    rw [Profile.minContent_profileCells, zero_add, ← hk]
    exact Profile.bitB_profileCells R (by omega) (by omega)
  have hspanS := span_coreDiagram hS
  rw [wordA_coreDiagram hS hk1 hkN] at hwA
  rw [wordB_coreDiagram hS hk1 hkN] at hwB
  have := coreA_mul_coreB S k
  rw [hwA, hwB, hA, hB] at this
  simp at this

end SkewRibbonPeriod
