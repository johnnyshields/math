/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Layers.LastBlock

/-!
# Removing maximal intervals

Formalizes the counting argument in the proof of `prop:last-even` in «Cutting at the last even
letter» (`sec:reduction`): reading a word backwards removes maximal intervals one at a time, and
the removals of the `k` trailing letters `O` range over the `k`-subsets of the maximal odd
intervals in any of `k!` orders.  The count is the case of one trailing block of
`card_filter_linExts_lastBlock`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-- The number of linear extensions of `J` with parity word `w`. -/
noncomputable def cnt (J : Finset Ivl) (w : List Letter) : ℕ :=
  ((linExts J).filter fun L ↦ parityWord L = w).card

/-- A lower ideal is convex. -/
theorem IsLowerIdeal.convex {J : Finset Ivl} (hJ : IsLowerIdeal J) : IsConvexIvl J :=
  fun _ _ y hy z hz _ hzy ↦ hJ y hy z hz hzy

/-- Reading the last letter `c` of a word removes a maximal interval of color `c`. -/
theorem cnt_append_single {J : Finset Ivl} (hJ : IsConvexIvl J) (w : List Letter) (c : Letter) :
    cnt J (w ++ [c]) = ∑ a ∈ maxOf J c, cnt (J.erase a) w := by
  unfold cnt
  have h := card_filter_linExts_lastBlock hJ c 1 w
  rw [List.replicate_one, Nat.factorial_one, one_mul, powersetCard_one, sum_map] at h
  rw [h]
  simp [sdiff_singleton_eq_erase]

/-- Removing a set of elements that is closed upward leaves a lower ideal of the frame. -/
theorem frameIdeal_sdiff {N : ℕ} {U R : Finset Ivl} (hU : FrameIdeal N U)
    (hR : ∀ b ∈ R, ∀ a ∈ U, Ivl.sub b a → a ∈ R) : FrameIdeal N (U \ R) := by
  refine ⟨?_, fun a ha ↦ hU.2 a (mem_sdiff.1 ha).1⟩
  intro a ha c hc hca
  rw [mem_sdiff] at ha ⊢
  have hcU := hU.1 a ha.1 c hc hca
  refine ⟨hcU, fun hcR ↦ ha.2 (hR c hcR a ha.1 hca)⟩

/-- Reading the suffix `E O^k` backwards: the removals of the `k` letters `O` choose a subset
of the maximal odd intervals in any order, and the removal of the letter `E` an even maximal
interval of the remainder. -/
theorem cnt_last_even {J₀ : Finset Ivl} (hJ₀ : IsLowerIdeal J₀) (v : List Letter) (k : ℕ) :
    cnt J₀ (v ++ Letter.E :: List.replicate k Letter.O) =
      k.factorial * ∑ S ∈ (maxOf J₀ Letter.O).powersetCard k,
        ∑ J ∈ maxOf (J₀ \ S) Letter.E, cnt ((J₀ \ S).erase J) v := by
  have hw : v ++ Letter.E :: List.replicate k Letter.O =
      (v ++ [Letter.E]) ++ List.replicate k Letter.O := by simp
  unfold cnt at *
  rw [hw, card_filter_linExts_lastBlock hJ₀.convex Letter.O k (v ++ [Letter.E])]
  congr 1
  refine sum_congr rfl fun S hS ↦ ?_
  exact cnt_append_single (convex_sdiff hJ₀.convex (mem_powersetCard.1 hS).1) v Letter.E

theorem histCount_ground_stateOfIdeal {N : ℕ} {U : Finset Ivl} (hU : FrameIdeal N U)
    (w : List Letter) : histCount w (ground N) (stateOfIdeal N U) = cnt U w :=
  histCount_stateOfIdeal_ground hU w

end SkewParityWord
