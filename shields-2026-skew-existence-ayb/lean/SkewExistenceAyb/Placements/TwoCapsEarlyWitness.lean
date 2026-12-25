/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsExteriorSignedEarly

/-! # Physical early witnesses on the opposite heading

Only actual positive items and actual strict kernel entries are used. A mask
match by itself is not promoted to equality of entire interiors.
-/

namespace SkewExistenceAyb.Placements.TwoCapsEarlyWitness

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction.CapRead

/-- A true positive item produces a nonzero actual extreme, provided its
closing is strictly before the global terminal. -/
theorem actual_item_witness {D : Diagram} {N A Z : ℕ}
    (hD : IsConnectedSkew D) (hN : span D = N)
    (item : IsPositiveItem (wordX D) (wordY D) A Z) (proper : Z < N) :
    ent (cM hD hN) A (N-Z) ≠ 0 := by
  obtain ⟨K, IK⟩ := exists_itemOf hD item (by rw [hN]; exact proper)
  have h := IK.extreme_ne_zero hD hN
  rw [show A+(Z-A) = Z by have := item.lt; omega] at h
  exact h

/-- A first-heading maximal early item whose reach exceeds the physical
comparison reach is matched on the other word. Its actual first-word and
other-word extremes are nonzero at the same cut-to-cut interval. -/
theorem maximal_item_matched_on_other_word
    {F G P Zs : Diagram} {N t b c d a A Z : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (reach : S.cap.pair.turn.ReachLE (c-a))
    (item : IsPositiveItem (wordX F) (wordY F) A Z) (early : A < b)
    (proper : Z < N) (wide : c-a < Z-A)
    (maximal : ∀ p q, IsPositiveItem (wordX F) (wordY F) p q → p < b → q ≤ Z) :
    ∃ K K', Matched (D := K) (D' := K') S.cap.pair.turn A (Z-A) ∧
      A < b ∧ (∀ p q, IsPositiveItem (wordX F) (wordY F) p q → p < b → q ≤ Z) ∧
      IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z ∧
      ent (cM S.cap.pair.turn.left S.cap.pair.turn.span_left) A (N-Z) ≠ 0 ∧
      ent (cM S.cap.pair.turn.right S.cap.pair.turn.span_right) A (N-Z) ≠ 0 := by
  obtain ⟨K, IK⟩ := exists_itemOf S.cap.pair.turn.left item (by
    rw [S.cap.pair.turn.span_left]; exact proper)
  have top : A+(Z-A) = Z := by have := item.lt; omega
  obtain ⟨K', M, item'⟩ := S.cap.pair.turn.reach_match_item reach IK
    (by simpa only [top] using item) wide
  refine ⟨K, K', M, early, maximal, ?_, ?_, ?_⟩
  · simpa only [top] using item'
  · have H := M.left.extreme_ne_zero S.cap.pair.turn.left S.cap.pair.turn.span_left
    simpa only [top] using H
  · have H := M.right.extreme_ne_zero S.cap.pair.turn.right S.cap.pair.turn.span_right
    simpa only [top] using H

/-- Every proper early item on either actual word with width above the reach
has the same ordered mate. Therefore a maximal early closing above the reach
is maximal on both headings; no global word equality is used. -/
theorem maximal_early_closing_on_other_word
    {F G P Zs : Diagram} {N t b c d a A Z : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (reach : S.cap.pair.turn.ReachLE (c-a))
    (item : IsPositiveItem (wordX F) (wordY F) A Z) (early : A < b)
    (proper : Z < N) (wide : c-a < Z-A)
    (maximal : ∀ p q, IsPositiveItem (wordX F) (wordY F) p q → p < b → q ≤ Z)
    (properOthers : ∀ p q, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) p q →
      p < b → Z < q → q < N)
    (wideOthers : ∀ p q, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) p q →
      p < b → Z < q → c-a < q-p) :
    IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z ∧
    (∀ p q, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) p q → p < b → q ≤ Z) := by
  obtain ⟨K, K', M, _, _, item', _, _⟩ :=
    maximal_item_matched_on_other_word S reach item early proper wide maximal
  refine ⟨item', ?_⟩
  intro p q other pEarly
  by_contra notLe
  have zq : Z < q := by omega
  have qN : q < N := properOthers p q other pEarly zq
  obtain ⟨D, ID⟩ := exists_itemOf S.cap.pair.turn.right other (by
    rw [S.cap.pair.turn.span_right]; exact qN)
  have swReach : S.cap.pair.turn.swap.ReachLE (c-a) := by
    intro i j hi hj low
    rw [S.cap.pair.turn.ent_swap, reach i j hi hj low, neg_zero]
  have top : p+(q-p) = q := by have := other.lt; omega
  obtain ⟨D', MM, otherF⟩ := S.cap.pair.turn.swap.reach_match_item swReach ID
    (by simpa only [top] using other) (wideOthers p q other pEarly zq)
  have otherF' : IsPositiveItem (wordX F) (wordY F) p q := by simpa only [top] using otherF
  have := maximal p q otherF' pEarly
  omega

/-- A later early closing on the second heading is either at/beyond the true
terminal or has width at most the measured reach. Otherwise it would match a
later early item on the first heading, contradicting maximality. -/
theorem later_second_item_obstruction
    {F G P Zs : Diagram} {N t b c d a A Z : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (reach : S.cap.pair.turn.ReachLE (c-a))
    (_item : IsPositiveItem (wordX F) (wordY F) A Z) (_early : A < b)
    (maximal : ∀ p q, IsPositiveItem (wordX F) (wordY F) p q → p < b → q ≤ Z)
    {p q : ℕ} (other : IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) p q)
    (earlyOther : p < b) (later : Z < q) :
    N ≤ q ∨ q-p ≤ c-a := by
  by_contra no
  push Not at no
  have proper : q < N := by omega
  have wide : c-a < q-p := by omega
  obtain ⟨D, ID⟩ := exists_itemOf S.cap.pair.turn.right other (by
    rw [S.cap.pair.turn.span_right]; exact proper)
  have swReach : S.cap.pair.turn.swap.ReachLE (c-a) := by
    intro i j hi hj low
    rw [S.cap.pair.turn.ent_swap, reach i j hi hj low, neg_zero]
  have top : p+(q-p) = q := by have := other.lt; omega
  obtain ⟨D', M, copy⟩ := S.cap.pair.turn.swap.reach_match_item swReach ID
    (by simpa only [top] using other) wide
  have copy' : IsPositiveItem (wordX F) (wordY F) p q := by simpa only [top] using copy
  have bound := maximal p q copy' earlyOther
  omega

/-- Starting with the actual maximal first-heading item, a wide proper
placement yields a nonzero early witness on the genuine second heading and
fits inside that heading's own real stopped continuation. -/
theorem second_nonzero_from_maximal
    {F G P Zs : Diagram} {N t b c d a A Z : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (reach : S.cap.pair.turn.ReachLE (c-a))
    (head : NaturalHead (rotate G) N t c b)
    (item : IsPositiveItem (wordX F) (wordY F) A Z) (early : A < b)
    (proper : Z < N) (wide : c-a < Z-A)
    (maximal : ∀ p q, IsPositiveItem (wordX F) (wordY F) p q → p < b → q ≤ Z) :
    ∃ L K K', TwoCapsContinuationFit.StopAt (rotate G) N t c b L ∧
      Matched (D := K) (D' := K') S.cap.pair.turn A (Z-A) ∧
      IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z ∧
      A < b ∧ 0 < A ∧ A < Z ∧ Z < L ∧ t+Z < N ∧
      ent (cM (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.left
        (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.span_left) A (N-Z) ≠ 0 ∧
      IsCut (rotate G) Z ∧ IsCut (rotate G) (t+c) ∧ IsCut (rotate G) (t+(L-1)) ∧
      ∀ k, c < k → k ≤ Z →
        wordX (rotate G) (t+k) = wordX (rotate G) k ∧
          wordY (rotate G) (t+k) = wordY (rotate G) k := by
  obtain ⟨K, K', M, _, _, item', _, nonzero⟩ :=
    maximal_item_matched_on_other_word S reach item early proper wide maximal
  obtain ⟨L, stop⟩ := TwoCapsContinuationFit.exists_actual_stop head
  have zL := stop.closings A Z item' early
  have through := TwoCapsExteriorSignedEarly.true_item_through_stop S.cap.pair.span_rightT head stop item' early
  have itemPos := item.one_le
  have itemLt := item.lt
  have stopFit := stop.fit
  refine ⟨L, K, K', stop, M, item', early, by omega, itemLt, zL, by omega, ?_,
    through.2.2.1, through.1, through.2.1, through.2.2.2.2⟩
  exact nonzero

/-- Exact obstruction to transporting an actual early item through the
bounded-reach matching theorem: it either reaches the true terminal or its
width does not exceed the measured reach. -/
theorem early_item_match_or_physical_obstruction
    {F G P Zs : Diagram} {N t b c d a A Z : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (reach : S.cap.pair.turn.ReachLE (c-a))
    (item : IsPositiveItem (wordX F) (wordY F) A Z) (early : A < b)
    (maximal : ∀ p q, IsPositiveItem (wordX F) (wordY F) p q → p < b → q ≤ Z) :
    (∃ K K', Matched (D := K) (D' := K') S.cap.pair.turn A (Z-A) ∧
      IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z ∧
      ent (cM (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.left
        (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.span_left) A (N-Z) ≠ 0) ∨
      N ≤ Z ∨ Z-A ≤ c-a := by
  by_cases proper : Z < N
  · by_cases wide : c-a < Z-A
    · obtain ⟨K, K', M, _, _, matched, _, nonzero⟩ :=
        maximal_item_matched_on_other_word S reach item early proper wide maximal
      exact Or.inl ⟨K, K', M, matched, nonzero⟩
    · exact Or.inr (Or.inr (by omega))
  · exact Or.inr (Or.inl (by omega))

/-- An early witness is transported, or the named true-terminal/short-width
obstruction remains; no terminal-value inference bridges them. -/
theorem second_head_witness_or_obstruction
    {F G P Zs : Diagram} {N t b c d a A Z : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (reach : S.cap.pair.turn.ReachLE (c-a))
    (item : IsPositiveItem (wordX F) (wordY F) A Z) (early : A < b)
    (maximal : ∀ p q, IsPositiveItem (wordX F) (wordY F) p q → p < b → q ≤ Z) :
    (∃ i j, 0 < i ∧ i < b ∧ i < j ∧ j < N ∧
      ent (cM (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.left
        (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.span_left) i (N-j) ≠ 0) ∨
    (N ≤ Z ∨ Z-A ≤ c-a) := by
  rcases early_item_match_or_physical_obstruction S reach item early maximal with
    ⟨K, K', M, matched, nonzero⟩ | obstruct
  · exact Or.inl ⟨A, Z, by have := item.one_le; omega, early, item.lt,
      by have := M.left.lt_span; rw [S.cap.pair.turn.span_left] at this; omega, nonzero⟩
  · exact Or.inr obstruct

/-- In the absence of any actual early item on the second heading, every
strictly positive early-start, fitted moving interval has zero individual
entry. This is separate from the nonzero witness branch. -/
theorem second_no_early_fitted_arms
    {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (none : ∀ p q, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) p q →
      p < b → False)
    {i₁ j₁ i₂ j₂ : ℕ}
    (i₁pos : 0 < i₁) (i₁early : i₁ < b) (first : i₁ < j₁) (firstFit : j₁ < N)
    (i₂pos : 0 < i₂) (i₂early : i₂ < b) (second : i₂ < j₂) (secondFit : j₂ < N) :
    ent (cM (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.left
      (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.span_left) i₁ (N-j₁) = 0 ∧
    ent (cM (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.left
      (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.span_left) i₂ (N-j₂) = 0 :=
  TwoCapsExteriorSecondSeed.opposite_no_early_two_arms S none i₁pos i₁early first firstFit
    i₂pos i₂early second secondFit

/-- A matched wide proper maximal item rules out the second no-early branch:
the opposite heading has its own actual nonzero strict witness. -/
theorem wide_maximal_excludes_no_early
    {F G P Zs : Diagram} {N t b c d a A Z : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (reach : S.cap.pair.turn.ReachLE (c-a))
    (item : IsPositiveItem (wordX F) (wordY F) A Z) (early : A < b)
    (proper : Z < N) (wide : c-a < Z-A)
    (maximal : ∀ p q, IsPositiveItem (wordX F) (wordY F) p q → p < b → q ≤ Z) :
    ¬ (∀ p q, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) p q → p < b → False) := by
  intro none
  obtain ⟨K, K', M, _, _, matched, _, _⟩ :=
    maximal_item_matched_on_other_word S reach item early proper wide maximal
  exact none A Z matched early

end SkewExistenceAyb.Placements.TwoCapsEarlyWitness
