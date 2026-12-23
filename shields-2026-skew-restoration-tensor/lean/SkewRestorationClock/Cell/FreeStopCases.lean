/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopCases.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopPivot
import SkewRestorationClock.Compensation.Comp2ZeroRow
import SkewRestorationClock.Compensation.Comp2UnitRow

/-!
# The signature cases at the first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (the first-row signature calculation) and
«Admitting a mark on a single copy» (`prop:admission`): "absence or two unit signatures", "a single unit
signature", "a greatest signature occurring once", "both top signatures coincide".

`signature_dichotomy`: for two first rows `f`, `g` of length `w + 1`, either both vanish above `0`, or there
is a greatest index `d > 0` where one of them does not vanish.

`signatureCase_of_source`: the dispatch at the first head by the bare first rows of the two source heads:
* both vanish above `0` and agree at `0`: `FirstRowZero` (`firstRowZero_of_source`);
* both vanish above `0` and differ at `0`: `FirstRowUnit`, given the `0`-diagonal `hUnit`
  (`lem:unique-end` at `d = 0`);
* a greatest index `d > 0` where the entries differ: `FirstRowSingle ∨ FirstRowStop`, given `hSS`
  (the mirror-window data or the pivot data of the route of `firstRowStop_of_data`);
* a greatest index `d > 0` where the entries agree and are nonzero: `SourceTied`, the case of
  `lem:tied`, which the four `FirstRow*` data do not cover.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {m w s : ℕ}

/-- **The greatest nonvanishing index of two first rows.** -/
theorem signature_dichotomy (f g : Fin (w + 1) → LambdaField) :
    (∀ y : Fin (w + 1), 0 < (y : ℕ) → f y = 0 ∧ g y = 0) ∨
      ∃ d : Fin (w + 1), 0 < (d : ℕ) ∧ (∀ y : Fin (w + 1), (d : ℕ) < (y : ℕ) → f y = 0 ∧ g y = 0) ∧
        (f d ≠ 0 ∨ g d ≠ 0) := by
  classical
  by_cases h : ∃ y : Fin (w + 1), 0 < (y : ℕ) ∧ (f y ≠ 0 ∨ g y ≠ 0)
  · right
    obtain ⟨d, hdS, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun y : Fin (w + 1) => 0 < (y : ℕ) ∧ (f y ≠ 0 ∨ g y ≠ 0))
      (fun y : Fin (w + 1) => (y : ℕ)) (by
        obtain ⟨y, hy⟩ := h
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩)
    obtain ⟨hd0, hd⟩ := (Finset.mem_filter.mp hdS).2
    refine ⟨d, hd0, fun y hy => ?_, hd⟩
    by_contra hne
    have hyS : y ∈ Finset.univ.filter fun y : Fin (w + 1) => 0 < (y : ℕ) ∧ (f y ≠ 0 ∨ g y ≠ 0) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
      by_contra h2
      push Not at h2
      exact hne h2
    have := hmax y hyS
    omega
  · left
    intro y hy
    push Not at h
    exact h y hy

/-- The source tied case: the first rows of the two source heads agree and are nonzero at the greatest
index `d > 0` where they do not both vanish. -/
def SourceTied (D : EnterBoardData m w s) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ)) : Prop :=
  ∃ d : Fin (w + 1), 0 < (d : ℕ) ∧
    (∀ y : Fin (w + 1), (d : ℕ) < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0 ∧
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0) ∧
    (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 d =
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 d ∧
    (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 d ≠ 0

/-- **The dispatch of the signature case at the first head.** -/
theorem signatureCase_of_source (D : EnterBoardData m w s) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hUnit : (∀ y : Fin (w + 1), 0 < (y : ℕ) →
        (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0 ∧
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 0 ≠
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0 → UniqueEndDiag D 0)
    (hSS : ∀ d : Fin (w + 1), 0 < (d : ℕ) →
      (∀ y : Fin (w + 1), (d : ℕ) < (y : ℕ) →
        (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0 ∧
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 d ≠
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 d →
      FirstRowSingle D ∨ FirstRowStop D) :
    FirstRowZero D ∨ FirstRowUnit D ∨ FirstRowSingle D ∨ FirstRowStop D ∨ SourceTied D heF hwF := by
  classical
  rcases signature_dichotomy
    (fun y => (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y)
    (fun y => (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
      (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y) with h0 | ⟨d, hd0, hd, hne⟩
  · obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq D.hH)
    have hweak := padded_col_le_row D.hH e he
    by_cases h00 : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 0 =
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0
    · exact Or.inl (Compensation.firstRowZero_of_source D he hweak heF hwF (fun y hy => (h0 y hy).1)
        (fun y hy => (h0 y hy).2) h00)
    · right; left
      have hvar : ∀ k, 1 ≤ k → k ≤ m →
          ∃ Dk : DerL, IsVariation Dk m jtSeries ((X : LambdaField⟦X⟧) ^ k) := fun k hk1 hkm => by
        obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
        exact ⟨Dk, hD⟩
      obtain ⟨hvP, hvM⟩ := mate_row0_vanish (d := 0) he hweak D.hH D.h0H D.hlastH heF hwF D.hF
        D.h0F D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0
        D.cK0 D.cF0 D.cG0 hvar (fun y hy => (h0 y hy).1) (fun y hy => (h0 y hy).2)
      have hrz := firstRowSigAt_agree_of_bare D.LH (d := 0) D.hws D.cH1 D.cH2 D.cK1 D.cK2 hvP hvM
      exact ⟨hrz, hUnit h0 h00⟩
  · by_cases hdd : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 d =
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 d
    · right; right; right; right
      refine ⟨d, hd0, hd, hdd, ?_⟩
      rcases hne with h | h
      · exact h
      · rw [hdd]; exact h
    · rcases hSS d hd0 hd hdd with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

end SkewRestorationClock.Cell
