/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Criterion
import SkewParityWord.LastEven.Residual
import SkewParityWord.LastEven.Flags

/-!
# Cutting at the last even letter

Formalizes `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`), `prop:last-even`: the word-count identity `eq:last-even`
(`FlagPair.last_even`), the weak states of area one less and native row count `r + k - 1` from
which each summand comes (`FlagPair.exists_residual`), and, for positive-area sources of common
`N` and `r`, the equivalence of equality of all the sums with ordinary equality
(`FlagPair.last_even_iff`).  The combinatorics of the residual flags and signs that precede
`prop:signed-last-even` are in `SkewParityWord.LastEven.Flags`.

The identity `eq:last-even` holds without assuming positive area: at area zero both sides vanish
(`FlagPair.last_even_eq_zero_of_area_zero`).  Positive area is used only to decompose every
supported word at its last `E`.

`prop:signed-last-even` uses `FlagPair.fill`, `FlagPair.residual`, `FlagPair.height_fill`,
`FlagPair.height_residual`, `FlagPair.residual_weak_iff`, `FlagPair.sign_fill`,
`FlagPair.sign_residual`, `FlagPair.last_even`, `FlagPair.exists_residual`, and
`FlagPair.last_even_iff` from this module and the bidegree and `C_eq_card_linExts` of
`SkewParityWord.Intervals`.

Sorry-free.  `FlagPair.last_even_iff` uses `parity_criterion` from `SkewParityWord.Criterion`; every
other declaration here is independent of it.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-- Every word containing `E` is `v E O^k` for a unique last `E`. -/
theorem exists_last_E (w : List Letter) (h : Letter.E ∈ w) :
    ∃ (v : List Letter) (k : ℕ), w = v ++ Letter.E :: List.replicate k Letter.O := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton L c ih =>
    cases c with
    | E => exact ⟨L, 0, by simp⟩
    | O =>
      have hL : Letter.E ∈ L := by
        rcases List.mem_append.1 h with h | h
        · exact h
        · simp at h
      obtain ⟨v, k, rfl⟩ := ih hL
      exact ⟨v, k + 1, by simp [List.replicate_succ']⟩

theorem FlagPair.C_eq_zero_of_no_E (F : FlagPair N r) (hF : 0 < F.area) (w : List Letter)
    (hw : Letter.E ∉ w) : F.C w = 0 := by
  by_contra h
  have := (F.bidegree w h).1
  have h0 : w.count Letter.E = 0 := List.count_eq_zero.2 hw
  omega

/-- At area zero no history contains an `E`, so both sides of `eq:last-even` vanish. -/
theorem FlagPair.last_even_eq_zero_of_area_zero (F : FlagPair N r) (hF : F.area = 0) (k : ℕ)
    (v : List Letter) : F.lastEvenSum k v = 0 := by
  rw [← F.last_even]
  by_contra h
  have := (F.bidegree _ h).1
  simp at this
  omega

/-- The last sentence of `prop:last-even`: for positive-area sources of common `N` and `r`,
equality of the sums in `eq:last-even` for all `k` and `v` is equivalent to ordinary equality. -/
theorem FlagPair.last_even_iff (F F' : FlagPair N r) (hF : 0 < F.area) (hF' : 0 < F'.area) :
    (∀ (k : ℕ) (v : List Letter), F.lastEvenSum k v = F'.lastEvenSum k v) ↔ F.s = F'.s := by
  rw [parity_criterion]
  constructor
  · intro h w
    by_cases hE : Letter.E ∈ w
    · obtain ⟨v, k, rfl⟩ := exists_last_E w hE
      rw [F.last_even, F'.last_even]
      exact h k v
    · rw [F.C_eq_zero_of_no_E hF w hE, F'.C_eq_zero_of_no_E hF' w hE]
  · intro h k v
    rw [← F.last_even, ← F'.last_even]
    exact h _

/-! ## Non-vacuity witnesses -/

/-- `N = 2`, `X = {2}`, `Y = {0}`: heights `(1, 1, 0)`, one vacancy `{1}`. -/
def exPair2 : FlagPair 2 1 :=
  FlagPair.ofHeights {2} {0} (by decide) (by decide) rfl rfl (by
    intro j
    unfold hgt
    rcases Nat.lt_or_ge j 3 with hj | hj
    · interval_cases j <;> decide
    · have h1 : ({0} : Finset ℕ).filter (· ≤ j) = {0} := by
        ext x; simp; omega
      have h2 : ({2} : Finset ℕ).filter (· ≤ j) = {2} := by
        ext x; simp; omega
      rw [h1, h2]; simp)

example : exPair2.vac = {1} := by decide
example : exPair2.target = {3, 4, 5} := by decide
example : exPair2.height 0 = 1 := by decide
example : exPair2.height 1 = 1 := by decide
example : exPair2.height 2 = 0 := by decide

/-- **No consumer here:** a non-vacuity witness: the reverse even hop `j = 0` of the pair
`exPair2`. -/
theorem exPair2_revEven : exPair2.RevEven {1} 0 :=
  ⟨by decide, by decide, by decide, by decide⟩

example : exPair2.sign = -1 := by decide
example : (exPair2.fill {1} (by decide)).X = {1, 2} := by decide
example : (exPair2.residual {1} (by decide) 0 exPair2_revEven).X = {2} := by decide
example : (exPair2.residual {1} (by decide) 0 exPair2_revEven).Y = {1} := by decide
example : (exPair2.residual {1} (by decide) 0 exPair2_revEven).sign = 1 := by decide
theorem exPair2_disp (i : ℕ) (hi : i ≤ 2) : exPair2.disp i = 3 - i := by
  have hc : Cfg 2 (fun i ↦ 3 + i) := fun i _ ↦ by change 3 + i < 3 + (i + 1); omega
  have h1 : st 2 (fun i ↦ 2 * i + exPair2.disp i) = st 2 (fun i ↦ 3 + i) := by
    have : exPair2.target = st 2 (fun i ↦ 2 * i + exPair2.disp i) := exPair2.target_eq_image_disp
    rw [← this]
    unfold st
    ext x
    simp only [mem_image, mem_range]
    have ht : exPair2.target = {3, 4, 5} := by decide
    rw [ht]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp
  have := exPair2.cfg_disp.eq_of_st_eq hc h1 hi
  omega

/-- **No consumer here:** a non-vacuity witness: the interval ideal of the pair `exPair2`. -/
theorem exPair2_ideal :
    exPair2.ideal = {(0,1),(0,2),(0,3),(1,1),(1,2),(2,1)} := by
  ext a
  rw [FlagPair.mem_ideal]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [exPair2_disp _ h1] at h3
    obtain ⟨a1, a2⟩ := a
    simp only at h1 h2 h3 ⊢
    interval_cases a1 <;> interval_cases a2 <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨by omega, by omega, ?_⟩ <;> rw [exPair2_disp _ (by omega)] <;> decide

/-- Non-vacuity of `eq:last-even` and of the residual states: the index set of the sum is
nonempty at `k = 1`, and `exists_residual` applies. -/
example : ∃ S J, S ∈ (maxOf exPair2.ideal Letter.O).powersetCard 1 ∧
      J ∈ maxOf (exPair2.ideal \ S) Letter.E := by
  refine ⟨{(0,3)}, (0,2), ?_, ?_⟩
  · rw [mem_powersetCard, exPair2_ideal]
    refine ⟨?_, by simp⟩
    intro a ha
    rw [mem_singleton] at ha
    subst ha
    rw [mem_maxOf]
    refine ⟨by decide, by decide, ?_⟩
    intro b hb hs
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ivl.ssub, Ivl.sub] at hs
  · rw [exPair2_ideal, mem_maxOf]
    refine ⟨by decide, by decide, ?_⟩
    intro b hb hs
    simp only [mem_sdiff, mem_insert, mem_singleton] at hb
    obtain ⟨hb, hb3⟩ := hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ivl.ssub, Ivl.sub] at hs hb3

example : ∃ F' : FlagPair 2 (1 + 1 - 1),
    F'.target = stateOfIdeal 2 (exPair2.ideal \ ({(0, 3)} ∪ {(0, 2)})) ∧
      F'.area + 1 = exPair2.area := by
  refine exPair2.exists_residual (k := 1) (S := {(0, 3)}) (J := (0, 2)) ?_ ?_
  · rw [mem_powersetCard, exPair2_ideal]
    refine ⟨?_, by simp⟩
    intro a ha
    rw [mem_singleton] at ha
    subst ha
    rw [mem_maxOf]
    refine ⟨by decide, by decide, ?_⟩
    intro b hb hs
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ivl.ssub, Ivl.sub] at hs
  · rw [exPair2_ideal, mem_maxOf]
    refine ⟨by decide, by decide, ?_⟩
    intro b hb hs
    simp only [mem_sdiff, mem_insert, mem_singleton] at hb
    obtain ⟨hb, hb3⟩ := hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ivl.ssub, Ivl.sub] at hs hb3

end SkewParityWord
