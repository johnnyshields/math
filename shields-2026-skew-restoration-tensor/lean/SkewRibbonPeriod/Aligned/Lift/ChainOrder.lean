-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/ChainOrder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/ChainOrder.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/ChainOrder.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorLinks
import SkewRibbonPeriod.Aligned.Lift.NumeratorData

/-!
# Positions in the ordered conormal chain

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): the ordered
list of occurrences `G_1, …, G_e` and the numerators between consecutive ones.

For an ordered disjoint list of occurrences, the first, consecutive and last numerators are
members of `Chain.chainList` (`mem_chainList_first`, `mem_chainList_mid`, `mem_chainList_last`),
and every other occurrence lies wholly before or after the two ends of a numerator
(`first_hz`, `mid_hz`, `last_hz`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

namespace Chain

variable {R : Type*} [CommRing R]

theorem mem_chainList_first (f : ℕ → ℕ → R) (n : ℕ) (y : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    win f 0 0 (y.1 + y.2 - 1) ∈ chainList f 0 n (y :: l) := by
  simp [chainList]

theorem mem_chainList_mid (f : ℕ → ℕ → R) :
    ∀ (pre : List (ℕ × ℕ)) (x y : ℕ × ℕ) (post : List (ℕ × ℕ)) (o n : ℕ),
      win f x.1 x.1 (y.1 + y.2 - 1 - x.1) ∈ chainList f o n (pre ++ x :: y :: post) := by
  intro pre
  induction pre with
  | nil => intro x y post o n; simp [chainList]
  | cons z pre ih =>
    intro x y post o n
    simp only [List.cons_append, chainList, List.mem_cons]
    exact Or.inr (ih x y post _ _)

theorem mem_chainList_last (f : ℕ → ℕ → R) (N : ℕ) :
    ∀ (pre : List (ℕ × ℕ)) (x : ℕ × ℕ) (o n : ℕ), o + n = N → (∀ z ∈ pre, z.1 ≤ N) →
      win f x.1 x.1 (N - x.1) ∈ chainList f o n (pre ++ [x]) := by
  intro pre
  induction pre with
  | nil => intro x o n h _; simp [chainList, h]
  | cons z pre ih =>
    intro x o n h hz
    simp only [List.cons_append, chainList, List.mem_cons]
    have := hz z (by simp)
    exact Or.inr (ih x _ _ (by omega) (fun w hw => hz w (List.mem_cons_of_mem _ hw)))

end Chain

theorem first_hz {L : List (ℕ × ℕ)} (hdisj : Chain.Disjoint L)
    (hord : L.Pairwise fun x y => x.1 < y.1) {y : ℕ × ℕ} {l : List (ℕ × ℕ)} (hL : L = y :: l) :
    ∀ z ∈ L, z = y ∨ y.1 + y.2 ≤ z.1 := by
  subst hL
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact Or.inl rfl
  · right
    have hlt := (List.pairwise_cons.mp hord).1 z hz
    rcases hdisj.sep (List.mem_cons_self) (List.mem_cons_of_mem _ hz) with h | h | h
    · subst h; omega
    · exact h
    · have := (hdisj.1 y List.mem_cons_self).2; omega

theorem last_hz {L : List (ℕ × ℕ)} (hdisj : Chain.Disjoint L)
    (hord : L.Pairwise fun x y => x.1 < y.1) {x : ℕ × ℕ} {pre : List (ℕ × ℕ)}
    (hL : L = pre ++ [x]) : ∀ z ∈ L, z = x ∨ z.1 + z.2 ≤ x.1 := by
  subst hL
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · right
    have hlt := (List.pairwise_append.mp hord).2.2 z hz x (by simp)
    rcases hdisj.sep (List.mem_append_left _ hz) (y := x) (List.mem_append_right _ (by simp)) with h | h | h
    · subst h; omega
    · exact h
    · have := (hdisj.1 z (List.mem_append_left _ hz)).2; omega
  · left
    simpa using hz

theorem mid_hz {L : List (ℕ × ℕ)} (hdisj : Chain.Disjoint L)
    (hord : L.Pairwise fun x y => x.1 < y.1) {x y : ℕ × ℕ} {pre post : List (ℕ × ℕ)}
    (hL : L = pre ++ x :: y :: post) :
    x.1 + x.2 ≤ y.1 ∧ ∀ z ∈ L, z = x ∨ z = y ∨ z.1 + z.2 ≤ x.1 ∨ y.1 + y.2 ≤ z.1 := by
  subst hL
  have hxm : x ∈ pre ++ x :: y :: post := by simp
  have hym : y ∈ pre ++ x :: y :: post := by simp
  have hxy : x.1 < y.1 := by
    have := List.pairwise_append.mp hord
    have := (List.pairwise_cons.mp this.2.1).1 y (by simp)
    exact this
  have hsep : x.1 + x.2 ≤ y.1 := by
    rcases hdisj.sep hxm hym with h | h | h
    · subst h; omega
    · exact h
    · have := (hdisj.1 x hxm).2; omega
  refine ⟨hsep, fun z hz => ?_⟩
  rcases List.mem_append.mp hz with hz | hz
  · right; right; left
    have hlt := (List.pairwise_append.mp hord).2.2 z hz x (by simp)
    rcases hdisj.sep (List.mem_append_left _ hz) hxm with h | h | h
    · subst h; omega
    · exact h
    · have := (hdisj.1 z (List.mem_append_left _ hz)).2; omega
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr (Or.inl rfl)
      · right; right; right
        have hlt := (List.pairwise_append.mp hord).2.1
        have h2 := (List.pairwise_cons.mp hlt).2
        have hlt2 := (List.pairwise_cons.mp h2).1 z hz
        rcases hdisj.sep hym (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hz))) with h | h | h
        · subst h; omega
        · exact h
        · have := (hdisj.1 y hym).2; omega

end SkewRibbonPeriod
