-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/Bodies.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-!
# Near concatenation of compositions and the windows of a body sequence

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`): the near words `P_- = B_1 ⊙ ⋯ ⊙ B_{B-1}` and
`P_+ = B_2 ⊙ ⋯ ⊙ B_B` of successive bodies.

`⊙` is near concatenation of compositions (Billera--Thomas--van Willigenburg): for
`α = (α_1, …, α_k)` and `β = (β_1, …, β_l)`, `α ⊙ β = (α_1, …, α_{k-1}, α_k + β_1, β_2, …, β_l)`,
the last part of `α` merging with the first part of `β`; concatenation `α · β` is the other
operation.  A body is a composition (its row lengths); a window of a body sequence is the near
concatenation of consecutive bodies.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- Near concatenation of compositions, as lists of parts: the last part of the first merges with
the first part of the second. -/
def nearConcat : List ℕ → List ℕ → List ℕ
  | [], β => β
  | [a], [] => [a]
  | [a], b :: β => (a + b) :: β
  | a :: a' :: α, β => a :: nearConcat (a' :: α) β

scoped infixl:65 " ⊙ " => nearConcat

@[simp] theorem nearConcat_nil_left (β : List ℕ) : nearConcat [] β = β := rfl

@[simp] theorem nearConcat_nil_right (α : List ℕ) : nearConcat α [] = α := by
  induction α with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons a' t => simp only [nearConcat, ih]

/-- The defining description: the last part of `α` plus the first of `β`. -/
theorem nearConcat_eq {α β : List ℕ} (hα : α ≠ []) (hβ : β ≠ []) :
    nearConcat α β = α.dropLast ++ (α.getLast hα + β.head hβ) :: β.tail := by
  induction α with
  | nil => exact absurd rfl hα
  | cons a t ih =>
    cases t with
    | nil =>
      obtain ⟨b, β, rfl⟩ := List.exists_cons_of_ne_nil hβ
      simp [nearConcat]
    | cons a' t =>
      simp only [nearConcat, ih (by simp), List.dropLast_cons₂, List.cons_append]
      rfl

/-- Near concatenation adds the totals. -/
theorem sum_nearConcat (α β : List ℕ) : (nearConcat α β).sum = α.sum + β.sum := by
  induction α with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => cases β <;> simp [nearConcat]; omega
    | cons a' t => simp only [nearConcat, List.sum_cons, ih]; omega

/-- Near concatenation has one part fewer than concatenation when both are nonempty. -/
theorem length_nearConcat {α β : List ℕ} (hα : α ≠ []) (hβ : β ≠ []) :
    (nearConcat α β).length + 1 = α.length + β.length := by
  induction α with
  | nil => exact absurd rfl hα
  | cons a t ih =>
    cases t with
    | nil =>
      obtain ⟨b, β, rfl⟩ := List.exists_cons_of_ne_nil hβ
      simp [nearConcat]; omega
    | cons a' t => simp only [nearConcat, List.length_cons, ih (by simp)]; omega

theorem nearConcat_ne_nil {α : List ℕ} (hα : α ≠ []) (β : List ℕ) : nearConcat α β ≠ [] := by
  induction α with
  | nil => exact absurd rfl hα
  | cons a t ih =>
    cases t with
    | nil => cases β <;> simp [nearConcat]
    | cons a' t => simp [nearConcat]

theorem nearConcat_cons_of_ne_nil (a : ℕ) {x : List ℕ} (hx : x ≠ []) (β : List ℕ) :
    nearConcat (a :: x) β = a :: nearConcat x β := by
  obtain ⟨a', t, rfl⟩ := List.exists_cons_of_ne_nil hx
  rfl

/-- Near concatenation is associative. -/
theorem nearConcat_assoc (α β γ : List ℕ) :
    nearConcat (nearConcat α β) γ = nearConcat α (nearConcat β γ) := by
  induction α with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      cases β with
      | nil => simp
      | cons b β =>
        cases β with
        | nil => cases γ <;> simp [nearConcat, add_assoc]
        | cons b' β => cases γ <;> simp [nearConcat, add_assoc]
    | cons a' t =>
      rw [nearConcat, nearConcat_cons_of_ne_nil a (nearConcat_ne_nil (by simp) β), ih]
      rfl

/-- The near concatenation of a nonempty list of bodies, left to right. -/
def nearWord : List (List ℕ) → List ℕ
  | [] => []
  | B :: Bs => Bs.foldl nearConcat B

/-- The window `P_- = B_1 ⊙ ⋯ ⊙ B_{n-1}` of a sequence of `n` bodies. -/
def windowMinus (B : ℕ → List ℕ) (n : ℕ) : List ℕ := nearWord ((List.range (n - 1)).map B)

/-- The window `P_+ = B_2 ⊙ ⋯ ⊙ B_n`, indices shifted by one. -/
def windowPlus (B : ℕ → List ℕ) (n : ℕ) : List ℕ :=
  nearWord ((List.range (n - 1)).map fun i => B (i + 1))

/-- With equal bodies, the two windows coincide. -/
theorem window_eq_of_const (b : List ℕ) (n : ℕ) :
    windowMinus (fun _ => b) n = windowPlus (fun _ => b) n := rfl

end SkewRibbonPeriod
