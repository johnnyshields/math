/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Counting a class along a factorization (`rs:class-size`)

Along an irreducible factorization the class of each prefix is the union of the two images of the
class of the previous prefix, under the composition maps made with the mark and with its half-turn.
Each map is injective; for a symmetric factor the two maps agree, and otherwise the two images are
disjoint.  The class therefore doubles exactly at the nonsymmetric factors.
-/

namespace SkewRestorationBash

open Finset

variable {α : Type*} [DecidableEq α]

/-- One step of the factorization: the two composition maps, and whether the factor is symmetric. -/
structure ClassStep (α : Type*) where
  f : α → α
  g : α → α
  symmetric : Bool

/-- The class of the next prefix. -/
def ClassStep.next (s : ClassStep α) (C : Finset α) : Finset α := C.image s.f ∪ C.image s.g

/-- The step is admissible on `C`: both maps are injective there, and a symmetric step has equal
maps while a nonsymmetric step has disjoint images. -/
def ClassStep.Admissible (s : ClassStep α) (C : Finset α) : Prop :=
  Set.InjOn s.f C ∧ Set.InjOn s.g C ∧
    (if s.symmetric then ∀ x ∈ C, s.f x = s.g x else Disjoint (C.image s.f) (C.image s.g))

theorem ClassStep.card_next (s : ClassStep α) (C : Finset α) (h : s.Admissible C) :
    (s.next C).card = (if s.symmetric then 1 else 2) * C.card := by
  obtain ⟨hf, hg, h⟩ := h
  unfold ClassStep.next
  cases hs : s.symmetric
  · rw [hs] at h
    simp only [Bool.false_eq_true, if_false] at h ⊢
    rw [Finset.card_union_of_disjoint h, Finset.card_image_of_injOn hf,
      Finset.card_image_of_injOn hg]
    ring
  · rw [hs] at h
    simp only [if_true] at h ⊢
    have : C.image s.g = C.image s.f := Finset.image_congr fun x hx => (h x hx).symm
    rw [this, Finset.union_self, Finset.card_image_of_injOn hf, one_mul]

/-- The classes along a list of steps, starting from `C₀`. -/
def classAlong : List (ClassStep α) → Finset α → Finset α
  | [], C => C
  | s :: l, C => classAlong l (s.next C)

/-- Every step of the list is admissible on the class it acts on. -/
def AllAdmissible : List (ClassStep α) → Finset α → Prop
  | [], _ => True
  | s :: l, C => s.Admissible C ∧ AllAdmissible l (s.next C)

/-- **The class has size `|C₀| · 2^r`**, where `r` counts the nonsymmetric steps. -/
theorem card_classAlong (l : List (ClassStep α)) (C : Finset α) (h : AllAdmissible l C) :
    (classAlong l C).card = C.card * 2 ^ (l.filter fun s => !s.symmetric).length := by
  induction l generalizing C with
  | nil => simp [classAlong]
  | cons s l ih =>
    obtain ⟨hs, hl⟩ := h
    rw [classAlong, ih _ hl, s.card_next C hs]
    cases hsym : s.symmetric <;> simp [List.filter_cons, hsym, pow_succ] <;> ring

/-- The class of the chartless first factor is its rotation orbit, of size one or two. -/
theorem card_rotation_orbit (x y : α) :
    ({x, y} : Finset α).card = if y = x then 1 else 2 := by
  by_cases h : y = x
  · simp [h]
  · rw [Finset.card_pair (Ne.symm h)]; simp [h]

/-- **`|[F]| = 2^r`.**  Starting from the rotation orbit `{x, ρ x}` of the chartless first factor,
the class has size `2^r`, where `r` counts the factors not fixed by the half-turn, the first factor
included. -/
theorem card_class_size (l : List (ClassStep α)) (x y : α) (h : AllAdmissible l {x, y}) :
    (classAlong l {x, y}).card =
      2 ^ ((if y = x then 0 else 1) + (l.filter fun s => !s.symmetric).length) := by
  rw [card_classAlong l _ h, card_rotation_orbit, pow_add]
  by_cases hy : y = x <;> simp [hy]

end SkewRestorationBash
