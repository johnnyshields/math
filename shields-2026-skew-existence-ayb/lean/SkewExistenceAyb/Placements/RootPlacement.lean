/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Board
import SkewExistenceAyb.Placements.Domains
import SkewExistenceAyb.FullDiagonal.WordData

/-!
# Two placements in the root domain

`eq:shifted-upper` of `lem:two-offsets` and `lem:two-caps` for two interior starts, both read in
the domain of the whole comparison.  The two fixed terms are then the same entries and cancel,
and the grades above `g` vanish on each placement because no entry of reach above `T + g` survives.
What is asked of the lists is their value at the grades up to `g` at the positions used.

Starts near the ends of the word, where a second domain is needed, are not covered.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.FullDiagonal SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Finset

variable {K : Type*} [CommRing K]

/-- The values of the lists used by one placement of the test with start `y`, reach `T` and
shift `s`: `P u` at the row, `Q u` at the second derivative position, `R u` at the column. -/
structure PlacedArms (B : Board K) (g y T t I J : ℕ) (P Q R : ℕ → K) : Prop where
  row_eq : (I : ℤ) = y + t - B.e
  col_eq : J = y + T
  row_le : I ≤ B.l
  col_le : J ≤ B.l
  start : ∀ u ≤ g, B.arm u I = P u
  shifted : ∀ u ≤ g, B.arm u (B.l - t) = -Q u
  ending : ∀ u ≤ g, B.arm u (B.l - J) = -R u

/-- `PlacedArms` where the values at the shifted position and at the column enter only through
their products with the differences of the entries they multiply, the form in which a value not
given by the lists is used. -/
structure GridArms (B : Board K) (g y T t I J : ℕ) (P Q R : ℕ → K) : Prop where
  row_eq : (I : ℤ) = y + t - B.e
  col_eq : J = y + T
  row_le : I ≤ B.l
  col_le : J ≤ B.l
  start : ∀ u ≤ g, B.arm u I = P u
  shifted : ∀ u ≤ g, (B.arm u (B.l - t) + Q u)
    * (B.ent ((y : ℤ) - u) J - B.ent I ((J : ℤ) + t - B.e + u)) = 0
  ending : ∀ u ≤ g, (B.arm u (B.l - J) + R u)
    * (B.ent ((t : ℤ) - T - u) t - B.ent I ((J : ℤ) + t - B.e + u)) = 0

/-- **`eq:shifted-upper` from two placements**, when the grades above `g` contribute equally. -/
theorem root_identity_tail (B : Board K) {g y₁ y₂ T t I₁ I₂ J₁ J₂ : ℕ} {P Q R : ℕ → K}
    (tail : ∀ u, g < u → B.arms (y₁ : ℤ) T t I₁ J₁ u = B.arms (y₂ : ℤ) T t I₂ J₂ u)
    (t0 : 0 < t) (tl : t ≤ B.l)
    (A₁ : GridArms B g y₁ T t I₁ J₁ P Q R) (A₂ : GridArms B g y₂ T t I₂ J₂ P Q R)
    (deriv : B.deriv I₁ (B.l - J₁) (B.l - t) = B.deriv I₂ (B.l - J₂) (B.l - t))
    (quad : quadPart B.X I₁ (B.l - J₁) (B.l - t) = quadPart B.X I₂ (B.l - J₂) (B.l - t)) :
    ∑ u ∈ range (g + 1),
      ((P u - Q u) * (B.ent ((y₁ : ℤ) - u) J₁ - B.ent ((y₂ : ℤ) - u) J₂)
        + (R u + Q u) * (B.ent I₁ ((J₁ : ℤ) + t - B.e + u)
          - B.ent I₂ ((J₂ : ℤ) + t - B.e + u))) = 0 := by
  set U := B.e + B.l + g + 1 with hU
  have h1 := B.ordered_arms (x := (y₁ : ℤ)) (T := T) (t := t) (I := I₁) (J := J₁) (U := U)
    A₁.row_eq (by rw [A₁.col_eq]; push_cast; ring) A₁.row_le A₁.col_le t0 tl (by omega)
  have h2 := B.ordered_arms (x := (y₂ : ℤ)) (T := T) (t := t) (I := I₂) (J := J₂) (U := U)
    A₂.row_eq (by rw [A₂.col_eq]; push_cast; ring) A₂.row_le A₂.col_le t0 tl (by omega)
  rw [deriv, quad, h2] at h1
  have key := sub_eq_zero.2 (add_right_cancel h1).symm
  rw [← sum_sub_distrib] at key
  have cut : ∑ u ∈ range U, (B.arms (y₁ : ℤ) T t I₁ J₁ u - B.arms (y₂ : ℤ) T t I₂ J₂ u)
      = ∑ u ∈ range (g + 1),
        (B.arms (y₁ : ℤ) T t I₁ J₁ u - B.arms (y₂ : ℤ) T t I₂ J₂ u) := by
    refine (sum_subset (range_mono (by omega)) fun u _ hu => ?_).symm
    have gu : g < u := by
      rw [mem_range] at hu
      omega
    rw [tail u gu, sub_self]
  rw [cut] at key
  refine Eq.trans (sum_congr rfl fun u hu => ?_) key
  have ug : u ≤ g := by
    rw [mem_range] at hu
    omega
  unfold Board.arms
  rw [A₁.start u ug, A₂.start u ug]
  linear_combination -(A₁.shifted u ug) + A₂.shifted u ug - A₁.ending u ug + A₂.ending u ug

/-- **`eq:shifted-upper` from two interior placements in one domain.** -/
theorem root_identity_grid (B : Board K) {g y₁ y₂ T t I₁ I₂ J₁ J₂ : ℕ} {P Q R : ℕ → K}
    (large : ∀ (x : ℤ) (T' : ℕ), T + g < T' → B.ent x (x + T') = 0)
    (t0 : 0 < t) (tl : t ≤ B.l)
    (A₁ : GridArms B g y₁ T t I₁ J₁ P Q R) (A₂ : GridArms B g y₂ T t I₂ J₂ P Q R)
    (deriv : B.deriv I₁ (B.l - J₁) (B.l - t) = B.deriv I₂ (B.l - J₂) (B.l - t))
    (quad : quadPart B.X I₁ (B.l - J₁) (B.l - t) = quadPart B.X I₂ (B.l - J₂) (B.l - t)) :
    ∑ u ∈ range (g + 1),
      ((P u - Q u) * (B.ent ((y₁ : ℤ) - u) J₁ - B.ent ((y₂ : ℤ) - u) J₂)
        + (R u + Q u) * (B.ent I₁ ((J₁ : ℤ) + t - B.e + u)
          - B.ent I₂ ((J₂ : ℤ) + t - B.e + u))) = 0 := by
  refine root_identity_tail B (fun u gu => ?_) t0 tl A₁ A₂ deriv quad
  -- above `g` every entry vanishes
  have far : ∀ (y I J : ℕ) (_ : (I : ℤ) = y + t - B.e) (_ : J = y + T), ∀ u, g < u →
      B.arms (y : ℤ) T t I J u = 0 := by
    intro y I J hI hJ u gu
    have z : ∀ x z : ℤ, z = x + ((T + u : ℕ) : ℤ) → B.ent x z = 0 := fun x z e => by
      rw [e]
      exact large x (T + u) (by omega)
    unfold Board.arms
    rw [z ((y : ℤ) - u) J (by rw [hJ]; push_cast; ring),
      z I ((J : ℤ) + t - B.e + u) (by rw [hI, hJ]; push_cast; ring),
      z ((t : ℤ) - T - u) t (by push_cast; ring),
      z ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) (by push_cast; ring)]
    ring
  rw [far y₁ I₁ J₁ A₁.row_eq A₁.col_eq u gu, far y₂ I₂ J₂ A₂.row_eq A₂.col_eq u gu]

/-- `root_identity_grid` with the column values given by the lists. -/
theorem root_identity (B : Board K) {g y₁ y₂ T t I₁ I₂ J₁ J₂ : ℕ} {P Q R : ℕ → K}
    (large : ∀ (x : ℤ) (T' : ℕ), T + g < T' → B.ent x (x + T') = 0)
    (t0 : 0 < t) (tl : t ≤ B.l)
    (A₁ : PlacedArms B g y₁ T t I₁ J₁ P Q R) (A₂ : PlacedArms B g y₂ T t I₂ J₂ P Q R)
    (deriv : B.deriv I₁ (B.l - J₁) (B.l - t) = B.deriv I₂ (B.l - J₂) (B.l - t))
    (quad : quadPart B.X I₁ (B.l - J₁) (B.l - t) = quadPart B.X I₂ (B.l - J₂) (B.l - t)) :
    ∑ u ∈ range (g + 1),
      ((P u - Q u) * (B.ent ((y₁ : ℤ) - u) J₁ - B.ent ((y₂ : ℤ) - u) J₂)
        + (R u + Q u) * (B.ent I₁ ((J₁ : ℤ) + t - B.e + u)
          - B.ent I₂ ((J₂ : ℤ) + t - B.e + u))) = 0 := by
  have grid : ∀ {y I J : ℕ}, PlacedArms B g y T t I J P Q R → GridArms B g y T t I J P Q R :=
    fun A => ⟨A.row_eq, A.col_eq, A.row_le, A.col_le, A.start, fun u ug => by
      rw [A.shifted u ug, neg_add_cancel, zero_mul], fun u ug => by
      rw [A.ending u ug, neg_add_cancel, zero_mul]⟩
  exact root_identity_grid B large t0 tl (grid A₁) (grid A₂) deriv quad

/-- **`eq:shifted-upper` at two interior starts of a comparison of two diagrams**, with no proper
item of the first word wider than `g`.  The derivative condition is met when the differentiated
entries of the difference agree, the quadratic one when the lists repeat. -/
theorem coequal_root_identity {N H g y₁ y₂ T t I₁ I₂ J₁ J₂ : ℕ} {F G : Diagram}
    (h : Coequal F G N)
    (hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0)
    (short : ShortItems F g) {P Q R : ℕ → HField} (t0 : 0 < t) (tl : t ≤ N)
    (A₁ : PlacedArms (h.turn.board H hr) g y₁ T t I₁ J₁ P Q R)
    (A₂ : PlacedArms (h.turn.board H hr) g y₂ T t I₂ J₂ P Q R)
    (entry : SkewExistenceAyb.ent h.turn.xM I₁ (N - J₁)
      = SkewExistenceAyb.ent h.turn.xM I₂ (N - J₂))
    (quad : quadPart (SkewExistenceAyb.ent h.turn.xM) I₁ (N - J₁) (N - t)
      = quadPart (SkewExistenceAyb.ent h.turn.xM) I₂ (N - J₂) (N - t)) :
    ∑ u ∈ range (g + 1),
      ((P u - Q u) * ((h.turn.board H hr).ent ((y₁ : ℤ) - u) J₁
          - (h.turn.board H hr).ent ((y₂ : ℤ) - u) J₂)
        + (R u + Q u) * ((h.turn.board H hr).ent I₁ ((J₁ : ℤ) + t - H + u)
          - (h.turn.board H hr).ent I₂ ((J₂ : ℤ) + t - H + u))) = 0 := by
  have large : ∀ (x : ℤ) (T' : ℕ), T + g < T' → (h.turn.board H hr).ent x (x + T') = 0 := by
    intro x T' gT'
    have gT : g < T' := by omega
    by_cases v : 0 ≤ x ∧ x + T' ≤ N
    · exact large_of_short (h := h.turn) (hreach := hr) short T' x gT (by unfold Valid; omega)
    · change cint _ x ((N : ℤ) - (x + T')) = 0
      unfold cint
      exact ite_eq_right (by omega)
  exact root_identity (h.turn.board H hr) large t0 tl A₁ A₂
    (h.turn.board_deriv_congr hr entry) quad

end SkewExistenceAyb.Placements
