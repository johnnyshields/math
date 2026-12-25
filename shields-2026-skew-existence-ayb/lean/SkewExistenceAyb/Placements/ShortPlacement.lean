/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CycleDescent

/-!
# Two placements asking only for the grades below `b`

`Placement` asks the arm values at every grade.  A comparison measures the lists only at grades
below `b`; the higher grades vanish on each placement because no entry of reach `T + b` or more
survives there.  `ShortPlacement` records two placements in that form, in any two domains, and
gives `eq:shifted-upper` at the reach `T` for any family of differences `D`.

* `ShortPlacement.identity`: the sum vanishes.
* `orderedAbove_of_short`: from short placements at every test of reach above `c`.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns Finset

variable {d b M : ℕ} {K : Type*} [Field K]

/-- Two placements of one test: reach `T`, start `x`, shift residue `r`. -/
structure ShortPlacement (hbM : b ∣ M) (F : ℕ → ZMod b → K) (h : ℕ) (D : ℕ → ZMod M → K)
    (T : ℕ) (x : ZMod M) (r : ZMod b) where
  B₁ : Board K
  B₂ : Board K
  y₁ : ℕ
  y₂ : ℕ
  t : ℕ
  I₁ : ℕ
  I₂ : ℕ
  reach₁ : B₁.e = h
  reach₂ : B₂.e = h
  t_pos : 0 < t
  t_le₁ : t ≤ B₁.l
  t_le₂ : t ≤ B₂.l
  arms₁ : PlacedArms B₁ (b - 1) y₁ T t I₁ (y₁ + T)
    (fun u => F u (ZMod.castHom hbM (ZMod b) x + r)) (fun u => F u (r + u))
    (fun u => F u (ZMod.castHom hbM (ZMod b) x + T - h + u))
  arms₂ : PlacedArms B₂ (b - 1) y₂ T t I₂ (y₂ + T)
    (fun u => F u (ZMod.castHom hbM (ZMod b) x + r)) (fun u => F u (r + u))
    (fun u => F u (ZMod.castHom hbM (ZMod b) x + T - h + u))
  large₁ : ∀ (z : ℤ) (T' : ℕ), T + b ≤ T' → B₁.ent z (z + T') = 0
  large₂ : ∀ (z : ℤ) (T' : ℕ), T + b ≤ T' → B₂.ent z (z + T') = 0
  /-- The shift is `t - h`, of residue `r`. -/
  shift_eq : (t : ℤ) = h + shift h r
  deriv_eq : B₁.deriv I₁ (B₁.l - (y₁ + T)) (B₁.l - t)
    = B₂.deriv I₂ (B₂.l - (y₂ + T)) (B₂.l - t)
  quad_eq : quadPart B₁.X I₁ (B₁.l - (y₁ + T)) (B₁.l - t)
    = quadPart B₂.X I₂ (B₂.l - (y₂ + T)) (B₂.l - t)
  /-- The fixed term at the opening is common. -/
  fixed_open : ∀ u < b, F u (ZMod.castHom hbM (ZMod b) x + T - h + u)
    * (B₁.ent ((t : ℤ) - T - u) t - B₂.ent ((t : ℤ) - T - u) t) = 0
  /-- The fixed term at the closing is common. -/
  fixed_close : ∀ u < b, F u (ZMod.castHom hbM (ZMod b) x + r)
    * (B₁.ent ((B₁.l : ℤ) - t) ((B₁.l : ℤ) - t + T + u)
      - B₂.ent ((B₂.l : ℤ) - t) ((B₂.l : ℤ) - t + T + u)) = 0
  /-- The first moving family reads the difference at start `x - u`. -/
  first : ∀ u < b, (F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u))
    * (B₁.ent ((y₁ : ℤ) - u) ((y₁ + T : ℕ) : ℤ) - B₂.ent ((y₂ : ℤ) - u) ((y₂ + T : ℕ) : ℤ)
      - D (T + u) (x - u)) = 0
  /-- The second moving family reads the difference at start `x + s`. -/
  second : ∀ u < b, (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
    * (B₁.ent I₁ (((y₁ + T : ℕ) : ℤ) + shift h r + u)
      - B₂.ent I₂ (((y₂ + T : ℕ) : ℤ) + shift h r + u)
      - D (T + u) (x + (shift h r : ZMod M))) = 0

variable {hbM : b ∣ M} {F : ℕ → ZMod b → K} {h : ℕ} {D : ℕ → ZMod M → K} {T : ℕ} {x : ZMod M}
  {r : ZMod b}

/-- **`eq:shifted-upper`** from two short placements. -/
theorem ShortPlacement.identity [NeZero b] (P : ShortPlacement hbM F h D T x r) :
    ∑ u ∈ range b,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * D (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
          * D (T + u) (x + (shift h r : ZMod M))) = 0 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have side : ∀ (B : Board K) (y I : ℕ), B.e = h → 0 < P.t → P.t ≤ B.l →
      PlacedArms B (b - 1) y T P.t I (y + T)
        (fun u => F u (ZMod.castHom hbM (ZMod b) x + r)) (fun u => F u (r + u))
        (fun u => F u (ZMod.castHom hbM (ZMod b) x + T - h + u)) →
      (∀ (z : ℤ) (T' : ℕ), T + b ≤ T' → B.ent z (z + T') = 0) →
      B.deriv I (B.l - (y + T)) (B.l - P.t)
        = ∑ u ∈ range b, B.arms (y : ℤ) T P.t I (y + T) u
          + quadPart B.X I (B.l - (y + T)) (B.l - P.t) := by
    intro B y I _ t0 tl A large
    have h1 := B.ordered_arms (x := (y : ℤ)) (T := T) (t := P.t) (I := I) (J := y + T)
      (U := B.e + B.l + b + 1) A.row_eq (by push_cast; ring) A.row_le A.col_le t0 tl (by omega)
    rw [h1]
    congr 1
    refine (sum_subset (range_mono (by omega)) fun u _ hu => ?_).symm
    have bu : b ≤ u := by
      rw [mem_range] at hu
      omega
    have z : ∀ a c : ℤ, c = a + ((T + u : ℕ) : ℤ) → B.ent a c = 0 := fun a c e => by
      rw [e]
      exact large a (T + u) (by omega)
    have hI := A.row_eq
    unfold Board.arms
    rw [z ((y : ℤ) - u) ((y + T : ℕ) : ℤ) (by push_cast; ring),
      z I (((y + T : ℕ) : ℤ) + P.t - B.e + u) (by rw [hI]; push_cast; ring),
      z ((P.t : ℤ) - T - u) P.t (by push_cast; ring),
      z ((B.l : ℤ) - P.t) ((B.l : ℤ) - P.t + T + u) (by push_cast; ring)]
    ring
  have h1 := side P.B₁ P.y₁ P.I₁ P.reach₁ P.t_pos P.t_le₁ P.arms₁ P.large₁
  have h2 := side P.B₂ P.y₂ P.I₂ P.reach₂ P.t_pos P.t_le₂ P.arms₂ P.large₂
  rw [P.deriv_eq, P.quad_eq, h2] at h1
  have key := sub_eq_zero.2 (add_right_cancel h1).symm
  rw [← sum_sub_distrib] at key
  refine Eq.trans (sum_congr rfl fun u hu => ?_) key
  have ub := mem_range.1 hu
  have ug : u ≤ b - 1 := by omega
  have s₁ : ((P.y₁ + T : ℕ) : ℤ) + P.t - P.B₁.e + u = ((P.y₁ + T : ℕ) : ℤ) + shift h r + u := by
    rw [P.reach₁, P.shift_eq]; ring
  have s₂ : ((P.y₂ + T : ℕ) : ℤ) + P.t - P.B₂.e + u = ((P.y₂ + T : ℕ) : ℤ) + shift h r + u := by
    rw [P.reach₂, P.shift_eq]; ring
  unfold Board.arms
  rw [s₁, s₂, P.arms₁.start u ug, P.arms₂.start u ug, P.arms₁.shifted u ug,
    P.arms₂.shifted u ug, P.arms₁.ending u ug, P.arms₂.ending u ug]
  linear_combination -(P.first u ub) - P.second u ub + P.fixed_open u ub + P.fixed_close u ub

/-- **`eq:shifted-upper` above `c`** from short placements at every admissible test. -/
theorem orderedAbove_of_short [NeZero b] {hdb : d ∣ b} {c : ℕ}
    (place : ∀ T, c < T → ∀ (x : ZMod M) (r : ZMod b), res hdb hbM x ≠ 0 →
      res hdb hbM x + ZMod.castHom hdb (ZMod d) r ≠ 0 →
        Nonempty (ShortPlacement hbM F h D T x r)) :
    OrderedAbove hdb hbM F h b D c := fun T cT x r hx hr _ =>
  (place T cT x r hx hr).elim fun P => P.identity

end SkewExistenceAyb.Placements
