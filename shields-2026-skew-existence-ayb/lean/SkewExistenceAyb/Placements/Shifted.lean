/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Board
import SkewExistenceAyb.Columns.DescendingReach

/-!
# The difference of the ordered identity at two placements

`eq:shifted-upper` (and, with the slab lists, `eq:short-arms`) obtained by subtracting
`eq:ordered` at two placements, each read in its own domain.  `Placement` lists what the two
placements have to satisfy: a common differentiated derivative and quadratic part, the lists as
the multipliers, common fixed terms, and the individual differences as the values of the two
moving families, each of the last two only up to a vanishing multiplier.

With the descending comparison this gives the first step of `lem:two-offsets` and
`lem:two-caps` from the placements.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns

variable {d b M : ℕ} {K : Type*} [Field K]

/-- Two placements of one test: reach `T`, start `x`, shift `s` of residue `r` with
`1 ≤ h + s ≤ b`, each read in a domain of reach `h`. -/
structure Placement (hbM : b ∣ M) (F : ℕ → ZMod b → K) (h U : ℕ) (D : ℕ → ZMod M → K) (T : ℕ)
    (x : ZMod M) (r : ZMod b) where
  B₁ : Board K
  B₂ : Board K
  x₁ : ℤ
  x₂ : ℤ
  t : ℕ
  I₁ : ℕ
  I₂ : ℕ
  J₁ : ℕ
  J₂ : ℕ
  reach₁ : B₁.e = h
  reach₂ : B₂.e = h
  bound₁ : h + B₁.l < U
  bound₂ : h + B₂.l < U
  t_eq : (t : ℤ) = h + shift h r
  t_pos : 0 < t
  t_le₁ : t ≤ B₁.l
  t_le₂ : t ≤ B₂.l
  I_eq₁ : (I₁ : ℤ) = x₁ + shift h r
  I_eq₂ : (I₂ : ℤ) = x₂ + shift h r
  J_eq₁ : (J₁ : ℤ) = x₁ + T
  J_eq₂ : (J₂ : ℤ) = x₂ + T
  I_le₁ : I₁ ≤ B₁.l
  I_le₂ : I₂ ≤ B₂.l
  J_le₁ : J₁ ≤ B₁.l
  J_le₂ : J₂ ≤ B₂.l
  /-- The two derivatives agree. -/
  deriv_eq : B₁.deriv I₁ (B₁.l - J₁) (B₁.l - t) = B₂.deriv I₂ (B₂.l - J₂) (B₂.l - t)
  /-- The two quadratic parts agree. -/
  quad_eq : quadPart B₁.X I₁ (B₁.l - J₁) (B₁.l - t) = quadPart B₂.X I₂ (B₂.l - J₂) (B₂.l - t)
  arm_start₁ : ∀ u < U, B₁.arm u I₁ = F u (ZMod.castHom hbM (ZMod b) x + r)
  arm_start₂ : ∀ u < U, B₂.arm u I₂ = F u (ZMod.castHom hbM (ZMod b) x + r)
  arm_col₁ : ∀ u < U, B₁.arm u (B₁.l - t) = -F u (r + u)
  arm_col₂ : ∀ u < U, B₂.arm u (B₂.l - t) = -F u (r + u)
  arm_end₁ : ∀ u < U, B₁.arm u (B₁.l - J₁) = -F u (ZMod.castHom hbM (ZMod b) x + T - h + u)
  arm_end₂ : ∀ u < U, B₂.arm u (B₂.l - J₂) = -F u (ZMod.castHom hbM (ZMod b) x + T - h + u)
  /-- The fixed term at the opening is common. -/
  fixed_open : ∀ u < U, F u (ZMod.castHom hbM (ZMod b) x + T - h + u)
    * (B₁.ent ((t : ℤ) - T - u) t - B₂.ent ((t : ℤ) - T - u) t) = 0
  /-- The fixed term at the closing is common. -/
  fixed_close : ∀ u < U, F u (ZMod.castHom hbM (ZMod b) x + r)
    * (B₁.ent ((B₁.l : ℤ) - t) ((B₁.l : ℤ) - t + T + u)
      - B₂.ent ((B₂.l : ℤ) - t) ((B₂.l : ℤ) - t + T + u)) = 0
  /-- The first moving family reads the difference at start `x - u`. -/
  first : ∀ u < U, (F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u))
    * (B₁.ent (x₁ - u) J₁ - B₂.ent (x₂ - u) J₂ - D (T + u) (x - u)) = 0
  /-- The second moving family reads the difference at start `x + s`. -/
  second : ∀ u < U, (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
    * (B₁.ent I₁ ((J₁ : ℤ) + shift h r + u) - B₂.ent I₂ ((J₂ : ℤ) + shift h r + u)
      - D (T + u) (x + (shift h r : ZMod M))) = 0

variable {hbM : b ∣ M} {F : ℕ → ZMod b → K} {h U : ℕ} {D : ℕ → ZMod M → K}

/-- **`eq:shifted-upper`** from two placements. -/
theorem Placement.identity {T : ℕ} {x : ZMod M} {r : ZMod b}
    (P : Placement hbM F h U D T x r) :
    ∑ u ∈ Finset.range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * D (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
          * D (T + u) (x + (shift h r : ZMod M))) = 0 := by
  have h1 := P.B₁.ordered_arms (x := P.x₁) (T := T) (t := P.t) (I := P.I₁) (J := P.J₁) (U := U)
    (by rw [P.I_eq₁, P.reach₁, P.t_eq]; ring) P.J_eq₁ P.I_le₁ P.J_le₁ P.t_pos P.t_le₁
    (by rw [P.reach₁]; exact P.bound₁)
  have h2 := P.B₂.ordered_arms (x := P.x₂) (T := T) (t := P.t) (I := P.I₂) (J := P.J₂) (U := U)
    (by rw [P.I_eq₂, P.reach₂, P.t_eq]; ring) P.J_eq₂ P.I_le₂ P.J_le₂ P.t_pos P.t_le₂
    (by rw [P.reach₂]; exact P.bound₂)
  rw [P.deriv_eq, P.quad_eq, h2] at h1
  have key := sub_eq_zero.2 (add_right_cancel h1).symm
  rw [← Finset.sum_sub_distrib] at key
  refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_) key
  have hu' := Finset.mem_range.1 hu
  have s₁ : (P.J₁ : ℤ) + P.t - P.B₁.e + u = P.J₁ + shift h r + u := by
    rw [P.reach₁, P.t_eq]; ring
  have s₂ : (P.J₂ : ℤ) + P.t - P.B₂.e + u = P.J₂ + shift h r + u := by
    rw [P.reach₂, P.t_eq]; ring
  simp only [Board.arms, s₁, s₂, P.arm_start₁ u hu', P.arm_start₂ u hu', P.arm_col₁ u hu',
    P.arm_col₂ u hu', P.arm_end₁ u hu', P.arm_end₂ u hu']
  linear_combination -(P.first u hu') - P.second u hu' + P.fixed_open u hu'
    + P.fixed_close u hu'

/-- The physical placements of a family of differences: every admissible test either vanishes
term by term in the sum, or is placed twice. -/
def Placed (hdb : d ∣ b) (hbM : b ∣ M) (F : ℕ → ZMod b → K) (h U : ℕ)
    (D : ℕ → ZMod M → K) : Prop :=
  ∀ (T : ℕ) (x : ZMod M) (r : ZMod b), res hdb hbM x ≠ 0 →
    res hdb hbM x + ZMod.castHom hdb (ZMod d) r ≠ 0 → ¬(T = 0 ∧ r = -(h : ZMod b)) →
    (∑ u ∈ Finset.range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * D (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
          * D (T + u) (x + (shift h r : ZMod M))) = 0)
      ∨ Nonempty (Placement hbM F h U D T x r)

theorem Placed.orderedAt {hdb : d ∣ b} (H : Placed hdb hbM F h U D) :
    OrderedAt hdb hbM F h U D := fun T x r hx hr hex =>
  (H T x r hx hr hex).elim id fun ⟨P⟩ => P.identity

/-- **The first step of `lem:two-offsets` and `lem:two-caps` from the placements**: with both
headings placed, every difference is compared at `d`.  The turned differences are placed in the
turned domains (`ent_board_rot`). -/
theorem compared_of_placed [CharZero K] [NeZero d] [NeZero b] [NeZero M] {hdb : d ∣ b}
    {B : ZMod d → K} {c : ℕ} (L : Lists hdb B F c h) (hU : 0 < U) {κ : ZMod M}
    (hκ : res hdb hbM κ = c) (H : Placed hdb hbM F h U D)
    (H' : Placed hdb hbM F h U (turned κ D)) (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, D T x = 0)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, D T x = E T (x + b) - E T x)
    (T : ℕ) : Compared hdb hbM c D T :=
  compared L hU hκ H.orderedAt H'.orderedAt hbig hexc T

end SkewExistenceAyb.Placements
