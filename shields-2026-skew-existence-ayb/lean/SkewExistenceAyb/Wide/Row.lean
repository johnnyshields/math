/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellSteps
import SkewExistenceAyb.Placements.Quadratic

/-!
# `eq:delayed-row` between two boards

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`: the comparison of two cells with
their successors, the two pairs of cells lying on two boards of possibly different spans.

* `PairFacts`: what is read of a board at two adjacent cells.
* `PairFacts.turned`: the same facts for the turned board.
* `pair_row`: `eq:padded-arms` at `T = -n`, subtracted between the two placements.
* `pair_delayed`: `eq:delayed-row`.
-/

namespace SkewExistenceAyb.Wide

open Finset SkewExistenceAyb SkewExistenceAyb.Placements

variable {K : Type*} [Field K] [CharZero K] {g m m₀ : ℕ} {Fp : ℕ → ZMod g → K}

/-- What is read of a board at the cells `m` and `m + 1`, `c` and `c'` being their squares. -/
structure PairFacts (g : ℕ) (Fp : ℕ → ZMod g → K) (B : Board K) (m : ℕ) (c c' : ℕ → ℕ → K) :
    Prop where
  zero : B.e = 0
  deriv : ∀ a b a' b' k, B.X a b = B.X a' b' → B.deriv a b k = B.deriv a' b' k
  fit : m * g + 2 * g ≤ B.l
  span : g ∣ B.l
  arms : ∀ u < g, ∀ i ≤ B.l, u ≤ i → (u = 0 → ¬g ∣ i) → B.arm u i = Fp u ((i : ZMod g) - u)
  skew : ∀ v < g, ∀ s : ZMod g, Fp v (-v - s) = -Fp v s
  sq : ∀ x y, 0 < x → x < g → 0 < y → y < g →
    B.ent (m * g + x : ℕ) (m * g + y : ℕ) = c x y
  sq' : ∀ x y, 0 < x → x < g → 0 < y → y < g →
    B.ent ((m + 1) * g + x : ℕ) ((m + 1) * g + y : ℕ) = c' x y
  left : ∀ p r : ℤ, p ≤ (m * g : ℕ) → (m * g : ℕ) < r → r < (m * g + g : ℕ) → B.ent p r = 0
  right : ∀ p r : ℤ, (m * g : ℕ) < p → p < (m * g + g : ℕ) → (m * g + g : ℕ) < r →
    B.ent p r = 0
  left' : ∀ p r : ℤ, p < ((m + 1) * g : ℕ) → ((m + 1) * g : ℕ) < r →
    r < ((m + 1) * g + g : ℕ) → B.ent p r = 0
  right' : ∀ p r : ℤ, ((m + 1) * g : ℕ) < p → p < ((m + 1) * g + g : ℕ) →
    ((m + 1) * g + g : ℕ) ≤ r → B.ent p r = 0

/-- **The row of two placements**: `eq:padded-arms` at `T = -n` for the cell `m` of `B` and the
cell `m₀` of `B₀`.  `hs` is the vanishing of the clipped grades inside a cell. -/
theorem pair_row [NeZero g] {B B₀ : Board K} {c c' r r' : ℕ → ℕ → K}
    (P : PairFacts g Fp B m c c') (P₀ : PairFacts g Fp B₀ m₀ r r') {n a t : ℕ} (a0 : 0 < a)
    (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g) (off : ¬g ∣ a + n + t)
    (der : B.deriv (m * g + a + n + t) (B.l - (m * g + a)) (B.l - t)
      = B₀.deriv (m₀ * g + a + n + t) (B₀.l - (m₀ * g + a)) (B₀.l - t))
    (fixO : ∀ u < g, B.ent ((t : ℤ) + n - u) t = B₀.ent ((t : ℤ) + n - u) t)
    (fixC : ∀ u < g, B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u)
      = B₀.ent ((B₀.l : ℤ) - t) ((B₀.l : ℤ) - t - n + u))
    (strict : ∀ x y, 0 < x → x < y → y < g → c x y = r x y ∧ c' x y = r' x y)
    (hs : ∀ x y, 0 < x → x < a → a < y → y < g → c' x y = 0 ∧ r' x y = 0) :
    ∑ u ∈ range (n + 1), (Fp u ((a : ZMod g) + t + n - u) - Fp u t)
        * (c (a + n - u) a - r (a + n - u) a)
      + ∑ u ∈ range (n + 1), (Fp u a + Fp u t)
        * (B.ent ((m * g + a + n + t : ℕ) : ℤ) (m * g + a + t + u : ℕ)
          - B₀.ent ((m₀ * g + a + n + t : ℕ) : ℤ) (m₀ * g + a + t + u : ℕ)) = 0 := by
  have ng : n < g := by omega
  have g0 : 0 < g := by omega
  have gN : ∀ j : ℕ, ((j * g : ℕ) : ZMod g) = 0 := fun j =>
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left g j)
  have toff : ∀ {Bd : Board K}, g ∣ Bd.l → t ≤ Bd.l → ¬g ∣ Bd.l - t := fun {Bd} d le c => by
    have := Nat.dvd_sub d c
    rw [show Bd.l - (Bd.l - t) = t by omega] at this
    have := Nat.le_of_dvd t0 this
    omega
  -- the arms at the positions of a placement
  have armK : ∀ {Bd : Board K} {j : ℕ} {e e' : ℕ → ℕ → K} (Q : PairFacts g Fp Bd j e e'),
      ∀ u < g, Bd.arm u (Bd.l - t) = -Fp u t := by
    intro Bd j e e' Q u ug
    have := Q.fit
    have NN : (Bd.l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Q.span
    rw [Q.arms u ug _ (Nat.sub_le _ _) (by omega) (fun _ => toff Q.span (by omega)),
      Nat.cast_sub (by omega), NN, ← Q.skew u ug]
    congr 1
    ring
  have armJ : ∀ {Bd : Board K} {j : ℕ} {e e' : ℕ → ℕ → K} (Q : PairFacts g Fp Bd j e e'),
      ∀ u < g, Bd.arm u (Bd.l - (j * g + a)) = -Fp u a := by
    intro Bd j e e' Q u ug
    have := Q.fit
    have NN : (Bd.l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Q.span
    have Joff : ¬g ∣ Bd.l - (j * g + a) := fun c => by
      have h1 := Nat.dvd_sub Q.span c
      rw [show Bd.l - (Bd.l - (j * g + a)) = j * g + a by omega,
        Nat.dvd_add_right (dvd_mul_left g j)] at h1
      have := Nat.le_of_dvd a0 h1
      omega
    rw [Q.arms u ug _ (Nat.sub_le _ _) (by omega) (fun _ => Joff),
      Nat.cast_sub (by omega), NN, Nat.cast_add, gN, ← Q.skew u ug]
    congr 1
    ring
  have Ioff : ∀ j, ¬g ∣ j * g + a + n + t := fun j c => by
    rw [show j * g + a + n + t = j * g + (a + n + t) by ring,
      Nat.dvd_add_right (dvd_mul_left g j)] at c
    exact off c
  have armI : ∀ {Bd : Board K} {j : ℕ} {e e' : ℕ → ℕ → K} (Q : PairFacts g Fp Bd j e e'),
      ∀ u < g, u ≤ j * g + a + n + t →
        Bd.arm u (j * g + a + n + t) = Fp u ((a : ZMod g) + t + n - u) := by
    intro Bd j e e' Q u ug ui
    have := Q.fit
    rw [Q.arms u ug _ (by omega) ui (fun _ => Ioff j), Nat.cast_add, Nat.cast_add,
      Nat.cast_add, gN]
    congr 1
    ring
  -- entries out of range
  have neg : ∀ (Bd : Board K) (i j : ℤ), i < 0 → Bd.ent i j = 0 := fun Bd i j hi => by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have past : ∀ (Bd : Board K) (i j : ℤ), (Bd.l : ℤ) < j → Bd.ent i j = 0 := fun Bd i j hj => by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  -- the two placements
  set U := B.l + B₀.l + g + 1 with hUdef
  have place : ∀ {Bd : Board K} {j : ℕ} {e e' : ℕ → ℕ → K} (Q : PairFacts g Fp Bd j e e'),
      Bd.e + Bd.l < U →
      Bd.deriv (j * g + a + n + t) (Bd.l - (j * g + a)) (Bd.l - t)
        = ∑ u ∈ range U, Bd.armsZ ((j * g + a + n : ℕ) : ℤ) (-n) t (j * g + a + n + t)
            (j * g + a) u
          + quadPart Bd.X (j * g + a + n + t) (Bd.l - (j * g + a)) (Bd.l - t) := by
    intro Bd j e e' Q hU
    have := Q.fit
    refine Bd.ordered_armsZ ?_ ?_ (by omega) (by omega) t0 (by omega) hU
    · rw [Q.zero]; push_cast; ring
    · push_cast; ring
  have quad : quadPart B.X (m * g + a + n + t) (B.l - (m * g + a)) (B.l - t)
      = quadPart B₀.X (m₀ * g + a + n + t) (B₀.l - (m₀ * g + a)) (B₀.l - t) := by
    have := P.fit
    have := P₀.fit
    rw [B.quadPart_eq_arms (m := n) (by rw [P.zero]; omega),
      B₀.quadPart_eq_arms (m := n) (by rw [P₀.zero]; omega)]
    refine congrArg Neg.neg (sum_congr rfl fun u hu => ?_)
    have un := mem_range.1 hu
    rw [armI P u (by omega) (by omega), armI P₀ u (by omega) (by omega),
      armJ P u (by omega), armJ P₀ u (by omega), armJ P (n - u) (by omega),
      armJ P₀ (n - u) (by omega), armK P (n - u) (by omega), armK P₀ (n - u) (by omega)]
  have zero : ∑ u ∈ range U,
      (B.armsZ ((m * g + a + n : ℕ) : ℤ) (-n) t (m * g + a + n + t) (m * g + a) u
        - B₀.armsZ ((m₀ * g + a + n : ℕ) : ℤ) (-n) t (m₀ * g + a + n + t) (m₀ * g + a) u)
        = 0 := by
    have h1 := place P (by rw [P.zero]; omega)
    have h2 := place P₀ (by rw [P₀.zero]; omega)
    rw [der, quad, h2] at h1
    rw [sum_sub_distrib, sub_eq_zero]
    exact (add_right_cancel h1).symm
  -- the column of the fixed cell
  have cOut : ∀ {Bd : Board K} {j : ℕ} {e e' : ℕ → ℕ → K} (Q : PairFacts g Fp Bd j e e'),
      ∀ u, a + n ≤ u → Bd.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ) = 0 := by
    intro Bd j e e' Q u hu
    exact Q.left _ _ (by omega) (by omega) (by omega)
  have zeroM : ∀ u j : ℕ, g ∣ j → u < g → (j : ZMod g) = a + t + u → Fp u a + Fp u t = 0 := by
    intro u j d ug e
    rw [(ZMod.natCast_eq_zero_iff _ _).2 d] at e
    have sk := P.skew u ug t
    rw [show (a : ZMod g) = -u - t by linear_combination -e, sk, neg_add_cancel]
  set cf : ℕ → K := fun u => B.ent ((m * g + a + n : ℕ) - u : ℤ) (m * g + a : ℕ) with hcf
  set cf₀ : ℕ → K := fun u => B₀.ent ((m₀ * g + a + n : ℕ) - u : ℤ) (m₀ * g + a : ℕ) with hcf₀
  set df : ℕ → K := fun u => B.ent ((m * g + a + n + t : ℕ) : ℤ) (m * g + a + t + u : ℕ) with hdf
  set df₀ : ℕ → K := fun u =>
    B₀.ent ((m₀ * g + a + n + t : ℕ) : ℤ) (m₀ * g + a + t + u : ℕ) with hdf₀
  have cval : ∀ {Bd : Board K} {j : ℕ} {e e' : ℕ → ℕ → K} (Q : PairFacts g Fp Bd j e e'),
      ∀ u, u < a + n → u + g > n →  a + n - u < g →
        Bd.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ) = e (a + n - u) a := by
    intro Bd j e e' Q u hu _ lt
    rw [← Q.sq (a + n - u) a (by omega) lt a0 (by omega)]
    congr 1
    push_cast [Nat.cast_sub (show u ≤ a + n by omega)]
    ring
  have cEq : ∀ u, n < u → cf u = cf₀ u := by
    intro u nu
    simp only [hcf, hcf₀]
    rcases lt_or_ge u (a + n) with c1 | c1
    · rw [cval P u c1 (by omega) (by omega), cval P₀ u c1 (by omega) (by omega)]
      exact (strict _ _ (by omega) (by omega) (by omega)).1
    · rw [cOut P u c1, cOut P₀ u c1]
  -- the second family beyond the delay
  have dEq : ∀ u, n < u → u < g → (Fp u a + Fp u t) * (df u - df₀ u) = 0 := by
    intro u nu ug
    have mm : (m + 1) * g = m * g + g := by ring
    have mm₀ : (m₀ + 1) * g = m₀ * g + g := by ring
    rcases lt_trichotomy (a + n + t) g with low | eq | high
    swap
    · exact absurd (eq ▸ dvd_refl g) off
    · rcases lt_trichotomy (a + t + u) g with c1 | c1 | c1
      · have v : df u = df₀ u := by
          simp only [hdf, hdf₀]
          rw [show m * g + a + n + t = m * g + (a + n + t) by ring,
            show m * g + a + t + u = m * g + (a + t + u) by ring,
            show m₀ * g + a + n + t = m₀ * g + (a + n + t) by ring,
            show m₀ * g + a + t + u = m₀ * g + (a + t + u) by ring,
            P.sq _ _ (by omega) low (by omega) c1, P₀.sq _ _ (by omega) low (by omega) c1]
          exact (strict _ _ (by omega) (by omega) c1).1
        rw [v, sub_self, mul_zero]
      · rw [zeroM u (a + t + u) (c1 ▸ dvd_refl g) ug (by push_cast; ring), zero_mul]
      · have v : df u = 0 := by
          simp only [hdf]
          exact P.right _ _ (by omega) (by omega) (by omega)
        have v₀ : df₀ u = 0 := by
          simp only [hdf₀]
          exact P₀.right _ _ (by omega) (by omega) (by omega)
        rw [v, v₀, sub_self, mul_zero]
    · rcases lt_trichotomy (a + t + u) (2 * g) with c1 | c1 | c1
      · have v : df u = df₀ u := by
          simp only [hdf, hdf₀]
          rw [show m * g + a + n + t = (m + 1) * g + (a + n + t - g) by omega,
            show m * g + a + t + u = (m + 1) * g + (a + t + u - g) by omega,
            show m₀ * g + a + n + t = (m₀ + 1) * g + (a + n + t - g) by omega,
            show m₀ * g + a + t + u = (m₀ + 1) * g + (a + t + u - g) by omega,
            P.sq' _ _ (by omega) (by omega) (by omega) (by omega),
            P₀.sq' _ _ (by omega) (by omega) (by omega) (by omega)]
          exact (strict _ _ (by omega) (by omega) (by omega)).2
        rw [v, sub_self, mul_zero]
      · rw [zeroM u (a + t + u) (c1 ▸ dvd_mul_left g 2) ug (by push_cast; ring), zero_mul]
      · have v : df u = 0 := by
          simp only [hdf]
          exact P.right' _ _ (by omega) (by omega) (by omega)
        have v₀ : df₀ u = 0 := by
          simp only [hdf₀]
          exact P₀.right' _ _ (by omega) (by omega) (by omega)
        rw [v, v₀, sub_self, mul_zero]
  -- the term of grade `u`
  have term : ∀ u < U,
      B.armsZ ((m * g + a + n : ℕ) : ℤ) (-n) t (m * g + a + n + t) (m * g + a) u
        - B₀.armsZ ((m₀ * g + a + n : ℕ) : ℤ) (-n) t (m₀ * g + a + n + t) (m₀ * g + a) u
      = if u < g then (Fp u ((a : ZMod g) + t + n - u) - Fp u t) * (cf u - cf₀ u)
          + (Fp u a + Fp u t) * (df u - df₀ u) else 0 := by
    intro u _
    have jj : ∀ (Bd : Board K), Bd.e = 0 → ∀ j : ℕ, ((j * g + a : ℕ) : ℤ) + t - (Bd.e : ℕ) + u
        = (j * g + a + t + u : ℕ) := by
      intro Bd z j; rw [z]; push_cast; ring
    have fx : (t : ℤ) - -(n : ℤ) - u = (t : ℤ) + n - u := by ring
    have fy : ∀ Bd : Board K, (Bd.l : ℤ) - t + -(n : ℤ) + u = (Bd.l : ℤ) - t - n + u :=
      fun _ => by ring
    split_ifs with ug
    swap
    · rw [not_lt] at ug
      have c0 := cOut P u (by omega)
      have c0' := cOut P₀ u (by omega)
      have d0 : ∀ {Bd : Board K} {j : ℕ} {e e' : ℕ → ℕ → K} (_ : PairFacts g Fp Bd j e e'),
          (∀ x y, 0 < x → x < a → a < y → y < g → e' x y = 0) →
          Bd.ent ((j * g + a + n + t : ℕ) : ℤ) (j * g + a + t + u : ℕ) = 0 := by
        intro Bd j e e' Q z
        have mm : (j + 1) * g = j * g + g := by ring
        rcases lt_trichotomy (a + n + t) g with low | eq | high
        · exact Q.right _ _ (by omega) (by omega) (by omega)
        · exact absurd (eq ▸ dvd_refl g) off
        rcases lt_or_ge (a + t + u) (2 * g) with c1 | c1
        · rw [show j * g + a + n + t = (j + 1) * g + (a + n + t - g) by omega,
            show j * g + a + t + u = (j + 1) * g + (a + t + u - g) by omega,
            Q.sq' _ _ (by omega) (by omega) (by omega) (by omega)]
          exact z _ _ (by omega) (by omega) (by omega) (by omega)
        · exact Q.right' _ _ (by omega) (by omega) (by omega)
      have d1 := d0 P fun x y x0 xa ay yg => (hs x y x0 xa ay yg).1
      have d2 := d0 P₀ fun x y x0 xa ay yg => (hs x y x0 xa ay yg).2
      have o1 : ∀ Bd : Board K, Bd.ent ((t : ℤ) + n - u) t = 0 := fun Bd => neg _ _ _ (by omega)
      have o2 : ∀ Bd : Board K, Bd.ent ((Bd.l : ℤ) - t) ((Bd.l : ℤ) - t - n + u) = 0 :=
        fun Bd => past _ _ _ (by omega)
      simp only [Board.armsZ, jj B P.zero, jj B₀ P₀.zero, fx, fy, c0, c0', d1, d2, o1, o2,
        mul_zero, add_zero, sub_self]
    have aI : ∀ {Bd : Board K} {j : ℕ} {e e' : ℕ → ℕ → K} (Q : PairFacts g Fp Bd j e e'),
        Bd.arm u (j * g + a + n + t)
            * (Bd.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ)
              - Bd.ent ((Bd.l : ℤ) - t) ((Bd.l : ℤ) - t - n + u))
          = Fp u ((a : ZMod g) + t + n - u)
            * (Bd.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ)
              - Bd.ent ((Bd.l : ℤ) - t) ((Bd.l : ℤ) - t - n + u)) := by
      intro Bd j e e' Q
      by_cases ui : u ≤ j * g + a + n + t
      · rw [armI Q u ug ui]
      have z1 : Bd.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ) = 0 := neg _ _ _ (by omega)
      have z2 : Bd.ent ((Bd.l : ℤ) - t) ((Bd.l : ℤ) - t - n + u) = 0 := past _ _ _ (by omega)
      rw [z1, z2, sub_self, mul_zero, mul_zero]
    have f1 := aI P
    have f2 := aI P₀
    have eO := fixO u ug
    have eC := fixC u ug
    simp only [Board.armsZ, jj B P.zero, jj B₀ P₀.zero, fx, fy, armK P u ug, armK P₀ u ug,
      armJ P u ug, armJ P₀ u ug]
    simp only [hcf, hcf₀, hdf, hdf₀]
    linear_combination f1 - f2 - (Fp u a) * eO
      - (Fp u ((a : ZMod g) + t + n - u)) * eC
  rw [sum_congr rfl fun u hu => term u (mem_range.1 hu), ← sum_filter] at zero
  have range_g : (range U).filter (· < g) = range g := by
    ext u
    simp only [mem_filter, mem_range]
    omega
  rw [range_g, sum_add_distrib] at zero
  have cut : ∀ f : ℕ → K, (∀ u, n < u → u < g → f u = 0) →
      ∑ u ∈ range g, f u = ∑ u ∈ range (n + 1), f u := fun f hf =>
    (sum_subset (range_mono (by omega)) fun u hu hu' => by
      rw [mem_range] at hu hu'
      exact hf u (by omega) hu).symm
  rw [cut _ fun u nu _ => by rw [cEq u nu, sub_self, mul_zero],
    cut _ fun u nu ug => dEq u nu ug] at zero
  refine Eq.trans ?_ zero
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have un := mem_range.1 hu
  simp only [hcf, hcf₀]
  rw [cval P u (by omega) (by omega) (by omega), cval P₀ u (by omega) (by omega) (by omega)]

/-- **`eq:delayed-row`** on one board: `m` and `m₀` are the compared cells, `D k` their
difference and `D k₂ - D k₃` that of their successors, and `a` is a period of the lists below the
delay. -/
theorem pair_delayed [NeZero g] {B : Board K} {c c' r r' : ℕ → ℕ → K}
    (P : PairFacts g Fp B m c c') (P₀ : PairFacts g Fp B m₀ r r') {ι : Type*}
    (D : ι → ℕ → ℕ → K) {n : ℕ} (ng : n < g)
    (grow : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (Fp v) x) → n < x.val)
    (ch : ∀ k, Changes Fp n (D k)) (k k₂ k₃ : ι)
    (here : ∀ x j, 0 < x → x < g → 0 < j → j < g → c x j - r x j = D k x j)
    (next : ∀ x j, 0 < x → x < g → 0 < j → j < g → c' x j - r' x j = D k₂ x j - D k₃ x j)
    (cross : ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      B.ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
        = B.ent ((m₀ * g + I : ℕ) : ℤ) (m₀ * g + J : ℕ))
    {a t : ℕ} (a0 : 0 < a) (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g)
    (aP : ∀ v < n, Function.Periodic (Fp v) (a : ZMod g))
    (strict : ∀ x y, 0 < x → x < y → y < g → c x y = r x y ∧ c' x y = r' x y)
    (hs : ∀ x y, 0 < x → x < a → a < y → y < g → c' x y = 0 ∧ r' x y = 0)
    (toff : ¬∀ v < n, Function.Periodic (Fp v) ((t : ZMod g) + n)) :
    D k a a * (Fp n (t + a) - Fp n t)
      + ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have gcast : (g : ZMod g) = 0 := ZMod.natCast_self g
  have Ic : ((a + n + t : ℕ) : ZMod g) = a + n + t := by push_cast; ring
  have Ioff : ¬∀ v < n, Function.Periodic (Fp v) ((a + n + t : ℕ) : ZMod g) := fun h => by
    refine toff fun v hv => ?_
    have := (h v hv).sub_period (aP v hv)
    rwa [show ((a + n + t : ℕ) : ZMod g) - a = t + n by rw [Ic]; ring] at this
  have off : ¬g ∣ a + n + t := fun d => by
    refine Ioff fun v _ => ?_
    rw [(ZMod.natCast_eq_zero_iff _ _).2 d]
    exact fun s => by rw [add_zero]
  have zeroM' : ∀ u (j : ℕ), Function.Periodic (Fp u) (j : ZMod g) → u < g →
      (j : ZMod g) = a + t + u → Fp u a + Fp u t = 0 := by
    intro u j per ug e
    have h1 := per (-(u : ZMod g) - t)
    have sk := P.skew u ug t
    rw [e, show -(u : ZMod g) - t + (a + t + u) = a by ring] at h1
    rw [h1, sk, neg_add_cancel]
  -- one period of the lists, as the value the two placements differentiate
  have der : B.deriv (m * g + a + n + t) (B.l - (m * g + a)) (B.l - t)
      = B.deriv (m₀ * g + a + n + t) (B.l - (m₀ * g + a)) (B.l - t) := by
    refine P.deriv _ _ _ _ _ ?_
    have X : ∀ {j : ℕ} {e e' : ℕ → ℕ → K}, PairFacts g Fp B j e e' →
        B.X (j * g + a + n + t) (B.l - (j * g + a)) = Fp (n + t) (a : ZMod g) := by
      intro j e e' Q
      have := Q.fit
      have off' : ¬g ∣ j * g + a + n + t := fun d => by
        rw [show j * g + a + n + t = j * g + (a + n + t) by ring,
          Nat.dvd_add_right (dvd_mul_left g j)] at d
        exact off d
      have arm := Q.arms (n + t) (by omega) (j * g + a + n + t) (by omega) (by omega)
        (fun _ => off')
      have e1 : ((j * g + a + n + t : ℕ) : ZMod g) - ((n + t : ℕ) : ZMod g) = a := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2
          (dvd_mul_left g j)]
        push_cast
        ring
      rw [e1] at arm
      rw [← arm]
      unfold Board.arm armF
      rw [Q.zero, ite_eq_left (by omega),
        show B.l + (n + t) - 0 - (j * g + a + n + t) = B.l - (j * g + a) by omega]
    rw [X P, X P₀]
  have row := pair_row P P₀ a0 ag t0 tg off der (fun _ _ => rfl) (fun _ _ => rfl) strict hs
  have first := first_sum (B := B) (Fp := Fp) (t := t) (m := m) (m₀ := m₀) (D k)
    (fun x j x0 xg j0 jg => by
      rw [P.sq x j x0 xg j0 jg, P₀.sq x j x0 xg j0 jg]
      exact here x j x0 xg j0 jg) aP a0 ag
  have firstEq : ∑ u ∈ range (n + 1), (Fp u ((a : ZMod g) + t + n - u) - Fp u t)
        * (c (a + n - u) a - r (a + n - u) a)
      = D k a a * (Fp n (t + a) - Fp n t)
        + ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t) := by
    refine Eq.trans (sum_congr rfl fun u hu => ?_) first
    have un := mem_range.1 hu
    have e : ∀ j : ℕ, j * g + a + n - u = j * g + (a + n - u) := fun _ => by omega
    rw [e, e, P.sq _ _ (by omega) (by omega) a0 (by omega),
      P₀.sq _ _ (by omega) (by omega) a0 (by omega)]
  have here' : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ) - B.ent ((m₀ * g + x : ℕ) : ℤ) (m₀ * g + j : ℕ)
        = D k x j := fun x j x0 xg j0 jg => by
    rw [P.sq x j x0 xg j0 jg, P₀.sq x j x0 xg j0 jg]
    exact here x j x0 xg j0 jg
  have next' : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent (((m + 1) * g + x : ℕ) : ℤ) ((m + 1) * g + j : ℕ)
        - B.ent (((m₀ + 1) * g + x : ℕ) : ℤ) ((m₀ + 1) * g + j : ℕ) = D k₂ x j - D k₃ x j :=
    fun x j x0 xg j0 jg => by
      rw [P.sq' x j x0 xg j0 jg, P₀.sq' x j x0 xg j0 jg]
      exact next x j x0 xg j0 jg
  have second : ∑ u ∈ range (n + 1), (Fp u a + Fp u t)
      * (B.ent ((m * g + a + n + t : ℕ) : ℤ) (m * g + a + t + u : ℕ)
        - B.ent ((m₀ * g + a + n + t : ℕ) : ℤ) (m₀ * g + a + t + u : ℕ)) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    have un : u ≤ n := by have := mem_range.1 hu; omega
    set I := a + n + t with hI
    set J := a + t + u with hJ
    have eI : ∀ m' : ℕ, m' * g + a + n + t = m' * g + I := fun _ => by omega
    have eJ : ∀ m' : ℕ, m' * g + a + t + u = m' * g + J := fun _ => by omega
    rw [eI, eI, eJ, eJ]
    have J0 : 0 < J := by omega
    have JI : J ≤ I := by omega
    have I2 : I < 2 * g := by omega
    have castJ : (J : ZMod g) = a + t + u := by
      rw [hJ]; push_cast; ring
    have Ig : I ≠ g := fun e => off (by rw [e])
    -- a nonzero difference in one cell forces the multiplier to vanish
    have kill : ∀ (k' : ι) (x j : ℕ), 0 < j → j ≤ x → x < g → (x : ZMod g) = (I : ZMod g) →
        (j : ZMod g) = (J : ZMod g) → x - j = I - J → D k' x j ≠ 0 → Fp u a + Fp u t = 0 := by
      intro k' x j j0 jx xg cx cj len ne
      have xoff : ¬∀ v < n, Function.Periodic (Fp v) (x : ZMod g) := by rwa [cx]
      rcases un.lt_or_eq with lt | eq
      · refine zeroM' u j ((ch k').periodic_low ng grow lt j0 jx xg (by omega) xoff ne)
          (by omega) ?_
        rw [cj, castJ]
      · have xj : j = x := by omega
        rw [xj] at ne
        exact absurd ((le_delayAt ng.le).1 ((ch k').diag_le (by omega) xg ne)) xoff
    rcases lt_or_gt_of_ne Ig with low | high
    · rw [here' I J (by omega) low J0 (by omega)]
      by_cases z : D k I J = 0
      · rw [z, mul_zero]
      rw [kill k I J J0 JI low rfl rfl rfl z, zero_mul]
    rcases lt_trichotomy J g with Jlow | Jeq | Jhigh
    · rcases un.lt_or_eq with lt | eq
      · rw [cross I J J0 Jlow high I2 (by omega), sub_self, mul_zero]
      · omega
    · rcases un.lt_or_eq with lt | eq
      swap
      · omega
      have per : Function.Periodic (Fp u) (J : ZMod g) := by
        rw [Jeq, gcast]
        exact fun s => by rw [add_zero]
      rw [zeroM' u J per (by omega) castJ, zero_mul]
    have shift : ∀ y : ℕ, g ≤ y → ((y - g : ℕ) : ZMod g) = y := fun y hy => by
      rw [Nat.cast_sub hy, gcast, sub_zero]
    have eI' : ∀ m' : ℕ, m' * g + I = (m' + 1) * g + (I - g) := fun m' => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have eJ' : ∀ m' : ℕ, m' * g + J = (m' + 1) * g + (J - g) := fun m' => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [eI' m, eI' m₀, eJ' m, eJ' m₀,
      next' (I - g) (J - g) (by omega) (by omega) (by omega) (by omega)]
    have one : ∀ k' : ι, D k' (I - g) (J - g) ≠ 0 → Fp u a + Fp u t = 0 := fun k' ne =>
      kill k' (I - g) (J - g) (by omega) (by omega) (by omega) (shift I high.le)
        (shift J Jhigh.le) (by omega) ne
    by_cases z2 : D k₂ (I - g) (J - g) = 0
    · by_cases z3 : D k₃ (I - g) (J - g) = 0
      · rw [z2, z3, sub_self, mul_zero]
      · rw [one k₃ z3, zero_mul]
    · rw [one k₂ z2, zero_mul]
  rw [firstEq, second, add_zero] at row
  exact row

end SkewExistenceAyb.Wide
