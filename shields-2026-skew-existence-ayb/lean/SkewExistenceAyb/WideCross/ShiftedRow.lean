/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Shifted
import SkewExistenceAyb.Wide.Row

/-!
# The row of two cells at any displacement

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, items of any width, at displacement
`δ = N - n`.

* `shifted_pair_row`: `eq:padded-arms` at `T = -n`, subtracted between two pairs of adjacent
  cells of one board.
-/

namespace SkewExistenceAyb.WideCross

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Wide

variable {g : ℕ}

/-- **The row of two cells at displacement `δ`**: `eq:padded-arms` at `T = -n`, subtracted between
the pairs at `m` and `m₀`.  `hs` is the vanishing of the clipped grades inside a cell. -/
theorem shifted_pair_row [NeZero g] {δ : ℕ} {Fp : ℕ → ZMod g → HField} {B : Board HField}
    {m m₀ : ℕ} {c c' r r' : ℕ → ℕ → HField}
    (P : ShiftedPairFacts g δ Fp B m c c') (P₀ : ShiftedPairFacts g δ Fp B m₀ r r') {n a t : ℕ}
    (a0 : 0 < a) (δa : δ < a + t) (_nδ : n + δ < g) (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g)
    (off : ¬g ∣ a + n + t - δ)
    (strict : ∀ x y, 0 < x → x < y → y < g → c x y = r x y ∧ c' x y = r' x y)
    (hs : ∀ x y, 0 < x → x < a → a < y → y < g → c' x y = 0 ∧ r' x y = 0) :
    ∑ u ∈ range (n + 1), (Fp u ((a : ZMod g) + t + n - u) - Fp u t)
        * (c (a + n - u) a - r (a + n - u) a)
      + ∑ u ∈ range (n + 1), (Fp u a + Fp u t)
        * (B.ent ((m * g + a + n + t - δ : ℕ) : ℤ) (m * g + a + t + u - δ : ℕ)
          - B.ent ((m₀ * g + a + n + t - δ : ℕ) : ℤ) (m₀ * g + a + t + u - δ : ℕ)) = 0 := by
  have ng : n < g := by omega
  have g0 : 0 < g := by omega
  have gN : ∀ j : ℕ, ((j * g : ℕ) : ZMod g) = 0 := fun j =>
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left g j)
  have δg : δ < g := by omega
  have NN : (B.l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 P.span
  have toff : ¬g ∣ B.l - t := fun c => by
    have := P.fit
    have := Nat.dvd_sub P.span c
    rw [show B.l - (B.l - t) = t by omega] at this
    have := Nat.le_of_dvd t0 this
    omega
  have offZ : ∀ i : ℕ, ¬g ∣ i → (i : ZMod g) ≠ 0 := fun i h c =>
    h ((ZMod.natCast_eq_zero_iff _ _).1 c)
  have armK : ∀ u < g, B.arm u (B.l - t) = -Fp u t := by
    intro u ug
    have := P.fit
    rw [P.arms u ug _ (Nat.sub_le _ _) (by omega) (Or.inl (offZ _ toff)),
      Nat.cast_sub (by omega), NN, ← P.skew u ug]
    congr 1
    ring
  have armJ : ∀ {j : ℕ} {e e' : ℕ → ℕ → HField} (Q : ShiftedPairFacts g δ Fp B j e e'),
      ∀ u < g, B.arm u (B.l - (j * g + a)) = -Fp u a := by
    intro j e e' Q u ug
    have := Q.fit
    have Joff : ¬g ∣ B.l - (j * g + a) := fun c => by
      have h1 := Nat.dvd_sub Q.span c
      rw [show B.l - (B.l - (j * g + a)) = j * g + a by omega,
        Nat.dvd_add_right (dvd_mul_left g j)] at h1
      have := Nat.le_of_dvd a0 h1
      omega
    rw [Q.arms u ug _ (Nat.sub_le _ _) (by omega) (Or.inl (offZ _ Joff)),
      Nat.cast_sub (by omega), NN, Nat.cast_add, gN, ← Q.skew u ug]
    congr 1
    ring
  have Ioff : ∀ j, ¬g ∣ j * g + a + n + t - δ := fun j c => by
    rw [show j * g + a + n + t - δ = j * g + (a + n + t - δ) by omega,
      Nat.dvd_add_right (dvd_mul_left g j)] at c
    exact off c
  have armI : ∀ {j : ℕ} {e e' : ℕ → ℕ → HField} (Q : ShiftedPairFacts g δ Fp B j e e'),
      ∀ u < g, u ≤ j * g + a + n + t →
        B.arm u (j * g + a + n + t - δ) = Fp u ((a : ZMod g) + t + n - u) := by
    intro j e e' Q u ug ui
    have := Q.fit
    rw [Q.arms u ug _ (by omega) (by omega) (Or.inl (offZ _ (Ioff j))),
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_add, gN]
    congr 1
    ring
  -- entries out of range
  have neg : ∀ (Bd : Board HField) (i j : ℤ), i < 0 → Bd.ent i j = 0 := fun Bd i j hi => by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have past : ∀ (Bd : Board HField) (i j : ℤ), (Bd.l : ℤ) < j → Bd.ent i j = 0 :=
    fun Bd i j hj => by
      unfold Board.ent cint
      exact ite_eq_right (by omega)
  -- the two placements
  set U := B.l + g + δ + 1 with hUdef
  have place : ∀ {j : ℕ} {e e' : ℕ → ℕ → HField} (_ : ShiftedPairFacts g δ Fp B j e e'),
      B.deriv (j * g + a + n + t - δ) (B.l - (j * g + a)) (B.l - t)
        = ∑ u ∈ range U, B.armsZ ((j * g + a + n : ℕ) : ℤ) (-n) t (j * g + a + n + t - δ)
            (j * g + a) u
          + quadPart B.X (j * g + a + n + t - δ) (B.l - (j * g + a)) (B.l - t) := by
    intro j e e' Q
    have := Q.fit
    have e0 := Q.reach
    refine B.ordered_armsZ ?_ ?_ (by omega) (by omega) t0 (by omega) (by omega)
    · rw [e0, Nat.cast_sub (by omega)]; push_cast; ring
    · push_cast; ring
  have quad : quadPart B.X (m * g + a + n + t - δ) (B.l - (m * g + a)) (B.l - t)
      = quadPart B.X (m₀ * g + a + n + t - δ) (B.l - (m₀ * g + a)) (B.l - t) := by
    have e0 := P.reach
    have := P.fit
    have := P₀.fit
    rw [B.quadPart_eq_arms (m := n + δ) (by rw [e0]; omega),
      B.quadPart_eq_arms (m := n + δ) (by rw [e0]; omega)]
    refine congrArg Neg.neg (sum_congr rfl fun u hu => ?_)
    have un := mem_range.1 hu
    rw [armI P u (by omega) (by omega), armI P₀ u (by omega) (by omega),
      armJ P u (by omega), armJ P₀ u (by omega), armJ P (n + δ - u) (by omega),
      armJ P₀ (n + δ - u) (by omega)]
  have der : B.deriv (m * g + a + n + t - δ) (B.l - (m * g + a)) (B.l - t)
      = B.deriv (m₀ * g + a + n + t - δ) (B.l - (m₀ * g + a)) (B.l - t) := by
    refine P.deriv _ _ _ _ _ ?_
    have X : ∀ {j : ℕ} {e e' : ℕ → ℕ → HField}, ShiftedPairFacts g δ Fp B j e e' →
        B.X (j * g + a + n + t - δ) (B.l - (j * g + a))
          = Fp (n + t) ((a : ZMod g) + t + n - (n + t : ℕ)) := by
      intro j e e' Q
      have := Q.fit
      have e0 := Q.reach
      rw [← armI Q (n + t) (by omega) (by omega)]
      unfold Board.arm armF
      rw [e0, ite_eq_left (by omega),
        show B.l + (n + t) - δ - (j * g + a + n + t - δ) = B.l - (j * g + a) by omega]
    rw [X P, X P₀]
  have zero : ∑ u ∈ range U,
      (B.armsZ ((m * g + a + n : ℕ) : ℤ) (-n) t (m * g + a + n + t - δ) (m * g + a) u
        - B.armsZ ((m₀ * g + a + n : ℕ) : ℤ) (-n) t (m₀ * g + a + n + t - δ) (m₀ * g + a) u)
        = 0 := by
    have h1 := place P
    have h2 := place P₀
    rw [der, quad, h2] at h1
    rw [sum_sub_distrib, sub_eq_zero]
    exact (add_right_cancel h1).symm
  -- the column of the fixed cell
  have cOut : ∀ {j : ℕ} {e e' : ℕ → ℕ → HField} (Q : ShiftedPairFacts g δ Fp B j e e'),
      ∀ u, a + n ≤ u → B.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ) = 0 := by
    intro j e e' Q u hu
    exact Q.left _ _ (by omega) (by omega) (by omega)
  have zeroM : ∀ u j : ℕ, g ∣ j → u < g → (j : ZMod g) = a + t + u - δ →
      Fp u a + Fp u t = 0 := by
    intro u j d ug e
    rw [(ZMod.natCast_eq_zero_iff _ _).2 d] at e
    have sk := P.skew u ug t
    rw [show (a : ZMod g) = δ - u - t by linear_combination -e, sk, neg_add_cancel]
  set cf : ℕ → HField := fun u => B.ent ((m * g + a + n : ℕ) - u : ℤ) (m * g + a : ℕ) with hcf
  set cf₀ : ℕ → HField := fun u => B.ent ((m₀ * g + a + n : ℕ) - u : ℤ) (m₀ * g + a : ℕ) with hcf₀
  set df : ℕ → HField := fun u =>
    B.ent ((m * g + a + n + t - δ : ℕ) : ℤ) (m * g + a + t + u - δ : ℕ) with hdf
  set df₀ : ℕ → HField := fun u =>
    B.ent ((m₀ * g + a + n + t - δ : ℕ) : ℤ) (m₀ * g + a + t + u - δ : ℕ) with hdf₀
  have cval : ∀ {j : ℕ} {e e' : ℕ → ℕ → HField} (Q : ShiftedPairFacts g δ Fp B j e e'),
      ∀ u, u < a + n → u + g > n →  a + n - u < g →
        B.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ) = e (a + n - u) a := by
    intro j e e' Q u hu _ lt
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
    obtain ⟨I, hI⟩ : ∃ I, I + δ = a + n + t := ⟨a + n + t - δ, by omega⟩
    obtain ⟨J, hJ⟩ : ∃ J, J + δ = a + t + u := ⟨a + t + u - δ, by omega⟩
    have eI : ∀ j : ℕ, j * g + a + n + t - δ = j * g + I := fun _ => by omega
    have eJ : ∀ j : ℕ, j * g + a + t + u - δ = j * g + J := fun _ => by omega
    have I0 : 0 < I := by omega
    have IJ : I < J := by omega
    have castJ : (J : ZMod g) = a + t + u - δ := by
      have := congrArg (Nat.cast : ℕ → ZMod g) hJ
      push_cast at this
      linear_combination this
    have Ig : I ≠ g := fun e => off (by
      rw [show a + n + t - δ = I by omega, e])
    simp only [hdf, hdf₀, eI, eJ]
    rcases lt_or_gt_of_ne Ig with low | high
    · rcases lt_trichotomy J g with c1 | c1 | c1
      · rw [P.sq _ _ I0 low (by omega) c1, P₀.sq _ _ I0 low (by omega) c1,
          (strict _ _ I0 IJ c1).1, sub_self, mul_zero]
      · rw [zeroM u J (c1 ▸ dvd_refl g) ug castJ, zero_mul]
      · rw [P.right _ _ (by omega) (by omega) (by omega),
          P₀.right _ _ (by omega) (by omega) (by omega), sub_self, mul_zero]
    · rcases lt_trichotomy J (2 * g) with c1 | c1 | c1
      · rw [show m * g + I = (m + 1) * g + (I - g) by omega,
          show m * g + J = (m + 1) * g + (J - g) by omega,
          show m₀ * g + I = (m₀ + 1) * g + (I - g) by omega,
          show m₀ * g + J = (m₀ + 1) * g + (J - g) by omega,
          P.sq' _ _ (by omega) (by omega) (by omega) (by omega),
          P₀.sq' _ _ (by omega) (by omega) (by omega) (by omega),
          (strict _ _ (by omega) (by omega) (by omega)).2, sub_self, mul_zero]
      · rw [zeroM u J (c1 ▸ dvd_mul_left g 2) ug castJ, zero_mul]
      · rw [P.right' _ _ (by omega) (by omega) (by omega),
          P₀.right' _ _ (by omega) (by omega) (by omega), sub_self, mul_zero]
  -- the term of grade `u`
  have term : ∀ u < U,
      B.armsZ ((m * g + a + n : ℕ) : ℤ) (-n) t (m * g + a + n + t - δ) (m * g + a) u
        - B.armsZ ((m₀ * g + a + n : ℕ) : ℤ) (-n) t (m₀ * g + a + n + t - δ) (m₀ * g + a) u
      = if u < g then (Fp u ((a : ZMod g) + t + n - u) - Fp u t) * (cf u - cf₀ u)
          + (Fp u a + Fp u t) * (df u - df₀ u) else 0 := by
    intro u _
    have jj : ∀ j : ℕ, ((j * g + a : ℕ) : ℤ) + t - (B.e : ℕ) + u
        = (j * g + a + t + u - δ : ℕ) := by
      intro j; rw [P.reach, Nat.cast_sub (by omega)]; push_cast; ring
    have fx : (t : ℤ) - -(n : ℤ) - u = (t : ℤ) + n - u := by ring
    have fy : (B.l : ℤ) - t + -(n : ℤ) + u = (B.l : ℤ) - t - n + u := by ring
    split_ifs with ug
    swap
    · rw [not_lt] at ug
      have c0 := cOut P u (by omega)
      have c0' := cOut P₀ u (by omega)
      have d0 : ∀ {j : ℕ} {e e' : ℕ → ℕ → HField} (_ : ShiftedPairFacts g δ Fp B j e e'),
          (∀ x y, 0 < x → x < a → a < y → y < g → e' x y = 0) →
          B.ent ((j * g + a + n + t - δ : ℕ) : ℤ) (j * g + a + t + u - δ : ℕ) = 0 := by
        intro j e e' Q z
        have mm : (j + 1) * g = j * g + g := by ring
        obtain ⟨I, hI⟩ : ∃ I, I + δ = a + n + t := ⟨a + n + t - δ, by omega⟩
        obtain ⟨J, hJ⟩ : ∃ J, J + δ = a + t + u := ⟨a + t + u - δ, by omega⟩
        rw [show j * g + a + n + t - δ = j * g + I by omega,
          show j * g + a + t + u - δ = j * g + J by omega]
        have Ig : I ≠ g := fun e => off (by
          rw [show a + n + t - δ = I by omega, e])
        rcases lt_or_gt_of_ne Ig with low | high
        · exact Q.right _ _ (by omega) (by omega) (by omega)
        rcases lt_or_ge J (2 * g) with c1 | c1
        · rw [show j * g + I = (j + 1) * g + (I - g) by omega,
            show j * g + J = (j + 1) * g + (J - g) by omega,
            Q.sq' _ _ (by omega) (by omega) (by omega) (by omega)]
          exact z _ _ (by omega) (by omega) (by omega) (by omega)
        · exact Q.right' _ _ (by omega) (by omega) (by omega)
      have d1 := d0 P fun x y x0 xa ay yg => (hs x y x0 xa ay yg).1
      have d2 := d0 P₀ fun x y x0 xa ay yg => (hs x y x0 xa ay yg).2
      have o1 : B.ent ((t : ℤ) + n - u) t = 0 := neg B _ _ (by omega)
      have o2 : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u) = 0 := past B _ _ (by omega)
      simp only [Board.armsZ, jj, fx, fy, c0, c0', d1, d2, o1, o2, mul_zero, add_zero, sub_self]
    have aI : ∀ {j : ℕ} {e e' : ℕ → ℕ → HField} (Q : ShiftedPairFacts g δ Fp B j e e'),
        B.arm u (j * g + a + n + t - δ)
            * (B.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ)
              - B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u))
          = Fp u ((a : ZMod g) + t + n - u)
            * (B.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ)
              - B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u)) := by
      intro j e e' Q
      by_cases ui : u ≤ j * g + a + n + t
      · rw [armI Q u ug ui]
      have z1 : B.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ) = 0 := neg B _ _ (by omega)
      have z2 : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u) = 0 := past B _ _ (by omega)
      rw [z1, z2, sub_self, mul_zero, mul_zero]
    have f1 := aI P
    have f2 := aI P₀
    simp only [Board.armsZ, jj, fx, fy, armK u ug, armJ P u ug, armJ P₀ u ug]
    simp only [hcf, hcf₀, hdf, hdf₀]
    linear_combination f1 - f2
  rw [sum_congr rfl fun u hu => term u (mem_range.1 hu), ← sum_filter] at zero
  have range_g : (range U).filter (· < g) = range g := by
    ext u
    simp only [mem_filter, mem_range]
    omega
  rw [range_g, sum_add_distrib] at zero
  have cut : ∀ f : ℕ → HField, (∀ u, n < u → u < g → f u = 0) →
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

end SkewExistenceAyb.WideCross
