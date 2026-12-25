/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellSteps
import SkewExistenceAyb.Placements.Quadratic

/-!
# `eq:delayed-row` for cells of a domain at positive displacement

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors` at displacement `H`: the comparison of
two cells with their successors, read from facts at these four cells only.

* `HighFacts`: what is read of a board at two adjacent cells.
* `row`: `eq:padded-arms` at `T = -n`, subtracted between the two placements.
* `delayed`: `eq:delayed-row`.
* `delayed_diag`: the row at `n = H` on the class of `0`.
-/

namespace SkewExistenceAyb.WideHigh

open Finset SkewExistenceAyb SkewExistenceAyb.Placements

variable {K : Type*} [Field K] [CharZero K] {g : ℕ} {Fp : ℕ → ZMod g → K}

/-- What is read of a board at the cells `m` and `m + 1`, `c` and `c'` being their squares, at
displacement `B.e`. -/
structure HighFacts (g : ℕ) (Fp : ℕ → ZMod g → K) (B : Board K) (m : ℕ) (c c' : ℕ → ℕ → K) :
    Prop where
  reach : B.e < g
  deriv : ∀ a b a' b' k, B.X a b = B.X a' b' → B.deriv a b k = B.deriv a' b' k
  fit : m * g + 2 * g ≤ B.l
  span : g ∣ B.l
  arms : ∀ u < g, ∀ i ≤ B.l, u ≤ i + B.e → (u = 0 ∨ u = B.e → ¬g ∣ i) →
    B.arm u i = Fp u ((i : ZMod g) - u + B.e)
  skew : ∀ v < g, ∀ s : ZMod g, Fp v (B.e - v - s) = -Fp v s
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

omit [CharZero K] in
/-- **The row of two cells**: `eq:padded-arms` at `T = -n`, subtracted between the cells `m` and
`m₀`.  `hs` is the vanishing of the entries through the changed phase. -/
theorem row [NeZero g] {B : Board K} {c c' r r' : ℕ → ℕ → K} {m m₀ : ℕ}
    (P : HighFacts g Fp B m c c') (P₀ : HighFacts g Fp B m₀ r r') {n a t δ : ℕ} (hδ : B.e = δ)
    (a0 : 0 < a) (δa : δ < a + t) (_nδ : n + δ < g) (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g)
    (off : ¬g ∣ a + n + t - δ)
    (strict : ∀ x y, 0 < x → x < y → y < g → c x y = r x y ∧ c' x y = r' x y)
    (hs : ∀ x y, 0 < x → x < a → a < y → y < g → c' x y = 0 ∧ r' x y = 0) :
    ∑ u ∈ range (n + 1), (Fp u ((a : ZMod g) + t + n - u) - Fp u t)
        * (B.ent ((m * g + a + n - u : ℕ) : ℤ) (m * g + a : ℕ)
          - B.ent ((m₀ * g + a + n - u : ℕ) : ℤ) (m₀ * g + a : ℕ))
      + ∑ u ∈ range (n + 1), (Fp u a + Fp u t)
        * (B.ent ((m * g + a + n + t - δ : ℕ) : ℤ) (m * g + a + t + u - δ : ℕ)
          - B.ent ((m₀ * g + a + n + t - δ : ℕ) : ℤ) (m₀ * g + a + t + u - δ : ℕ)) = 0 := by
  have δg : δ < g := by omega
  have ng : n < g := by omega
  have g0 : 0 < g := by omega
  have cl := P.fit
  have cl₀ := P₀.fit
  have gN : ∀ m : ℕ, ((m * g : ℕ) : ZMod g) = 0 := fun m =>
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left g m)
  have gdvdN : g ∣ B.l := P.span
  have NN : (B.l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 gdvdN
  -- the arms at the positions of the two placements
  have toff : ¬g ∣ B.l - t := fun c => by
    have := Nat.dvd_sub gdvdN c
    rw [show B.l - (B.l - t) = t by omega] at this
    have := Nat.le_of_dvd t0 this
    omega
  have armK : ∀ u < g, B.arm u (B.l - t) = -Fp u t := by
    intro u ug
    rw [P.arms u ug _ (Nat.sub_le _ _) (by omega) (fun _ => toff),
      Nat.cast_sub (by omega), NN, ← P.skew u ug]
    congr 1
    rw [hδ]
    ring
  have armJ : ∀ m, m * g + 2 * g ≤ B.l → ∀ u < g, B.arm u (B.l - (m * g + a)) = -Fp u a := by
    intro m hm u ug
    have Joff : ¬g ∣ B.l - (m * g + a) := fun c => by
      have h1 := Nat.dvd_sub gdvdN c
      rw [show B.l - (B.l - (m * g + a)) = m * g + a by omega,
        Nat.dvd_add_right (dvd_mul_left g m)] at h1
      have := Nat.le_of_dvd a0 h1
      omega
    rw [P.arms u ug _ (Nat.sub_le _ _) (by omega) (fun _ => Joff),
      Nat.cast_sub (by omega), NN, Nat.cast_add, gN, ← P.skew u ug]
    congr 1
    rw [hδ]
    ring
  have Ioff : ∀ m, ¬g ∣ m * g + a + n + t - δ := fun m c => by
    rw [show m * g + a + n + t - δ = m * g + (a + n + t - δ) by omega,
      Nat.dvd_add_right (dvd_mul_left g m)] at c
    exact off c
  have fits : ∀ m', m' = m ∨ m' = m₀ → m' * g + 2 * g ≤ B.l := by
    rintro j (rfl | rfl) <;> assumption
  have armI : ∀ m', m' = m ∨ m' = m₀ → ∀ u < g, u ≤ m' * g + a + n + t →
      B.arm u (m' * g + a + n + t - δ) = Fp u ((a : ZMod g) + t + n - u) := by
    intro j hj u ug ui
    have := fits j hj
    rw [P.arms u ug _ (by omega) (by omega) (fun _ => Ioff j),
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_add, gN, hδ]
    congr 1
    ring
  -- entries out of range
  have neg : ∀ i j : ℤ, i < 0 → B.ent i j = 0 := fun i j hi => by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have past : ∀ i j : ℤ, (B.l : ℤ) < j → B.ent i j = 0 := fun i j hj => by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  -- the two placements
  set U := B.l + g + 1 with hUdef
  have place : ∀ m, m * g + 2 * g ≤ B.l →
      B.deriv (m * g + a + n + t - δ) (B.l - (m * g + a)) (B.l - t)
        = ∑ u ∈ range U, B.armsZ ((m * g + a + n : ℕ) : ℤ) (-n) t (m * g + a + n + t - δ)
            (m * g + a) u
          + quadPart B.X (m * g + a + n + t - δ) (B.l - (m * g + a)) (B.l - t) := by
    intro m hm
    refine B.ordered_armsZ ?_ ?_ (by omega) (by omega) t0 (by omega) (by omega)
    · rw [hδ, Nat.cast_sub (by omega)]; push_cast; ring
    · push_cast; ring
  have quad : quadPart B.X (m * g + a + n + t - δ) (B.l - (m * g + a)) (B.l - t)
      = quadPart B.X (m₀ * g + a + n + t - δ) (B.l - (m₀ * g + a)) (B.l - t) := by
    rw [B.quadPart_eq_arms (m := n + δ) (by rw [hδ]; omega),
      B.quadPart_eq_arms (m := n + δ) (by rw [hδ]; omega)]
    refine congrArg Neg.neg (sum_congr rfl fun u hu => ?_)
    have un := mem_range.1 hu
    rw [armI m (Or.inl rfl) u (by omega) (by omega), armI m₀ (Or.inr rfl) u (by omega) (by omega),
      armJ m cl u (by omega), armJ m₀ cl₀ u (by omega), armJ m cl (n + δ - u) (by omega),
      armJ m₀ cl₀ (n + δ - u) (by omega)]
  have der : B.deriv (m * g + a + n + t - δ) (B.l - (m * g + a)) (B.l - t)
      = B.deriv (m₀ * g + a + n + t - δ) (B.l - (m₀ * g + a)) (B.l - t) := by
    refine P.deriv _ _ _ _ _ ?_
    have X : ∀ j, j = m ∨ j = m₀ → B.X (j * g + a + n + t - δ) (B.l - (j * g + a))
        = Fp (n + t) ((a : ZMod g) + t + n - (n + t : ℕ)) := by
      intro j hm
      have := fits j hm
      rw [← armI j hm (n + t) (by omega) (by omega)]
      unfold Board.arm armF
      rw [hδ, ite_eq_left (by omega),
        show B.l + (n + t) - δ - (j * g + a + n + t - δ) = B.l - (j * g + a) by omega]
    rw [X m (Or.inl rfl), X m₀ (Or.inr rfl)]
  have zero : ∑ u ∈ range U,
      (B.armsZ ((m * g + a + n : ℕ) : ℤ) (-n) t (m * g + a + n + t - δ) (m * g + a) u
        - B.armsZ ((m₀ * g + a + n : ℕ) : ℤ) (-n) t (m₀ * g + a + n + t - δ) (m₀ * g + a) u)
        = 0 := by
    have h1 := place m cl
    have h2 := place m₀ cl₀
    rw [der, quad, h2] at h1
    rw [sum_sub_distrib, sub_eq_zero]
    exact (add_right_cancel h1).symm
  -- the differences of the two families
  set c₁ : ℕ → ℕ → K := fun m u => B.ent ((m * g + a + n : ℕ) - u : ℤ) (m * g + a : ℕ) with hc
  set d : ℕ → ℕ → K := fun m u =>
    B.ent ((m * g + a + n + t - δ : ℕ) : ℤ) (m * g + a + t + u - δ : ℕ) with hd
  have cOut : ∀ {j : ℕ} {e e' : ℕ → ℕ → K} (_ : HighFacts g Fp B j e e'),
      ∀ u, a + n ≤ u → B.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ) = 0 := by
    intro j e e' Q u hu
    exact Q.left _ _ (by omega) (by omega) (by omega)
  have cval : ∀ {j : ℕ} {e e' : ℕ → ℕ → K} (_ : HighFacts g Fp B j e e'),
      ∀ u, u < a + n → a + n - u < g →
        B.ent ((j * g + a + n : ℕ) - u : ℤ) (j * g + a : ℕ) = e (a + n - u) a := by
    intro j e e' Q u hu lt
    rw [← Q.sq (a + n - u) a (by omega) lt a0 (by omega)]
    congr 1
    push_cast [Nat.cast_sub (show u ≤ a + n by omega)]
    ring
  have cEq : ∀ u, n < u → c₁ m u = c₁ m₀ u := by
    intro u nu
    simp only [hc]
    rcases lt_or_ge u (a + n) with h1 | h1
    · rw [cval P u h1 (by omega), cval P₀ u h1 (by omega)]
      exact (strict _ _ (by omega) (by omega) (by omega)).1
    · rw [cOut P u h1, cOut P₀ u h1]
  have zeroM : ∀ u j : ℕ, g ∣ j → u < g → (j : ZMod g) = a + t + u - δ → Fp u a + Fp u t = 0 := by
    intro u j d ug e
    rw [(ZMod.natCast_eq_zero_iff _ _).2 d] at e
    have sk := P.skew u ug t
    rw [hδ] at sk
    rw [show (a : ZMod g) = δ - u - t by linear_combination -e, sk, neg_add_cancel]
  have dEq : ∀ u, n < u → u < g → (Fp u a + Fp u t) * (d m u - d m₀ u) = 0 := by
    intro u nu ug
    have mm : (m + 1) * g = m * g + g := by ring
    have mm₀ : (m₀ + 1) * g = m₀ * g + g := by ring
    obtain ⟨I, hI⟩ : ∃ I, I = a + n + t - δ := ⟨_, rfl⟩
    obtain ⟨J, hJ⟩ : ∃ J, J = a + t + u - δ := ⟨_, rfl⟩
    have e1 : ∀ j, j * g + a + n + t - δ = j * g + I := fun _ => by omega
    have e2 : ∀ j, j * g + a + t + u - δ = j * g + J := fun _ => by omega
    have castJ : (J : ZMod g) = a + t + u - δ := by
      rw [hJ, Nat.cast_sub (by omega)]; push_cast; ring
    simp only [hd, e1, e2]
    have Ig : I ≠ g := fun e => off (by rw [← hI, e])
    rcases lt_or_gt_of_ne Ig with low | high
    · rcases lt_trichotomy J g with h1 | h1 | h1
      · rw [P.sq _ _ (by omega) low (by omega) h1, P₀.sq _ _ (by omega) low (by omega) h1,
          (strict I J (by omega) (by omega) h1).1, sub_self, mul_zero]
      · rw [zeroM u J (h1 ▸ dvd_refl g) ug castJ, zero_mul]
      · rw [P.right _ _ (by omega) (by omega) (by omega),
          P₀.right _ _ (by omega) (by omega) (by omega), sub_self, mul_zero]
    · rcases lt_trichotomy J (2 * g) with h1 | h1 | h1
      · have f1 : ∀ j, j * g + I = (j + 1) * g + (I - g) := fun j => by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have f2 : ∀ j, j * g + J = (j + 1) * g + (J - g) := fun j => by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [f1 m, f2 m, f1 m₀, f2 m₀,
          P.sq' _ _ (by omega) (by omega) (by omega) (by omega),
          P₀.sq' _ _ (by omega) (by omega) (by omega) (by omega),
          (strict (I - g) (J - g) (by omega) (by omega) (by omega)).2, sub_self, mul_zero]
      · rw [zeroM u J (h1 ▸ dvd_mul_left g 2) ug castJ, zero_mul]
      · rw [P.right' _ _ (by omega) (by omega) (by omega),
          P₀.right' _ _ (by omega) (by omega) (by omega), sub_self, mul_zero]
  have d0 : ∀ {j : ℕ} {e e' : ℕ → ℕ → K} (_ : HighFacts g Fp B j e e'),
      (∀ x y, 0 < x → x < a → a < y → y < g → e' x y = 0) → ∀ u, g ≤ u → d j u = 0 := by
    intro j e e' Q z u ug
    have mm : (j + 1) * g = j * g + g := by ring
    obtain ⟨I, hI⟩ : ∃ I, I = a + n + t - δ := ⟨_, rfl⟩
    obtain ⟨J, hJ⟩ : ∃ J, J = a + t + u - δ := ⟨_, rfl⟩
    have e1 : j * g + a + n + t - δ = j * g + I := by omega
    have e2 : j * g + a + t + u - δ = j * g + J := by omega
    simp only [hd, e1, e2]
    have Ig : I ≠ g := fun e => off (by rw [← hI, e])
    rcases lt_or_gt_of_ne Ig with low | high
    · exact Q.right _ _ (by omega) (by omega) (by omega)
    rcases lt_or_ge J (2 * g) with h1 | h1
    · have f1 : j * g + I = (j + 1) * g + (I - g) := by omega
      have f2 : j * g + J = (j + 1) * g + (J - g) := by omega
      rw [f1, f2, Q.sq' _ _ (by omega) (by omega) (by omega) (by omega)]
      exact z _ _ (by omega) (by omega) (by omega) (by omega)
    · exact Q.right' _ _ (by omega) (by omega) (by omega)
  -- the term of grade `u`
  have term : ∀ u < U,
      B.armsZ ((m * g + a + n : ℕ) : ℤ) (-n) t (m * g + a + n + t - δ) (m * g + a) u
        - B.armsZ ((m₀ * g + a + n : ℕ) : ℤ) (-n) t (m₀ * g + a + n + t - δ) (m₀ * g + a) u
      = if u < g then (Fp u ((a : ZMod g) + t + n - u) - Fp u t) * (c₁ m u - c₁ m₀ u)
          + (Fp u a + Fp u t) * (d m u - d m₀ u) else 0 := by
    intro u _
    have jj : ∀ m : ℕ, ((m * g + a : ℕ) : ℤ) + t - (B.e : ℕ) + u
        = (m * g + a + t + u - δ : ℕ) := by
      intro m; rw [hδ, Nat.cast_sub (by omega)]; push_cast; ring
    have fx : ∀ m : ℕ, (t : ℤ) - -(n : ℤ) - u = (t : ℤ) + n - u := fun _ => by ring
    have fy : (B.l : ℤ) - t + -(n : ℤ) + u = (B.l : ℤ) - t - n + u := by ring
    split_ifs with ug
    swap
    · rw [not_lt] at ug
      have ck : c₁ m u = 0 := by
        simp only [hc]
        exact cOut P u (by omega)
      have ck₀ : c₁ m₀ u = 0 := by
        simp only [hc]
        exact cOut P₀ u (by omega)
      have dk := d0 P (fun x y x0 xa ay yg => (hs x y x0 xa ay yg).1) u ug
      have dk₀ := d0 P₀ (fun x y x0 xa ay yg => (hs x y x0 xa ay yg).2) u ug
      have o1 : B.ent ((t : ℤ) + n - u) t = 0 := neg _ _ (by omega)
      have o2 : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u) = 0 := past _ _ (by omega)
      simp only [hc] at ck ck₀
      simp only [hd] at dk dk₀
      simp only [Board.armsZ, jj, fx m, fy, ck, ck₀, dk, dk₀, o1, o2, mul_zero,
        add_zero, sub_self]
    have aK := armK u ug
    have aJ := armJ m cl u ug
    have aJ₀ := armJ m₀ cl₀ u ug
    have o2 : ∀ m : ℕ, m * g + a + n + t < u →
        B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u) = 0 := fun m h => past _ _ (by omega)
    have first : ∀ j, j = m ∨ j = m₀ →
        B.arm u (j * g + a + n + t - δ)
            * (c₁ j u - B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u))
          = Fp u ((a : ZMod g) + t + n - u)
            * (c₁ j u - B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u)) := by
      intro j hm
      by_cases ui : u ≤ j * g + a + n + t
      · rw [armI j hm u ug ui]
      have z1 : c₁ j u = 0 := by
        simp only [hc]
        exact neg _ _ (by omega)
      rw [z1, o2 j (not_le.1 ui), sub_self, mul_zero, mul_zero]
    have f1 := first m (Or.inl rfl)
    have f2 := first m₀ (Or.inr rfl)
    simp only [Board.armsZ, jj, fx m, fy, aK, aJ, aJ₀]
    simp only [hc, hd] at f1 f2 ⊢
    linear_combination f1 - f2
  rw [sum_congr rfl fun u hu => term u (mem_range.1 hu), ← sum_filter] at zero
  have range_g : (range U).filter (· < g) = range g := by
    ext u
    simp only [mem_filter, mem_range]
    omega
  rw [range_g, sum_add_distrib] at zero
  have cut : ∀ f : ℕ → K, (∀ u, n < u → f u = 0) → ∑ u ∈ range g, f u = ∑ u ∈ range (n + 1), f u :=
    fun f hf => (sum_subset (range_mono (by omega)) fun u _ hu =>
      hf u (by simp only [mem_range] at hu; omega)).symm
  rw [cut _ (fun u nu => by rw [cEq u nu, sub_self, mul_zero])] at zero
  have cut' : ∀ f : ℕ → K, (∀ u, n < u → u < g → f u = 0) →
      ∑ u ∈ range g, f u = ∑ u ∈ range (n + 1), f u := fun f hf =>
    (sum_subset (range_mono (by omega)) fun u hu hu' => by
      rw [mem_range] at hu hu'
      exact hf u (by omega) hu).symm
  rw [cut' _ dEq] at zero
  have cn : ∀ m : ℕ, ∀ u ≤ n, B.ent ((m * g + a + n - u : ℕ) : ℤ) (m * g + a : ℕ) = c₁ m u := by
    intro m u un
    simp only [hc]
    rw [Nat.cast_sub (show u ≤ m * g + a + n by omega)]
  refine Eq.trans ?_ zero
  refine congrArg₂ _ (sum_congr rfl fun u hu => ?_) rfl
  have un := mem_range.1 hu
  rw [cn m u (by omega), cn m₀ u (by omega)]

/-! ## The delayed row -/

variable [NeZero g]

omit [CharZero K] in
/-- **`eq:delayed-row` from `HighFacts`**: `m` and `m₀` are the compared cells, `D k` their
difference and `D k₂ - D k₃` that of their successors, and `δ` is the displacement. -/
theorem delayed {B : Board K} {c c' r r' : ℕ → ℕ → K} {m m₀ : ℕ} (P : HighFacts g Fp B m c c')
    (P₀ : HighFacts g Fp B m₀ r r') {ι : Type*} (D : ι → ℕ → ℕ → K)
    {n : ℕ} (ng : n < g)
    (grow : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (Fp v) x) → n < x.val)
    (ch : ∀ k, Changes Fp n (D k)) (k k₂ k₃ : ι)
    (here : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ) - B.ent ((m₀ * g + x : ℕ) : ℤ) (m₀ * g + j : ℕ)
        = D k x j)
    (next : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent (((m + 1) * g + x : ℕ) : ℤ) ((m + 1) * g + j : ℕ)
        - B.ent (((m₀ + 1) * g + x : ℕ) : ℤ) ((m₀ + 1) * g + j : ℕ) = D k₂ x j - D k₃ x j)
    (cross : ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      B.ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
        = B.ent ((m₀ * g + I : ℕ) : ℤ) (m₀ * g + J : ℕ))
    {a t δ : ℕ} (hδ : B.e = δ) (δa : δ < a) (nδ : n + δ < g) (ag : a + n < g) (t0 : 0 < t)
    (tg : t + n < g)
    (strict : ∀ x y, 0 < x → x < y → y < g → c x y = r x y ∧ c' x y = r' x y)
    (hs : ∀ x y, 0 < x → x < a → a < y → y < g → c' x y = 0 ∧ r' x y = 0)
    (aP : ∀ v < n, Function.Periodic (Fp v) (a : ZMod g))
    (toff : ¬∀ v < n, Function.Periodic (Fp v) ((t : ZMod g) + n - δ)) :
    D k a a * (Fp n (t + a) - Fp n t)
      + ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t) = 0 := by
  have a0 : 0 < a := by omega
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have gcast : (g : ZMod g) = 0 := ZMod.natCast_self g
  have Ic : ((a + n + t - δ : ℕ) : ZMod g) = a + n + t - δ := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have Ioff : ¬∀ v < n, Function.Periodic (Fp v) ((a + n + t - δ : ℕ) : ZMod g) := fun h => by
    refine toff fun v hv => ?_
    have := (h v hv).sub_period (aP v hv)
    rwa [show ((a + n + t - δ : ℕ) : ZMod g) - a = t + n - δ by rw [Ic]; ring] at this
  have off : ¬g ∣ a + n + t - δ := fun d => by
    refine Ioff fun v _ => ?_
    rw [(ZMod.natCast_eq_zero_iff _ _).2 d]
    exact fun s => by rw [add_zero]
  have zeroM : ∀ u (j : ℕ), Function.Periodic (Fp u) (j : ZMod g) → u < g →
      (j : ZMod g) = a + t + u - δ → Fp u a + Fp u t = 0 := by
    intro u j per ug e
    have h1 := per ((δ : ZMod g) - u - t)
    have sk := P.skew u ug t
    rw [hδ] at sk
    rw [e, show (δ : ZMod g) - u - t + (a + t + u - δ) = a by ring] at h1
    rw [h1, sk, neg_add_cancel]
  have row := WideHigh.row P P₀ hδ a0 (by omega) nδ ag t0 tg off strict hs
  have first := first_sum (B := B) (t := t) (D k) here aP a0 ag
  have second : ∑ u ∈ range (n + 1), (Fp u a + Fp u t)
      * (B.ent ((m * g + a + n + t - δ : ℕ) : ℤ) (m * g + a + t + u - δ : ℕ)
        - B.ent ((m₀ * g + a + n + t - δ : ℕ) : ℤ) (m₀ * g + a + t + u - δ : ℕ)) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    have un : u ≤ n := by have := mem_range.1 hu; omega
    set I := a + n + t - δ with hI
    set J := a + t + u - δ with hJ
    have eI : ∀ m' : ℕ, m' * g + a + n + t - δ = m' * g + I := fun _ => by omega
    have eJ : ∀ m' : ℕ, m' * g + a + t + u - δ = m' * g + J := fun _ => by omega
    rw [eI, eI, eJ, eJ]
    have J0 : 0 < J := by omega
    have JI : J ≤ I := by omega
    have I2 : I < 2 * g := by omega
    have castJ : (J : ZMod g) = a + t + u - δ := by
      rw [hJ, Nat.cast_sub (by omega)]; push_cast; ring
    have Ig : I ≠ g := fun e => off (by rw [e])
    -- a nonzero difference in one cell forces the multiplier to vanish
    have kill : ∀ (k' : ι) (x j : ℕ), 0 < j → j ≤ x → x < g → (x : ZMod g) = (I : ZMod g) →
        (j : ZMod g) = (J : ZMod g) → x - j = I - J → D k' x j ≠ 0 → Fp u a + Fp u t = 0 := by
      intro k' x j j0 jx xg cx cj len ne
      have xoff : ¬∀ v < n, Function.Periodic (Fp v) (x : ZMod g) := by rwa [cx]
      rcases un.lt_or_eq with lt | eq
      · refine zeroM u j ((ch k').periodic_low ng grow lt j0 jx xg (by omega) xoff ne)
          (by omega) ?_
        rw [cj, castJ]
      · have xj : j = x := by omega
        rw [xj] at ne
        exact absurd ((le_delayAt ng.le).1 ((ch k').diag_le (by omega) xg ne)) xoff
    rcases lt_or_gt_of_ne Ig with low | high
    · rw [here I J (by omega) low J0 (by omega)]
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
      rw [zeroM u J per (by omega) castJ, zero_mul]
    have shift : ∀ y : ℕ, g ≤ y → ((y - g : ℕ) : ZMod g) = y := fun y hy => by
      rw [Nat.cast_sub hy, gcast, sub_zero]
    have eI' : ∀ m' : ℕ, m' * g + I = (m' + 1) * g + (I - g) := fun m' => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have eJ' : ∀ m' : ℕ, m' * g + J = (m' + 1) * g + (J - g) := fun m' => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [eI' m, eI' m₀, eJ' m, eJ' m₀,
      next (I - g) (J - g) (by omega) (by omega) (by omega) (by omega)]
    have one : ∀ k' : ι, D k' (I - g) (J - g) ≠ 0 → Fp u a + Fp u t = 0 := fun k' ne =>
      kill k' (I - g) (J - g) (by omega) (by omega) (by omega) (shift I high.le)
        (shift J Jhigh.le) (by omega) ne
    by_cases z2 : D k₂ (I - g) (J - g) = 0
    · by_cases z3 : D k₃ (I - g) (J - g) = 0
      · rw [z2, z3, sub_self, mul_zero]
      · rw [one k₃ z3, zero_mul]
    · rw [one k₂ z2, zero_mul]
  rw [first, second, add_zero] at row
  exact row

omit [CharZero K] in
/-- **The row at `n = δ` on the class of `0`** (`subsec:reverse-masks`): the second family keeps
only the diagonal entry at `a + t`, with multiplier `F_n(t)`. -/
theorem delayed_diag {B : Board K} {c c' r r' : ℕ → ℕ → K} {m m₀ : ℕ} (P : HighFacts g Fp B m c c')
    (P₀ : HighFacts g Fp B m₀ r r') {ι : Type*}
    (D : ι → ℕ → ℕ → K) {n d : ℕ} (hδ : B.e = n) (n0 : 0 < n) (nd : n < d)
    (low : ∀ x : ZMod g, Function.Periodic (Fp 0) x → d ∣ x.val) (blank : Fp 0 0 = 0)
    (ch : ∀ k, Changes Fp n (D k))
    (k k₂ k₃ : ι)
    (here : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ) - B.ent ((m₀ * g + x : ℕ) : ℤ) (m₀ * g + j : ℕ)
        = D k x j)
    (next : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent (((m + 1) * g + x : ℕ) : ℤ) ((m + 1) * g + j : ℕ)
        - B.ent (((m₀ + 1) * g + x : ℕ) : ℤ) ((m₀ + 1) * g + j : ℕ) = D k₂ x j - D k₃ x j)
    (cross : ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      B.ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
        = B.ent ((m₀ * g + I : ℕ) : ℤ) (m₀ * g + J : ℕ))
    {a t : ℕ} (a0 : 0 < a) (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g)
    (strict : ∀ x y, 0 < x → x < y → y < g → c x y = r x y ∧ c' x y = r' x y)
    (hs : ∀ x y, 0 < x → x < a → a < y → y < g → c' x y = 0 ∧ r' x y = 0)
    (aP : ∀ v < n, Function.Periodic (Fp v) (a : ZMod g))
    (tP : ∀ v < n, Function.Periodic (Fp v) (t : ZMod g))
    (ta : (t : ZMod g) + a ≠ 0) (za : Fp n a = 0) :
    D k a a * (Fp n (t + a) - Fp n t)
      + ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t)
      + Fp n t * (B.ent ((m * g + a + t : ℕ) : ℤ) (m * g + a + t : ℕ)
          - B.ent ((m₀ * g + a + t : ℕ) : ℤ) (m₀ * g + a + t : ℕ)) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have ng : n < g := by omega
  have gcast : (g : ZMod g) = 0 := ZMod.natCast_self g
  have da : d ∣ a := by
    have := low _ (aP 0 n0)
    rwa [ZMod.val_natCast_of_lt (by omega : a < g)] at this
  have na : n < a := by
    have := Nat.le_of_dvd a0 da
    omega
  have off : ¬g ∣ a + t := fun c => ta (by
    rw [add_comm, ← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).2 c)
  have e0 : ∀ m' : ℕ, m' * g + a + n + t - n = m' * g + a + t := fun _ => by omega
  have row := WideHigh.row P P₀ hδ a0 (by omega) (by omega : n + n < g) ag t0 tg
    (by rwa [show a + n + t - n = a + t by omega]) strict hs
  rw [first_sum (B := B) (t := t) (D k) here aP a0 ag] at row
  simp only [e0] at row
  have second : ∑ u ∈ range (n + 1), (Fp u a + Fp u t)
        * (B.ent ((m * g + a + t : ℕ) : ℤ) (m * g + a + t + u - n : ℕ)
          - B.ent ((m₀ * g + a + t : ℕ) : ℤ) (m₀ * g + a + t + u - n : ℕ))
      = Fp n t * (B.ent ((m * g + a + t : ℕ) : ℤ) (m * g + a + t : ℕ)
          - B.ent ((m₀ * g + a + t : ℕ) : ℤ) (m₀ * g + a + t : ℕ)) := by
    rw [sum_range_succ, sum_eq_zero, zero_add, za, zero_add,
      show m * g + a + t + n - n = m * g + a + t by omega,
      show m₀ * g + a + t + n - n = m₀ * g + a + t by omega]
    intro u hu
    have un := mem_range.1 hu
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · have h1 := aP 0 n0 0
      have h2 := tP 0 n0 0
      rw [zero_add] at h1 h2
      rw [h1, h2, blank, add_zero, zero_mul]
    set I := a + t with hI
    set J := a + t + u - n with hJ
    have eJ : ∀ m' : ℕ, m' * g + a + t + u - n = m' * g + J := fun _ => by omega
    have eI : ∀ m' : ℕ, m' * g + a + t = m' * g + I := fun _ => by omega
    rw [eJ, eJ, eI, eI]
    have J0 : 0 < J := by omega
    have JI : J ≤ I := by omega
    have I2 : I < 2 * g := by omega
    have len : I - J = n - u := by omega
    have IP : Function.Periodic (Fp 0) (I : ZMod g) := by
      rw [hI, Nat.cast_add]
      exact (aP 0 n0).add_period (tP 0 n0)
    -- the column is not a period of the leading list
    have Joff : ¬Function.Periodic (Fp 0) (J : ZMod g) := fun h => by
      have p := IP.sub_period h
      rw [← Nat.cast_sub JI, len] at p
      have := low _ p
      rw [ZMod.val_natCast_of_lt (by omega : n - u < g)] at this
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
    have zero : ∀ (k' : ι) (x j : ℕ), 0 < j → j ≤ x → x < g → (j : ZMod g) = (J : ZMod g) →
        x - j = n - u → D k' x j = 0 := by
      intro k' x j j0 jx xg cj l
      by_contra ne
      have min := (ch k').minimal x j j0 jx xg ne
      have w : 1 ≤ delayAt Fp (j : ZMod g) := by omega
      have := (le_delayAt (by omega : 1 ≤ g)).1 w 0 Nat.one_pos
      rw [cj] at this
      exact Joff this
    have Ig : I ≠ g := fun e => off (by rw [e])
    rcases lt_or_gt_of_ne Ig with lo | hi
    · rw [here I J (by omega) lo J0 (by omega),
        zero k I J J0 JI lo rfl len, mul_zero]
    have shift : ∀ y : ℕ, g ≤ y → ((y - g : ℕ) : ZMod g) = y := fun y hy => by
      rw [Nat.cast_sub hy, gcast, sub_zero]
    rcases lt_trichotomy J g with Jlo | Jeq | Jhi
    · rw [cross I J J0 Jlo hi I2 (by omega), sub_self, mul_zero]
    · refine absurd ?_ Joff
      rw [Jeq, gcast]
      exact fun s => by rw [add_zero]
    have eI' : ∀ m' : ℕ, m' * g + I = (m' + 1) * g + (I - g) := fun m' => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have eJ' : ∀ m' : ℕ, m' * g + J = (m' + 1) * g + (J - g) := fun m' => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [eI' m, eI' m₀, eJ' m, eJ' m₀,
      next (I - g) (J - g) (by omega) (by omega) (by omega) (by omega),
      zero k₂ (I - g) (J - g) (by omega) (by omega) (by omega) (shift J Jhi.le) (by omega),
      zero k₃ (I - g) (J - g) (by omega) (by omega) (by omega) (shift J Jhi.le) (by omega),
      sub_self, mul_zero]
  rw [second] at row
  exact row

end SkewExistenceAyb.WideHigh
