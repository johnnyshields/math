/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Quadratic

/-!
# The row of two cells

`subsec:empty-colors` and `subsec:reverse-masks`: `eq:padded-arms` at the negative reach `T = -n`,
column `y` and row `y + n + t - δ`, subtracted between two cells.  The lists `Fp v s` are
`[Y]_{s+v-δ,s}`, so that `Fp v (δ - v - s) = -Fp v s`, where `δ` is the reach of the board.
`CellBoard` records what the two words supply.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb Finset

variable {K : Type*} [CommRing K]

namespace Board

variable (B : Board K)

/-- The four families of `eq:padded-arms` at a reach of either sign. -/
def armsZ (x T : ℤ) (t I J u : ℕ) : K :=
  (B.arm u I + B.arm u (B.l - t)) * B.ent (x - u) J
    - (B.arm u (B.l - J) + B.arm u (B.l - t)) * B.ent I ((J : ℤ) + t - B.e + u)
    + B.arm u (B.l - J) * B.ent ((t : ℤ) - T - u) t
    - B.arm u I * B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u)

/-- `Board.ordered_arms` at a reach of either sign. -/
theorem ordered_armsZ {x T : ℤ} {t I J U : ℕ} (hI : (I : ℤ) = x + t - B.e)
    (hJ : (J : ℤ) = x + T) (hIl : I ≤ B.l) (hJl : J ≤ B.l) (ht : 0 < t) (htl : t ≤ B.l)
    (hU : B.e + B.l < U) :
    B.deriv I (B.l - J) (B.l - t)
      = ∑ u ∈ range U, B.armsZ x T t I J u + quadPart B.X I (B.l - J) (B.l - t) := by
  rw [B.ordered _ _ _ hIl (Nat.sub_le _ _) (by omega),
    padded_arms B.C B.X B.skew B.reach hIl (Nat.sub_le _ _) (Nat.sub_le _ _)]
  congr 1
  set G : ℕ → K := fun u => B.armsZ x T t I J u with hG
  have cJ : ((B.l - J : ℕ) : ℤ) = (B.l : ℤ) - J := by omega
  have ct : ((B.l - t : ℕ) : ℤ) = (B.l : ℤ) - t := by omega
  have term : ∀ u : ℕ,
      (armF B.X B.l B.e u I + armF B.X B.l B.e u (B.l - t))
          * cint B.C ((I : ℤ) + (B.l - t : ℕ) + B.e - B.l - u) (B.l - J : ℕ)
        - (armF B.X B.l B.e u (B.l - J) + armF B.X B.l B.e u (B.l - t))
          * cint B.C I (((B.l - J : ℕ) : ℤ) + (B.l - t : ℕ) + B.e - B.l - u)
        + armF B.X B.l B.e u (B.l - J)
          * cint B.C ((I : ℤ) + (B.l - J : ℕ) + B.e - B.l - u) (B.l - t : ℕ)
        - armF B.X B.l B.e u I
          * cint B.C (B.l - t : ℕ) ((I : ℤ) + (B.l - J : ℕ) + B.e - B.l - u)
      = G u := by
    intro u
    have e1 : (I : ℤ) + (B.l - t : ℕ) + B.e - B.l - u = x - u := by omega
    have e2 : ((B.l - J : ℕ) : ℤ) + (B.l - t : ℕ) + B.e - B.l - u
        = (B.l : ℤ) - ((J : ℤ) + t - B.e + u) := by omega
    have e3 : (I : ℤ) + (B.l - J : ℕ) + B.e - B.l - u = (t : ℤ) - T - u := by omega
    have e4 : (t : ℤ) - T - u = (B.l : ℤ) - ((B.l : ℤ) - t + T + u) := by omega
    rw [e1, e2, e3]
    simp only [hG, armsZ, arm, ent]
    rw [cJ, ct, ← e4]
  rw [sum_congr rfl fun u _ => term u]
  have zero : ∀ u, B.e + B.l < u → G u = 0 := by
    intro u hu
    have z : ∀ i, i ≤ B.l → B.arm u i = 0 := fun i hi => B.arm_eq_zero (by omega)
    simp only [hG, armsZ, z I hIl, z _ (Nat.sub_le B.l J), z _ (Nat.sub_le B.l t), add_zero,
      zero_mul, sub_zero]
  have cut : ∀ n, B.e + B.l < n →
      ∑ u ∈ range n, G u = ∑ u ∈ range (B.e + B.l + 1), G u := by
    intro n hn
    refine (sum_subset (range_mono (by omega)) fun u _ hu => ?_).symm
    exact zero u (by simp only [mem_range] at hu; omega)
  rw [cut U hU, cut (2 * B.l + B.e + 1) (by omega)]

end Board

/-- What two words supply about a domain of `M` cells of length `g`, at displacement `B.e`. -/
structure CellBoard (g M : ℕ) (Fp : ℕ → ZMod g → K) (B : Board K) : Prop where
  reach : B.e < g
  span : B.l = M * g
  /-- The arms are the lists, off the grid at costs `0` and `δ`; at cost `0` the site `g - δ` is
  not claimed. -/
  arms : ∀ u < g, ∀ i ≤ B.l, u ≤ i + B.e → (u = 0 ∨ u = B.e → ¬g ∣ i) →
    (u = 0 → i + B.e ≠ g) → B.arm u i = Fp u ((i : ZMod g) - u + B.e)
  skew : ∀ v < g, ∀ s : ZMod g, Fp v (B.e - v - s) = -Fp v s
  /-- A strict entry meeting a grid site with an end off the grid vanishes. -/
  meet : ∀ (x : ℤ) (T : ℕ), 1 ≤ T → (∃ j : ℤ, x ≤ j * g ∧ j * g ≤ x + T) →
    (¬(g : ℤ) ∣ x ∨ ¬(g : ℤ) ∣ x + T) → B.ent x (x + T) = 0
  /-- `P(g)`. -/
  same : ∀ (T : ℕ) (y y' : ℤ), 1 ≤ T → T ≤ g → 0 ≤ y → y + T ≤ B.l → 0 ≤ y' →
    y' + T ≤ B.l → (y : ZMod g) = (y' : ZMod g) → (¬(g : ℤ) ∣ y ∨ ¬(g : ℤ) ∣ y + T) →
    B.ent y (y + T) = B.ent y' (y' + T)
  large : ∀ (x : ℤ) (T : ℕ), g < T → B.ent x (x + T) = 0
  deriv : ∀ a b a' b' k, B.X a b = B.X a' b' → B.deriv a b k = B.deriv a' b' k

namespace CellBoard

variable {g M : ℕ} {Fp : ℕ → ZMod g → K} {B : Board K} (C : CellBoard g M Fp B)
include C

/-- Strict entries at the same place of two cells agree. -/
theorem upper_eq {x : ℤ} {T m m' : ℕ} (T1 : 1 ≤ T) (off : ¬(g : ℤ) ∣ x ∨ ¬(g : ℤ) ∣ x + T)
    (inside : (¬∃ j : ℤ, x ≤ j * g ∧ j * g ≤ x + T) →
      0 ≤ x ∧ (m : ℤ) * g + x + T ≤ B.l ∧ (m' : ℤ) * g + x + T ≤ B.l) :
    B.ent (m * g + x) (m * g + x + T) = B.ent (m' * g + x) (m' * g + x + T) := by
  rcases lt_or_ge g T with big | small
  · rw [C.large _ _ big, C.large _ _ big]
  have off' : ∀ m : ℕ, ¬(g : ℤ) ∣ m * g + x ∨ ¬(g : ℤ) ∣ m * g + x + T := by
    intro m
    have d : (g : ℤ) ∣ m * g := dvd_mul_left _ _
    rcases off with o | o
    · exact Or.inl fun c => o ((Int.dvd_add_right d).1 c)
    · exact Or.inr fun c => o ((Int.dvd_add_right d).1 (by rwa [add_assoc] at c))
  by_cases meet : ∃ j : ℤ, x ≤ j * g ∧ j * g ≤ x + T
  · have z : ∀ m : ℕ, B.ent (m * g + x) (m * g + x + T) = 0 := fun m => by
      obtain ⟨j, h1, h2⟩ := meet
      refine C.meet _ _ T1 ⟨m + j, ?_, ?_⟩ (off' m)
      · rw [add_mul]; omega
      · rw [add_mul]; omega
    rw [z, z]
  obtain ⟨x0, h1, h2⟩ := inside meet
  refine C.same T _ _ T1 small (by positivity) h1 (by positivity) h2 ?_ (off' m)
  push_cast
  rw [ZMod.natCast_self, mul_zero, mul_zero]

/-- **The row of two cells**: `eq:padded-arms` at `T = -n`, subtracted between the cells `k` and
`k₀`.  `split` is the vanishing of the clipped grades `u ≥ g`. -/
theorem row [NeZero g] {n a t k k₀ δ : ℕ} (hδ : B.e = δ) (a0 : 0 < a) (δa : δ < a + t)
    (_nδ : n + δ < g)
    (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g)
    (off : ¬g ∣ a + n + t - δ) (hk : k + 2 ≤ M) (hk₀ : k₀ + 2 ≤ M)
    (inner : δ = 0 ∨ 0 < k ∧ 0 < k₀)
    (split : ∀ m, m + 2 ≤ M → ∀ u, g ≤ u →
      B.ent ((m * g + a + n + t - δ : ℕ) : ℤ) ((m * g + a + t + u - δ : ℕ) : ℤ) = 0) :
    ∑ u ∈ range (n + 1), (Fp u ((a : ZMod g) + t + n - u) - Fp u t)
        * (B.ent ((k * g + a + n - u : ℕ) : ℤ) (k * g + a : ℕ)
          - B.ent ((k₀ * g + a + n - u : ℕ) : ℤ) (k₀ * g + a : ℕ))
      + ∑ u ∈ range (n + 1), (Fp u a + Fp u t)
        * (B.ent ((k * g + a + n + t - δ : ℕ) : ℤ) (k * g + a + t + u - δ : ℕ)
          - B.ent ((k₀ * g + a + n + t - δ : ℕ) : ℤ) (k₀ * g + a + t + u - δ : ℕ)) = 0 := by
  have δg : δ < g := by omega
  have ng : n < g := by omega
  have g0 : 0 < g := by omega
  have cell : ∀ m, m + 2 ≤ M → m * g + 2 * g ≤ B.l := fun m hm => by
    rw [C.span, ← add_mul]
    exact Nat.mul_le_mul_right _ hm
  have cl := cell k hk
  have cl₀ := cell k₀ hk₀
  have gN : ∀ m : ℕ, ((m * g : ℕ) : ZMod g) = 0 := fun m =>
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left g m)
  have NN : (B.l : ZMod g) = 0 := by rw [C.span, gN]
  have gdvdN : g ∣ B.l := C.span ▸ dvd_mul_left g M
  -- the arms at the positions of the two placements
  have toff : ¬g ∣ B.l - t := fun c => by
    have := Nat.dvd_sub gdvdN c
    rw [show B.l - (B.l - t) = t by omega] at this
    have := Nat.le_of_dvd t0 this
    omega
  have armK : ∀ u < g, B.arm u (B.l - t) = -Fp u t := by
    intro u ug
    rw [C.arms u ug _ (Nat.sub_le _ _) (by omega) (fun _ => toff) (fun _ => by omega),
      Nat.cast_sub (by omega), NN, ← C.skew u ug]
    congr 1
    rw [hδ]
    ring
  have armJ : ∀ m, m + 2 ≤ M → ∀ u < g, B.arm u (B.l - (m * g + a)) = -Fp u a := by
    intro m hm u ug
    have := cell m hm
    have Joff : ¬g ∣ B.l - (m * g + a) := fun c => by
      have h1 := Nat.dvd_sub gdvdN c
      rw [show B.l - (B.l - (m * g + a)) = m * g + a by omega,
        Nat.dvd_add_right (dvd_mul_left g m)] at h1
      have := Nat.le_of_dvd a0 h1
      omega
    rw [C.arms u ug _ (Nat.sub_le _ _) (by omega) (fun _ => Joff) (fun _ => by omega),
      Nat.cast_sub (by omega), NN, Nat.cast_add, gN, ← C.skew u ug]
    congr 1
    rw [hδ]
    ring
  have Ioff : ∀ m, ¬g ∣ m * g + a + n + t - δ := fun m c => by
    rw [show m * g + a + n + t - δ = m * g + (a + n + t - δ) by omega,
      Nat.dvd_add_right (dvd_mul_left g m)] at c
    exact off c
  have ne : ∀ m, m = k ∨ m = k₀ → m * g + a + n + t ≠ g := by
    intro m hm e
    rcases inner with d0 | pos
    · have m0 : m = 0 := by
        by_contra c
        have : 1 * g ≤ m * g := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero c)
        omega
      rw [m0, Nat.zero_mul, Nat.zero_add] at e
      exact off (by rw [d0, Nat.sub_zero, e])
    · have : 1 * g ≤ m * g := Nat.mul_le_mul_right _ (by omega)
      omega
  have armI : ∀ m, m = k ∨ m = k₀ → ∀ u < g, u ≤ m * g + a + n + t →
      B.arm u (m * g + a + n + t - δ) = Fp u ((a : ZMod g) + t + n - u) := by
    intro m hm u ug ui
    have := cell m (by rcases hm with rfl | rfl <;> assumption)
    have := ne m hm
    rw [C.arms u ug _ (by omega) (by omega) (fun _ => Ioff m) (fun _ => by omega),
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
  have place : ∀ m, m + 2 ≤ M →
      B.deriv (m * g + a + n + t - δ) (B.l - (m * g + a)) (B.l - t)
        = ∑ u ∈ range U, B.armsZ ((m * g + a + n : ℕ) : ℤ) (-n) t (m * g + a + n + t - δ)
            (m * g + a) u
          + quadPart B.X (m * g + a + n + t - δ) (B.l - (m * g + a)) (B.l - t) := by
    intro m hm
    have := cell m hm
    refine B.ordered_armsZ ?_ ?_ (by omega) (by omega) t0 (by omega) (by omega)
    · rw [hδ, Nat.cast_sub (by omega)]; push_cast; ring
    · push_cast; ring
  have quad : quadPart B.X (k * g + a + n + t - δ) (B.l - (k * g + a)) (B.l - t)
      = quadPart B.X (k₀ * g + a + n + t - δ) (B.l - (k₀ * g + a)) (B.l - t) := by
    rw [B.quadPart_eq_arms (m := n + δ) (by rw [hδ]; omega),
      B.quadPart_eq_arms (m := n + δ) (by rw [hδ]; omega)]
    refine congrArg Neg.neg (sum_congr rfl fun u hu => ?_)
    have un := mem_range.1 hu
    rw [armI k (Or.inl rfl) u (by omega) (by omega), armI k₀ (Or.inr rfl) u (by omega) (by omega),
      armJ k hk u (by omega), armJ k₀ hk₀ u (by omega), armJ k hk (n + δ - u) (by omega),
      armJ k₀ hk₀ (n + δ - u) (by omega)]
  have der : B.deriv (k * g + a + n + t - δ) (B.l - (k * g + a)) (B.l - t)
      = B.deriv (k₀ * g + a + n + t - δ) (B.l - (k₀ * g + a)) (B.l - t) := by
    refine C.deriv _ _ _ _ _ ?_
    have X : ∀ m, m = k ∨ m = k₀ → B.X (m * g + a + n + t - δ) (B.l - (m * g + a))
        = Fp (n + t) ((a : ZMod g) + t + n - (n + t : ℕ)) := by
      intro m hm
      have := cell m (by rcases hm with rfl | rfl <;> assumption)
      rw [← armI m hm (n + t) (by omega) (by omega)]
      unfold Board.arm armF
      rw [hδ, ite_eq_left (by omega),
        show B.l + (n + t) - δ - (m * g + a + n + t - δ) = B.l - (m * g + a) by omega]
    rw [X k (Or.inl rfl), X k₀ (Or.inr rfl)]
  have zero : ∑ u ∈ range U,
      (B.armsZ ((k * g + a + n : ℕ) : ℤ) (-n) t (k * g + a + n + t - δ) (k * g + a) u
        - B.armsZ ((k₀ * g + a + n : ℕ) : ℤ) (-n) t (k₀ * g + a + n + t - δ) (k₀ * g + a) u)
        = 0 := by
    have h1 := place k hk
    have h2 := place k₀ hk₀
    rw [der, quad, h2] at h1
    rw [sum_sub_distrib, sub_eq_zero]
    exact (add_right_cancel h1).symm
  -- the differences of the two families
  set c : ℕ → ℕ → K := fun m u => B.ent ((m * g + a + n : ℕ) - u : ℤ) (m * g + a : ℕ) with hc
  set d : ℕ → ℕ → K := fun m u =>
    B.ent ((m * g + a + n + t - δ : ℕ) : ℤ) (m * g + a + t + u - δ : ℕ) with hd
  have cEq : ∀ u, n < u → c k u = c k₀ u := by
    intro u nu
    have e : ∀ m : ℕ, c m u = B.ent (m * g + ((a : ℤ) + n - u))
        (m * g + ((a : ℤ) + n - u) + (u - n : ℕ)) := fun m => by
      simp only [hc]
      congr 1
      · push_cast; ring
      · push_cast [Nat.cast_sub nu.le]; ring
    rw [e, e]
    refine C.upper_eq (by omega) (Or.inr ?_) fun h => ?_
    · rw [show (a : ℤ) + n - u + (u - n : ℕ) = a by push_cast [Nat.cast_sub nu.le]; ring]
      exact fun hc => by
        have := Nat.le_of_dvd a0 (Int.natCast_dvd_natCast.1 hc)
        omega
    have pos : 0 ≤ (a : ℤ) + n - u := by
      by_contra hc
      refine h ⟨0, by omega, ?_⟩
      rw [zero_mul]
      omega
    have s : (a : ℤ) + n - u + (u - n : ℕ) = a := by push_cast [Nat.cast_sub nu.le]; ring
    have l1 : (k : ℤ) * g + 2 * g ≤ B.l := by exact_mod_cast cl
    have l2 : (k₀ : ℤ) * g + 2 * g ≤ B.l := by exact_mod_cast cl₀
    exact ⟨pos, by omega, by omega⟩
  have dEq : ∀ u, n < u → d k u = d k₀ u := by
    intro u nu
    have e : ∀ m : ℕ, d m u = B.ent (m * g + ((a : ℤ) + n + t - δ))
        (m * g + ((a : ℤ) + n + t - δ) + (u - n : ℕ)) := fun m => by
      simp only [hd]
      congr 1
      · rw [Nat.cast_sub (by omega)]; push_cast; ring
      · rw [Nat.cast_sub (by omega), Nat.cast_sub nu.le]; push_cast; ring
    rw [e, e]
    refine C.upper_eq (by omega) (Or.inl fun hc => off ?_) fun h => ?_
    · rw [← Int.natCast_dvd_natCast, Nat.cast_sub (by omega)]
      exact_mod_cast hc
    have s : (a : ℤ) + n + t - δ + (u - n : ℕ) = a + t + u - δ := by
      push_cast [Nat.cast_sub nu.le]
      ring
    have l1 : (k : ℤ) * g + 2 * g ≤ B.l := by exact_mod_cast cl
    have l2 : (k₀ : ℤ) * g + 2 * g ≤ B.l := by exact_mod_cast cl₀
    have short : (a : ℤ) + t + u - δ < 2 * g := by
      by_contra hc
      by_cases low : (a : ℤ) + n + t - δ ≤ g
      · refine h ⟨1, by omega, by omega⟩
      · refine h ⟨2, by omega, by omega⟩
    exact ⟨by omega, by omega, by omega⟩
  -- the term of grade `u`
  have term : ∀ u < U,
      B.armsZ ((k * g + a + n : ℕ) : ℤ) (-n) t (k * g + a + n + t - δ) (k * g + a) u
        - B.armsZ ((k₀ * g + a + n : ℕ) : ℤ) (-n) t (k₀ * g + a + n + t - δ) (k₀ * g + a) u
      = if u < g then (Fp u ((a : ZMod g) + t + n - u) - Fp u t) * (c k u - c k₀ u)
          + (Fp u a + Fp u t) * (d k u - d k₀ u) else 0 := by
    intro u _
    have jj : ∀ m : ℕ, ((m * g + a : ℕ) : ℤ) + t - (B.e : ℕ) + u
        = (m * g + a + t + u - δ : ℕ) := by
      intro m; rw [hδ, Nat.cast_sub (by omega)]; push_cast; ring
    have fx : ∀ m : ℕ, (t : ℤ) - -(n : ℤ) - u = (t : ℤ) + n - u := fun _ => by ring
    have fy : (B.l : ℤ) - t + -(n : ℤ) + u = (B.l : ℤ) - t - n + u := by ring
    split_ifs with ug
    swap
    · rw [not_lt] at ug
      have c0 : ∀ m, m + 2 ≤ M → c m u = 0 := by
        intro m hm
        have e : c m u = B.ent (m * g + a + n - u : ℤ)
            ((m * g + a + n - u : ℤ) + (u - n : ℕ)) := by
          simp only [hc]
          congr 1
          push_cast [Nat.cast_sub (show n ≤ u by omega)]; ring
        rw [e]
        refine C.meet _ _ (by omega) ⟨m, by omega, ?_⟩ (Or.inr ?_)
        · push_cast [Nat.cast_sub (show n ≤ u by omega)]; omega
        · rw [show (m : ℤ) * g + a + n - u + (u - n : ℕ) = ((m * g + a : ℕ) : ℤ) by
            push_cast [Nat.cast_sub (show n ≤ u by omega)]; ring]
          intro hc
          have h1 := Int.natCast_dvd_natCast.1 hc
          rw [Nat.dvd_add_right (dvd_mul_left g m)] at h1
          have := Nat.le_of_dvd a0 h1
          omega
      have d0 : ∀ m, m + 2 ≤ M → d m u = 0 := fun m hm => split m hm u ug
      have o1 : B.ent ((t : ℤ) + n - u) t = 0 := neg _ _ (by omega)
      have o2 : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u) = 0 := past _ _ (by omega)
      have ck := c0 k hk
      have ck₀ := c0 k₀ hk₀
      have dk := d0 k hk
      have dk₀ := d0 k₀ hk₀
      simp only [hc] at ck ck₀
      simp only [hd] at dk dk₀
      simp only [Board.armsZ, jj, fx k, fy, ck, ck₀, dk, dk₀, o1, o2, mul_zero,
        add_zero, sub_self]
    have aK := armK u ug
    have aJ := armJ k hk u ug
    have aJ₀ := armJ k₀ hk₀ u ug
    have o2 : ∀ m, m + 2 ≤ M → m * g + a + n + t < u →
        B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u) = 0 := fun m _ h => past _ _ (by omega)
    have first : ∀ m, m = k ∨ m = k₀ →
        B.arm u (m * g + a + n + t - δ)
            * (c m u - B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u))
          = Fp u ((a : ZMod g) + t + n - u)
            * (c m u - B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t - n + u)) := by
      intro m hm
      have hm2 : m + 2 ≤ M := by rcases hm with rfl | rfl <;> assumption
      by_cases ui : u ≤ m * g + a + n + t
      · rw [armI m hm u ug ui]
      have z1 : c m u = 0 := by
        simp only [hc]
        exact neg _ _ (by omega)
      rw [z1, o2 m hm2 (not_le.1 ui), sub_self, mul_zero, mul_zero]
    have f1 := first k (Or.inl rfl)
    have f2 := first k₀ (Or.inr rfl)
    simp only [Board.armsZ, jj, fx k, fy, aK, aJ, aJ₀]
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
  rw [cut _ fun u nu => by rw [cEq u nu, sub_self, mul_zero],
    cut _ fun u nu => by rw [dEq u nu, sub_self, mul_zero]] at zero
  have cn : ∀ m : ℕ, ∀ u ≤ n, B.ent ((m * g + a + n - u : ℕ) : ℤ) (m * g + a : ℕ) = c m u := by
    intro m u un
    simp only [hc]
    rw [Nat.cast_sub (show u ≤ m * g + a + n by omega)]
  refine Eq.trans ?_ zero
  refine congrArg₂ _ (sum_congr rfl fun u hu => ?_) rfl
  have un := mem_range.1 hu
  rw [cn k u (by omega), cn k₀ u (by omega)]

end CellBoard

end SkewExistenceAyb.Placements
