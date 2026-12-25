/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.Lists

/-!
# A first failure on the matrices of a coequal pair

* `rows_of_changed`: the rows of `X'` below the lag stay zero.
* `grid_one`: the grid hypothesis at the first grade.
* `two_box_first_failure`: at the first grade with a carrier pair off the grid, an entry with both
  exponents off `ℓ ℤ` forces a proper period `q` of the completed component, with
  `n - m - r < q`, `D_X < q`, and the next period of `eq:next-period`.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers

/-- The rows of `X` below the lag stay zero after any common change of variable. -/
theorem rows_of_changed {F B : Diagram} {N m n Q t D q₀ : ℕ} {h : Coequal F B N}
    (pair : ¬IsTranslate F B) (data : Entry h m n Q t D q₀) {X' Y' : ℕ → ℕ → HField}
    (c : Changed (ent h.xM) (ent h.turn.xM) X' Y') : ∀ i < D, ∀ j, X' i j = 0 := by
  have base : ∀ i < D, ∀ j, ent h.xM i j = 0 := by
    obtain ⟨D', -, -, hu, hune, rows, -⟩ := h.exists_pivot_row cutWindow pair
    have e : D' = D := by
      rcases lt_trichotomy D' D with c' | c' | c'
      · exact absurd (data.lag_eq D' c') hune
      · exact c'
      · exact absurd (hu D c') data.lag_ne
    subst e
    intro i hi j
    by_cases hj : j ≤ N
    · exact rows i hi j hj
    · exact dite_eq_right fun c' => hj (by omega)
  induction c with
  | refl => exact base
  | step θ r _ _ ih => exact fun i hi j => substXY_row ih hi j

/-- At `r = 1` the grid hypothesis holds: below the first total nothing is nonzero, and the first
diagonal lies on the grid. -/
theorem grid_one {N m n L : ℕ} {X Y : ℕ → ℕ → HField} {C : ZMod L → HField}
    (R : Reduced N m n X Y) (P : Profile N m n X Y L C) :
    ∀ u v, u ≤ N → v ≤ N → u + v < m + 1 → X u v ≠ 0 → L ∣ u ∧ L ∣ v := by
  intro u v hu hv uv ne
  rcases (Nat.lt_succ_iff.1 uv).lt_or_eq with c | c
  · exact absurd (R.belowX u v hu hv c) ne
  · exact P.grid u v hu hv c ne

/-- **A first failure of the two-box lists.**  Let `m < n`, let `X'` come from a common change of
variable with a `Profile` of period `L`, let `1 ≤ r ≤ n - m`, and let every entry of `X'` of total
below `m + r` lie on `L ℤ`.  If `X'` has a nonzero entry of total `m + r` with both exponents off
`L ℤ`, then the completed component `G` has a proper period `q ∣ L, n - m` with `n - m - r < q`
and `D_X < q`, off whose multiples the leading cycle is its lift average; and with `r < n - m` and
a nonzero lift average it has a next period `P ∣ q, δ` (`eq:next-period`). -/
theorem two_box_first_failure_with_least {F B : Diagram} {N m n Q t D q₀ : ℕ} {h : Coequal F B N}
    (pair : ¬IsTranslate F B) (data : Entry h m n Q t D q₀) (mn : m < n)
    {X' Y' : ℕ → ℕ → HField} (c : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    {L : ℕ} [NeZero L] {C : ZMod L → HField} (P : Profile N m n X' Y' L C)
    {r : ℕ} (r1 : 1 ≤ r) (rH : r ≤ n - m)
    (grid : ∀ u v, u ≤ N → v ≤ N → u + v < m + r → X' u v ≠ 0 → L ∣ u ∧ L ∣ v)
    {u v : ℕ} (uv : u + v = m + r) (hu : ¬L ∣ u) (hv : ¬L ∣ v) (ne : X' u v ≠ 0) :
    ∃ q : ℕ, 1 < q ∧ q < L ∧ q ∣ L ∧ q ∣ n - m ∧ n - m - r < q ∧ D < q ∧
      (∀ y : ZMod L, ¬(q : ZMod L) ∣ y →
        ((L / q : ℕ) : HField) * C y = ∑ j ∈ range (L / q), C (y - j * q)) ∧
      ∃ G : ZMod L → HField, Periodic G (q : ZMod L) ∧
        (∀ z, Periodic G z ↔ (q : ZMod L) ∣ z) ∧ G 0 = 0 ∧
        (∀ y, G ((n : ZMod L) + (n - m - r : ℕ) - y) = -G y) ∧
        (∀ i j k, i + j + k = (n : ZMod L) + (n - m - r : ℕ) →
          G i * (C j + C k) + G j * (C k + C i) + G k * (C i + C j) = 0) ∧
        (∀ i : ℕ, 0 < i → i < n → (i : ZMod L) ≠ n → (i : ZMod L) ≠ (n - m - r : ℕ) →
          G i = xw X' m n i r) ∧ G ≠ 0 ∧
        (0 < n - m - r → liftSum q C ≠ 0 → ∃ P : ℕ, 3 ≤ P ∧ P < q ∧ P ∣ q ∧
          P ∣ n - m - r ∧
          (∀ p : ℕ, (∀ y, liftSum q C (y + p) = liftSum q C y) ↔ P ∣ p) ∧
          (∀ i : ℕ, ¬P ∣ i → G i = 0)) := by
  have nN := data.nN
  have R := (reduced_of_changed h data.vX data.vY c).1
  have S := regularLifts_of_grid R P mn nN r1 rH grid
  have u0 : u ≠ 0 := fun e => hu (e ▸ dvd_zero L)
  have v0 : v ≠ 0 := fun e => hv (e ▸ dvd_zero L)
  have rows := rows_of_changed pair data c
  have colX : ∀ u, X' u 0 = 0 := fun u => by rw [R.skewX, R.rowX, neg_zero]
  have cρ : ((n % L : ℕ) : ZMod L) = n := ZMod.natCast_mod n L
  set δ : ℕ := n - m - r with hδ
  set i : ℕ := δ + v with hi
  have un : u < n := by omega
  have iu : i = n - u := by omega
  have r1' : (i : ZMod L) ≠ (n % L : ℕ) := by
    rw [cρ, iu, Nat.cast_sub un.le]
    intro e
    exact hu ((ZMod.natCast_eq_zero_iff u L).1 (by linear_combination -e))
  have r2' : (i : ZMod L) ≠ δ := by
    rw [hi, Nat.cast_add]
    intro e
    exact hv ((ZMod.natCast_eq_zero_iff v L).1 (by linear_combination e))
  have xi : xw X' m n i r ≠ 0 := by
    rw [xw, ite_eq_left (by omega : i ≤ n ∧ n - m ≤ i + r), show n - i = u by omega,
      show i + r - (n - m) = v by omega]
    exact ne
  obtain ⟨G, val, odd, full, fail⟩ := S.first_failure
  have G0 : G ≠ 0 := fun e => xi (by
    rw [← val i (by omega) (by omega) r1' r2', e]; rfl)
  obtain ⟨q, q1, qL, qd, qρ, δq, per, blank, avgq⟩ := fail G0
  have : NeZero q := ⟨by omega⟩
  have pG : Periodic G (q : ZMod L) := (per _).2 dvd_rfl
  have qn : q ∣ n % L := by
    have := map_dvd (ZMod.castHom qd (ZMod q)) qρ
    rwa [map_natCast, map_natCast, ZMod.natCast_self, zero_dvd_iff,
      ZMod.natCast_eq_zero_iff] at this
  have qH : q ∣ n - m := by
    have qn' : q ∣ n := (Nat.dvd_mod_iff qd).1 qn
    exact Nat.dvd_sub qn' (qd.trans P.dvd_m)
  have Dq : D < q := by
    -- a nonzero value of the component below `q` is a real entry of `X'`
    obtain ⟨a, aq, Ga⟩ : ∃ a < q, G (a : ZMod L) ≠ 0 := by
      by_contra none
      push Not at none
      refine G0 (funext fun y => ?_)
      have e : y = (y.val % q : ℕ) + (y.val / q : ℕ) * (q : ZMod L) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
      rw [e, pG.nat_mul (y.val / q), none _ (Nat.mod_lt _ (by omega))]
      rfl
    have aδ : δ < a := by
      by_contra c'
      exact Ga (blank a (by omega))
    have Gρ : G ((n % L : ℕ) : ZMod L) = 0 := by
      have p : Periodic G ((n % L : ℕ) : ZMod L) := (per _).2 qρ
      have := p 0
      rw [zero_add] at this
      rw [this, ← Nat.cast_zero]
      exact blank 0 (Nat.zero_le _)
    have Gδ : G (δ : ZMod L) = 0 := blank δ le_rfl
    have a1 : (a : ZMod L) ≠ (n % L : ℕ) := fun e => Ga (e ▸ Gρ)
    have a2 : (a : ZMod L) ≠ δ := fun e => Ga (e ▸ Gδ)
    have Ln : q < n := by
      have := S.long
      omega
    have xa := val a (by omega) (by omega) a1 a2
    have xa0 : xw X' m n a r ≠ 0 := xa ▸ Ga
    rw [xw, ite_eq_left (by omega : a ≤ n ∧ n - m ≤ a + r), R.skewX] at xa0
    have : D ≤ a + r - (n - m) := by
      by_contra c'
      exact xa0 (by rw [rows _ (by omega), neg_zero])
    omega
  refine ⟨q, q1, qL, qd, qH, δq, Dq, avgq, G, pG, per, ?_, ?_, ?_, ?_, G0, ?_⟩
  · have := blank 0 (Nat.zero_le _)
    rwa [Nat.cast_zero] at this
  · rw [← cρ]; exact odd
  · rw [← cρ]; exact full
  · intro i i0 il a1 a2
    exact val i i0 il (by rwa [cρ]) a2
  · intro δ0 avg
    obtain ⟨P, P3, Pq, Pdq, Pδ, Pper, Poff, -⟩ :=
      next_period qd C G ((n % L : ℕ) : ZMod L) δ δ0 δq qρ S.odd odd G0 per blank full avg
    exact ⟨P, P3, Pq, Pdq, Pδ, Pper, Poff⟩

/-- The first failure, projecting the same component's least-period certificate. -/
theorem two_box_first_failure {F B : Diagram} {N m n Q t D q₀ : ℕ} {h : Coequal F B N}
    (pair : ¬IsTranslate F B) (data : Entry h m n Q t D q₀) (mn : m < n)
    {X' Y' : ℕ → ℕ → HField} (c : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    {L : ℕ} [NeZero L] {C : ZMod L → HField} (P : Profile N m n X' Y' L C)
    {r : ℕ} (r1 : 1 ≤ r) (rH : r ≤ n - m)
    (grid : ∀ u v, u ≤ N → v ≤ N → u + v < m + r → X' u v ≠ 0 → L ∣ u ∧ L ∣ v)
    {u v : ℕ} (uv : u + v = m + r) (hu : ¬L ∣ u) (hv : ¬L ∣ v) (ne : X' u v ≠ 0) :
    ∃ q : ℕ, 1 < q ∧ q < L ∧ q ∣ L ∧ q ∣ n - m ∧ n - m - r < q ∧ D < q ∧
      (∀ y : ZMod L, ¬(q : ZMod L) ∣ y →
        ((L / q : ℕ) : HField) * C y = ∑ j ∈ range (L / q), C (y - j * q)) ∧
      (0 < n - m - r → liftSum q C ≠ 0 → ∃ P : ℕ, 3 ≤ P ∧ P < q ∧ P ∣ q ∧
        P ∣ n - m - r ∧
        ∀ p : ℕ, (∀ y, liftSum q C (y + p) = liftSum q C y) ↔ P ∣ p) ∧
      ∃ G : ZMod L → HField, Periodic G (q : ZMod L) ∧ G 0 = 0 ∧
        (∀ y, G ((n : ZMod L) + (n - m - r : ℕ) - y) = -G y) ∧
        (∀ i j k, i + j + k = (n : ZMod L) + (n - m - r : ℕ) →
          G i * (C j + C k) + G j * (C k + C i) + G k * (C i + C j) = 0) ∧
        (∀ i : ℕ, 0 < i → i < n → (i : ZMod L) ≠ n → (i : ZMod L) ≠ (n - m - r : ℕ) →
          G i = xw X' m n i r) ∧ G ≠ 0 := by
  obtain ⟨q, q1, qL, qd, qH, gap, lag, avg, G, per, _, zero, odd, eq, val, neG, next⟩ :=
    two_box_first_failure_with_least pair data mn c P r1 rH grid uv hu hv ne
  refine ⟨q, q1, qL, qd, qH, gap, lag, avg, ?_, G, per, zero, odd, eq, val, neG⟩
  intro delta positive
  obtain ⟨P', P3, Pq, Pd, Pδ, Pper, _⟩ := next delta positive
  exact ⟨P', P3, Pq, Pd, Pδ, Pper⟩

end SkewExistenceAyb.Boxes
