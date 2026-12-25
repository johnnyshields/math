/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wrapped.ShortGrid
import SkewExistenceAyb.Cutoffs.Periods

/-!
# The repetition of the list `J` on the grid `L s`

`J_y = Y_{y s, (R - y) s}`.  The linked lists at the unit `L s`, with the direct scores through
`R - 1` only, give `J_{y + L} = J_y` on positive proper sites, off the multiples of `L` when
`L ∣ R`.  This is the field `rep` of `Cutoffs.shortGroup_of_arrays`.
-/

namespace SkewExistenceAyb.Wrapped

open Finset
open SkewGluing hiding score
open SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.History
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction SkewExistenceAyb.Cutoffs

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- A function of period `P / L` preserved by every counted shift on the grid `L s` has period one,
`L` being the gcd of `P` with the endpoints of the direct scores below `R`. -/
private theorem periodic_one (H : ArrayFacts N m n (ent h.xM) X Y) {s R L P a W : ℕ}
    (L0 : 0 < L) (LP : L ∣ P) (am : a * (L * s) = m)
    (top : a + W = (R - 1) / L) (R0 : 0 < R)
    (scores : ∀ y z, y + z < R → X (y * s) (z * s) ≠ 0 → L ∣ y)
    (least : ∀ g, g ∣ P → (∀ y z, y + z < R → X (y * s) (z * s) ≠ 0 → g ∣ y) → g ∣ L)
    (U : ℤ → HField) (per : Function.Periodic U (P / L : ℕ))
    (term : ∀ j ≤ W, ∀ (y : ℕ) (x : ℤ),
      score X a (L * s) j y * (U x - U (x + y - (a : ℕ) - j)) = 0) :
    Function.Periodic U (1 : ℕ) := by
  classical
  have step : ∀ y z : ℕ, (y + z) * L < R → X (y * (L * s)) (z * (L * s)) ≠ 0 →
      Function.Periodic U (y : ℤ) := by
    intro y z lt ne x
    rcases Nat.eq_zero_or_pos y with rfl | y0
    · simp
    have am' : a * (L * s) ≤ (y + z) * (L * s) := by
      rw [am, add_mul]
      by_contra c
      exact ne (H.X_below _ _ (by omega))
    have az : a ≤ y + z := by
      by_contra c
      have s0 : 0 < s := Nat.pos_of_ne_zero fun s0 => ne (by
        simp only [s0, mul_zero]
        exact H.X_row _)
      have := Nat.mul_lt_mul_of_pos_right (show y + z < a by omega) (Nat.mul_pos L0 s0)
      omega
    have le : y + z ≤ a + W := by
      rw [top, Nat.le_div_iff_mul_le L0]
      omega
    have e := term (y + z - a) (by omega) z (x + y)
    have sc : score X a (L * s) (y + z - a) z ≠ 0 := by
      unfold score
      rw [ite_eq_left (by omega), show a + (y + z - a) - z = y by omega, H.X_skew]
      exact neg_ne_zero.2 ne
    have back : x + y + (z : ℤ) - (a : ℕ) - ((y + z - a : ℕ) : ℤ) = x := by
      rw [Nat.cast_sub az]
      push_cast
      ring
    rw [back] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left sc)
  set T : Finset ℕ := (range R).filter fun y : ℕ => Function.Periodic U (y : ℤ) with hT
  have g := periodic_finset_gcd per T fun y hy => (mem_filter.1 hy).2
  set d := Nat.gcd (P / L) (T.gcd id) with hd
  have dP : d * L ∣ P := by
    have := Nat.mul_dvd_mul_right (Nat.gcd_dvd_left (P / L) (T.gcd id)) L
    rwa [Nat.div_mul_cancel LP, ← hd] at this
  have key : d * L ∣ L := by
    refine least _ dP fun y z yz ne => ?_
    have Ly := scores y z yz ne
    have Lz := scores z y (by omega) (by rw [H.X_skew]; exact neg_ne_zero.2 ne)
    obtain ⟨y', rfl⟩ := Ly
    obtain ⟨z', rfl⟩ := Lz
    have per' : Function.Periodic U (y' : ℤ) := by
      refine step y' z' (by rw [add_mul, mul_comm y', mul_comm z']; exact yz) ?_
      rwa [show y' * (L * s) = L * y' * s by ring, show z' * (L * s) = L * z' * s by ring]
    have mem : y' ∈ T := by
      refine mem_filter.2 ⟨mem_range.2 ?_, per'⟩
      have := Nat.le_mul_of_pos_left y' L0
      omega
    have : d ∣ y' := (Nat.gcd_dvd_right (P / L) (T.gcd id)).trans (Finset.gcd_dvd mem)
    rw [mul_comm L y']
    exact Nat.mul_dvd_mul_right this L
  have d1 : d = 1 := by
    have h1 : d * L ∣ 1 * L := by rwa [one_mul]
    exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_right L0 h1)
  rwa [d1] at g

/-- A function of period one on `ℤ` is constant. -/
private theorem const_of_periodic_one {U : ℤ → HField} (per : Function.Periodic U (1 : ℕ))
    (x y : ℤ) : U x = U y := by
  have c : ∀ z : ℤ, U z = U 0 := fun z => by
    have := per.int_mul z 0
    simpa using this
  rw [c x, c y]

/-- **The list `J` repeats with `L`.**  `N = R s + γ`, `n + e = N`, `n ≤ R s`, `R - m / s < p / s`;
the direct entries of total below `R s` lie on `s ℤ²`, and `L` is the gcd of `p / s` with the
endpoints of those entries.  Then `J_{y + L} = J_y` at positive proper sites, excluding the
multiples of `L` when `L ∣ R`. -/
theorem J_period (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (mn : m < n) {s R γ e L : ℕ} (s0 : 0 < s) (sp : s ∣ p) (total : N = R * s + γ)
    (γs : γ < s) (nN : n + e = N) (es : e < s) (nR : n ≤ R * s) (Rm : R * s < m + p)
    (grid : ∀ u u', u + u' < R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (L0 : 0 < L) (LP : L ∣ p / s)
    (scores : ∀ y z, y + z < R → X (y * s) (z * s) ≠ 0 → L ∣ y)
    (least : ∀ g, g ∣ p / s → (∀ y z, y + z < R → X (y * s) (z * s) ≠ 0 → g ∣ y) → g ∣ L) :
    ∀ y, 0 < y → y + L < R → (L ∣ R → ¬L ∣ y) →
      Y ((y + L) * s) ((R - (y + L)) * s) = Y (y * s) ((R - y) * s) := by
  have H := arrayFacts data pre
  have p0 := LD.p_pos
  -- the unit `L s`
  set P := p / s with hP
  have Ps : P * s = p := Nat.div_mul_cancel sp
  have P0 : 0 < P := Nat.pos_of_ne_zero fun c => by
    rw [c, zero_mul] at Ps
    omega
  have s'p : L * s ∣ p := Ps ▸ Nat.mul_dvd_mul_right LP s
  have s'0 : 0 < L * s := Nat.mul_pos L0 s0
  have s'm : L * s ∣ m := s'p.trans LD.p_dvd
  set a := m / (L * s) with ha
  have am : a * (L * s) = m := Nat.div_mul_cancel s'm
  have aL : a * L * s = m := by rw [mul_assoc]; exact am
  have aLR : a * L < R := Nat.lt_of_mul_lt_mul_right (a := s) (by omega)
  have a0 : 0 < a := Nat.pos_of_ne_zero fun c => by
    rw [c, zero_mul] at am
    omega
  have LR : L < R := lt_of_le_of_lt (Nat.le_mul_of_pos_left L a0) aLR
  set M := (R - 1) / L with hM
  have aM : a ≤ M := (Nat.le_div_iff_mul_le L0).2 (by omega)
  have ML : M * L ≤ R - 1 := Nat.div_mul_le_self _ _
  set W := M - a with hW
  have top : a + W = M := by omega
  set R' := R / L with hR'
  have MR : M ≤ R' := Nat.div_le_div_right (by omega)
  have R'0 : 0 < R' := Nat.div_pos LR.le L0
  set v := R * s - n with hv
  have vs : v < L * s := by
    have := Nat.le_mul_of_pos_left s L0
    omega
  have es' : e < L * s := es.trans_le (Nat.le_mul_of_pos_left s L0)
  -- `R = R' L + R % L`
  have Rdm := Nat.div_add_mod' R L
  rw [← hR'] at Rdm
  have Rmod := Nat.mod_lt R L0
  have Rs : R * s = R' * (L * s) + R % L * s := by
    rw [← mul_assoc, ← add_mul, Rdm]
  have γ' : R % L * s + γ < L * s := by
    have := Nat.mul_le_mul_right s (show R % L + 1 ≤ L by omega)
    rw [add_mul, one_mul] at this
    omega
  -- the direct entries through the total of the score `a + W`
  have grid' : ∀ u u', u + u' ≤ (a + W) * (L * s) + v → X u u' ≠ 0 → L * s ∣ u ∧ L * s ∣ u' := by
    intro u u' le ne
    have le1 : (a + W) * (L * s) ≤ (R - 1) * s := by
      rw [top, ← mul_assoc]
      exact Nat.mul_le_mul_right s ML
    have e1 : (R - 1) * s + s = R * s := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have lt : u + u' < R * s := by omega
    obtain ⟨⟨y, rfl⟩, ⟨z, rfl⟩⟩ := grid u u' lt ne
    have yz : y + z < R := Nat.lt_of_mul_lt_mul_left (a := s) (by rwa [mul_add, mul_comm s R])
    rw [mul_comm s y, mul_comm s z] at ne
    have Ly := scores y z yz ne
    have Lz := scores z y (by omega) (by rw [H.X_skew]; exact neg_ne_zero.2 ne)
    rw [mul_comm L s]
    exact ⟨Nat.mul_dvd_mul_left s Ly, Nat.mul_dvd_mul_left s Lz⟩
  have P' : p / (L * s) = P / L := by rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  have cast_v : (n : ℤ) + v = (R : ℤ) * s := by
    have : n + v = R * s := by omega
    exact_mod_cast this
  -- the table entry at the site `i L + r`
  have entry : ∀ i r : ℕ, i * L + r ≤ R →
      table Y n v (L * s) (r * s) 0 i = Y ((i * L + r) * s) ((R - (i * L + r)) * s) := by
    intro i r le
    have le' := Nat.mul_le_mul_right s le
    have e1 : (i : ℤ) * ((L * s : ℕ) : ℤ) + ((r * s : ℕ) : ℤ) = (((i * L + r) * s : ℕ) : ℤ) := by
      push_cast
      ring
    have e2 : (n : ℤ) + v + ((0 : ℕ) : ℤ) * ((L * s : ℕ) : ℤ) - (((i * L + r) * s : ℕ) : ℤ)
        = (((R - (i * L + r)) * s : ℕ) : ℤ) := by
      rw [Nat.cast_mul (R - (i * L + r)), Nat.cast_sub le, Nat.cast_mul (i * L + r)]
      push_cast
      linear_combination cast_v
    unfold table atZ
    rw [e1, e2, ite_eq_left ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩, Int.toNat_natCast,
      Int.toNat_natCast]
  -- the regular classes
  have regular : ∀ y, 0 < y → y + L < R → y % L ≠ 0 → y % L ≠ R % L →
      Y ((y + L) * s) ((R - (y + L)) * s) = Y (y * s) ((R - y) * s) := by
    intro y y0 yR r0 rR
    set r := y % L with hr
    set i := y / L with hi
    have ydm : i * L + r = y := Nat.div_add_mod' y L
    have rL : r < L := Nat.mod_lt _ L0
    set l' := (R - r) / L with hl'
    set σ := (R - r) % L with hσ
    have σdm : l' * L + σ = R - r := Nat.div_add_mod' (R - r) L
    have σL : σ < L := Nat.mod_lt _ L0
    have σ0 : 0 < σ := by
      refine Nat.pos_of_ne_zero fun c => rR ?_
      have : R = r + l' * L := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt rL]
    have Rsplit : R * s = l' * (L * s) + r * s + σ * s := by
      rw [← mul_assoc, ← add_mul, ← add_mul]
      congr 1
      omega
    have split : RegularSplit ((L * s : ℕ) : ℤ) n ((N : ℤ) - n) v l' ((r * s : ℕ) : ℤ)
        ((σ * s : ℕ) : ℤ) R' ((R % L * s + γ : ℕ) : ℤ) := by
      have h1 : r * s < L * s := Nat.mul_lt_mul_of_pos_right rL s0
      have h2 : σ * s < L * s := Nat.mul_lt_mul_of_pos_right σL s0
      have h3 : n + v = l' * (L * s) + r * s + σ * s := by omega
      have h4 : N = R' * (L * s) + (R % L * s + γ) := by omega
      have h5 : (N : ℤ) - n = e := by omega
      rw [h5]
      exact
        { s_pos := by exact_mod_cast s'0
          v0 := Int.natCast_nonneg _
          vs := by exact_mod_cast vs
          e0 := Int.natCast_nonneg _
          es := by exact_mod_cast es'
          γ0 := Int.natCast_nonneg _
          γs := by exact_mod_cast γ'
          total := by exact_mod_cast nN.trans h4
          split := by exact_mod_cast h3
          τ0 := by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero r0) s0
          τs := by exact_mod_cast h1
          σ0 := by exact_mod_cast Nat.mul_pos σ0 s0
          σs := by exact_mod_cast h2 }
    have lists := linked_lists_of_arrays_le data LD pQ low mN pre s'0 s'p (W := W) (by omega) split
      (by rwa [← ha])
    rw [← ha, P'] at lists
    set V := table Y n v (L * s) (r * s) with hV
    set H₀ := (l' : ℤ) - ((N : ℤ) - ((σ * s : ℕ) : ℤ)) / ((L * s : ℕ) : ℤ) with hH
    have one : Function.Periodic (tableExt V H₀ (P / L) 0) (1 : ℕ) :=
      periodic_one H L0 LP am top (by omega) scores least _
        (tableExt_periodic V H₀ (P / L) 0) fun j jW y x => by
          simpa only [Nat.sub_self] using (lists j jW).2 j le_rfl y x
    have H0 : H₀ ≤ 0 := by
      have le : (l' : ℤ) * ((L * s : ℕ) : ℤ) ≤ (N : ℤ) - ((σ * s : ℕ) : ℤ) := by
        have : l' * (L * s) + σ * s ≤ N := by omega
        have : (l' : ℤ) * ((L * s : ℕ) : ℤ) + ((σ * s : ℕ) : ℤ) ≤ N := by exact_mod_cast this
        omega
      have := (Int.le_ediv_iff_mul_le (by exact_mod_cast s'0)).2 le
      omega
    have val : ∀ k : ℕ, k * L + r < R → V 0 k = tableExt V H₀ (P / L) 0 k := by
      intro k kR
      refine ((lists 0 (Nat.zero_le _)).1 k (by omega) ?_).symm
      rw [Int.le_ediv_iff_mul_le (by exact_mod_cast s'0)]
      have : k * (L * s) + r * s ≤ N := by
        have := Nat.mul_le_mul_right s kR.le
        rw [add_mul, mul_assoc] at this
        omega
      have : (k : ℤ) * ((L * s : ℕ) : ℤ) + ((r * s : ℕ) : ℤ) ≤ N := by exact_mod_cast this
      omega
    have next : (i + 1) * L + r = y + L := by rw [add_mul, one_mul]; omega
    have e1 := entry i r (by omega)
    have e2 := entry (i + 1) r (by omega)
    rw [ydm] at e1
    rw [next] at e2
    rw [← e1, ← e2, ← hV, val (i + 1) (by omega), val i (by omega)]
    exact const_of_periodic_one one _ _
  -- the multiples of `L`, at `L` off `R`
  have mixed : ¬L ∣ R → ∀ i : ℕ, 0 < i → (i + 1) * L < R →
      Y ((i + 1) * L * s) ((R - (i + 1) * L) * s) = Y (i * L * s) ((R - i * L) * s) := by
    intro LnR i i0 iR
    have σ0 : 0 < R % L := Nat.pos_of_ne_zero fun c => LnR (Nat.dvd_of_mod_eq_zero c)
    have split : n + v = R' * (L * s) + R % L * s := by omega
    have total' : n + e = R' * (L * s) + (R % L * s + γ) := by omega
    have WP : W < p / (L * s) := by
      rw [P']
      have RaP : R < a * L + P := by
        refine Nat.lt_of_mul_lt_mul_right (a := s) ?_
        rw [add_mul, aL, Ps]
        exact Rm
      have : M < a + P / L := by
        refine Nat.lt_of_mul_lt_mul_right (a := L) ?_
        rw [add_mul, Nat.div_mul_cancel LP]
        omega
      omega
    have lists := mixed_lists_of_arrays_le data LD pQ low mN pre s'0 s'p (W := W) (R := R') vs es'
      γ' nN (by omega) R'0 total' split (Nat.mul_pos σ0 s0)
      (Nat.mul_lt_mul_of_pos_right Rmod s0) WP (by rwa [← ha])
    rw [← ha, P'] at lists
    have H0 : R' - (N - R % L * s) / (L * s) = 0 := by
      refine Nat.sub_eq_zero_of_le ((Nat.le_div_iff_mul_le s'0).2 ?_)
      omega
    simp only [H0] at lists
    set V := table Y n v (L * s) 0 with hV
    have one : Function.Periodic (mixedExt V 0 (P / L) 0) (1 : ℕ) :=
      periodic_one H L0 LP am top (by omega) scores least _
        (mixedExt_periodic V 0 (P / L) 0) fun j jW y x => by
          simpa only [Nat.sub_self] using (lists j jW).2 j le_rfl y x
    have val : ∀ k : ℕ, 0 < k → k * L < R → V 0 k = mixedExt V 0 (P / L) 0 k := by
      intro k k0 kR
      refine ((lists 0 (Nat.zero_le _)).1 k (by omega) ?_).symm
      rw [top, hM, Nat.le_div_iff_mul_le L0]
      omega
    have e1 := entry i 0 (by rw [add_mul, one_mul] at iR; omega)
    have e2 := entry (i + 1) 0 (by omega)
    rw [zero_mul, add_zero] at e1 e2
    rw [← e1, ← e2, ← hV, val (i + 1) (by omega) iR,
      val i i0 (by rw [add_mul, one_mul] at iR; omega)]
    exact const_of_periodic_one one _ _
  intro y y0 yR off
  by_cases r0 : y % L = 0
  · have Ly : L ∣ y := Nat.dvd_of_mod_eq_zero r0
    have LnR : ¬L ∣ R := fun d => off d Ly
    obtain ⟨i, rfl⟩ := Ly
    have i0 : 0 < i := Nat.pos_of_ne_zero fun c => by simp [c] at y0
    have e : L * i + L = (i + 1) * L := by ring
    rw [e, mul_comm L i]
    exact mixed LnR i i0 (by omega)
  by_cases rR : y % L = R % L
  swap
  · exact regular y y0 yR r0 rR
  -- the mirror of a multiple of `L`
  have LnR : ¬L ∣ R := fun d => r0 (by rw [rR]; exact Nat.mod_eq_zero_of_dvd d)
  have d : L ∣ R - y := (Nat.modEq_iff_dvd' (by omega)).1 rR
  obtain ⟨k, hk⟩ := d
  have k1 : 1 < k := by
    by_contra c
    have := Nat.mul_le_mul_left L (show k ≤ 1 by omega)
    omega
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have e1 : (i + 1) * L = R - y := by rw [hk, mul_comm]
  have e0 : i * L = R - (y + L) := by rw [add_mul, one_mul] at e1; omega
  have m := mixed LnR i (by omega) (by omega)
  rw [e1, e0, show R - (R - y) = y by omega, show R - (R - (y + L)) = y + L by omega] at m
  rw [H.Y_skew ((y + L) * s), H.Y_skew (y * s), ← m]

/-- **The repetition in the form used by the odd cycle**: with `b_i = J_{R-i}`, the field `rep` of
`Cutoffs.shortGroup_of_arrays`. -/
theorem J_rep (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (mn : m < n) {s R γ e L : ℕ} (s0 : 0 < s) (sp : s ∣ p) (total : N = R * s + γ)
    (γs : γ < s) (nN : n + e = N) (es : e < s) (nR : n ≤ R * s) (Rm : R * s < m + p)
    (grid : ∀ u u', u + u' < R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (L0 : 0 < L) (LP : L ∣ p / s)
    (scores : ∀ y z, y + z < R → X (y * s) (z * s) ≠ 0 → L ∣ y)
    (least : ∀ g, g ∣ p / s → (∀ y z, y + z < R → X (y * s) (z * s) ≠ 0 → g ∣ y) → g ∣ L) :
    ∀ i, 0 < i → i + L < R → (L ∣ R → ¬L ∣ i) →
      Y ((R - (i + L)) * s) ((i + L) * s) = Y ((R - i) * s) (i * s) := by
  intro i i0 iR off
  have key := J_period data LD pQ low mN pre mn s0 sp total γs nN es nR Rm grid L0 LP scores
    least (R - (i + L)) (by omega) (by omega) (fun d c => off d (by
      have e : i = R - (R - (i + L)) - L := by omega
      rw [e]
      exact Nat.dvd_sub (Nat.dvd_sub d c) dvd_rfl))
  rw [show R - (i + L) + L = R - i by omega, show R - (R - i) = i by omega,
    show R - (R - (i + L)) = i + L by omega] at key
  exact key.symm

end SkewExistenceAyb.Wrapped
