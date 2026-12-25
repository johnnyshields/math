/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.ShortGroup

/-!
# `app:cutoffs`: the conclusion of the high protected choice

`a i = A_{R-i}`, `b i = J_{R-i}` are the lists of the genuine simultaneous list, `U` and `W` the
current tables at the arguments `1, …, R`, and `eq:short-mixed` holds at two protected arguments
with its charges paid.  Then `U` is constant: in the case with the joint term, from
`short_group_cycle`; in the case without it, from the generation of `ℤ / L` by the active high
protected shifts.

An argument `y` is protected if `L ∤ y` or `R - L < y`, high if moreover `L < y`.
-/

namespace SkewExistenceAyb.History

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- `eq:short-mixed` with its charges paid, at two arguments which are protected and high
(`L < x`, `L < y`), the only pairs at which the grid charges are paid.  The landing
`z = x + y - R` is arbitrary. -/
def MixedShort (L R : ℕ) (A J U W : ℕ → K) : Prop :=
  ∀ x y z, L < x → x ≤ R → L < y → y ≤ R → 0 < z → z < R → x + y = R + z →
    (¬L ∣ x ∨ R - L < x) → (¬L ∣ y ∨ R - L < y) →
    A x * (U y - U z) + A y * (U x - U z) + J x * (W y - W z) + J y * (W x - W z) = 0

omit [Field K] [CharZero K] in
/-- A table of period `L` on `[1, R]` takes equal values at equal classes. -/
private theorem same_class {L R : ℕ} {U : ℕ → K}
    (per : ∀ y, 0 < y → y + L ≤ R → U (y + L) = U y) :
    ∀ k y, 0 < y → y + L * k ≤ R → U (y + L * k) = U y := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro y y0 yR
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at yR ⊢
    rw [per _ (by omega) yR, ih y y0 (by omega)]

omit [Field K] [CharZero K] in
/-- Constancy from the last period. -/
private theorem constant_of_top {L R : ℕ} {U : ℕ → K} (L0 : 0 < L) (LR : L < R)
    (per : ∀ y, 0 < y → y + L ≤ R → U (y + L) = U y)
    (top : ∀ j, j < L → U (R - j) = U R) : ∀ y, 0 < y → y ≤ R → U y = U R := by
  intro y y0 yR
  have e : y + L * ((R - y) / L) = R - (R - y) % L := by
    have := Nat.mod_add_div (R - y) L
    omega
  have lt := Nat.mod_lt (R - y) L0
  rw [← same_class per ((R - y) / L) y y0 (by omega), e, top _ lt]

/-- **The high protected choice with the joint term.**  Under the hypotheses of
`short_group_cycle`, `eq:short-mixed` at the high protected pairs and the `L`-step of `U`, the
table `U` is constant on `[1, R]`.  A low argument `y ≤ L` is read at its lift `y + L`, for the
level of `U` only. -/
theorem high_choice_joint {L R w : ℕ} {a b : ℕ → K} (H : ShortGroup L R w a b) {U W : ℕ → K}
    (mixed : MixedShort L R (fun x => a (R - x)) (fun x => b (R - x)) U W)
    (per : ∀ y, 0 < y → y + L ≤ R → U (y + L) = U y) :
    ∀ y, 0 < y → y ≤ R → U y = U R := by
  obtain ⟨w3, r, u, r1, rw', rL, rR, ur, uodd, off⟩ := short_group_cycle H
  have large := H.large
  have wL := H.w_lt
  have L0 : 0 < L := by omega
  have r0 : 0 < r := by omega
  have rleL : r ≤ L := Nat.le_of_dvd L0 rL
  have a1 : a 1 ≠ 0 := H.a_one
  have b1 : b 1 = 0 := H.first 1 (by omega) (by omega)
  -- the full active class: `a i = a 1`, `b i = 0` on `i ≡ 1`
  have nr1 : ¬r ∣ 1 := fun c => by
    have := Nat.le_of_dvd Nat.one_pos c
    omega
  have class1 : ∀ i, 0 < i → i < R → r ∣ i - 1 → a i = a 1 ∧ b i = 0 := by
    intro i i0 iR ri
    have ni : ¬r ∣ i := fun c => nr1 (by
      have := Nat.dvd_sub c ri
      rwa [show i - (i - 1) = 1 by omega] at this)
    have e1 := off i i0 iR ni
    have e2 := off 1 Nat.one_pos (by omega) nr1
    refine ⟨?_, e1.1⟩
    rw [e1.2, e2.2]
    have : (i : ℤ) = 1 + (r : ℤ) * ((i - 1) / r : ℕ) := by
      have := Nat.mul_div_cancel' ri
      have h : i = 1 + r * ((i - 1) / r) := by omega
      exact_mod_cast h
    rw [this, mul_comm (r : ℤ)]
    exact ur.int_mul _ 1
  -- the arguments `y ≡ -1`
  have active : ∀ y, 0 < y → y < R → r ∣ y + 1 →
      a (R - y) = a 1 ∧ b (R - y) = 0 ∧ ¬L ∣ y := by
    intro y y0 yR ry
    have c := class1 (R - y) (by omega) (by omega) (by
      have := Nat.dvd_sub rR ry
      rwa [show R - (y + 1) = R - y - 1 by omega] at this)
    refine ⟨c.1, c.2, fun d => nr1 ?_⟩
    have := Nat.dvd_sub ry (rL.trans d)
    rwa [show y + 1 - y = 1 by omega] at this
  -- `eq:short-mixed` against `R`
  have against : ∀ y, L < y → y < R → (¬L ∣ y ∨ R - L < y) → b (R - y) = 0 →
      a (R - y) ≠ 0 → U y = U R := by
    intro y Ly yR py J0 A0
    have e := mixed R y y (by omega) le_rfl Ly yR.le (by omega) yR rfl (Or.inr (by omega)) py
    simp only [J0, sub_self, mul_zero, add_zero, zero_mul, zero_add] at e
    exact (sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left A0)).symm
  have levelR : ∀ y, 0 < y → y < R → r ∣ y + 1 → U y = U R := by
    intro y y0 yR ry
    obtain ⟨A1, J0, nL⟩ := active y y0 yR ry
    rcases lt_or_ge L y with Ly | yL
    · exact against y Ly yR (Or.inl nL) J0 (A1 ▸ a1)
    -- the fitted lift of a low argument: `y + L` is high, off `L`, and on the same class
    have ry' : r ∣ y + L + 1 := by
      rw [show y + L + 1 = y + 1 + L by omega]
      exact Nat.dvd_add ry rL
    obtain ⟨A1', J0', nL'⟩ := active (y + L) (by omega) (by omega) ry'
    rw [← per y y0 (by omega)]
    exact against (y + L) (by omega) (by omega) (Or.inl nL') J0' (A1' ▸ a1)
  -- the classes with a nonzero `b`
  have joint : ∀ j, 0 < j → j < L → b j ≠ 0 → U (R - j) = U R := by
    intro j j0 jL bj
    have rj : r ∣ j := by
      by_contra c
      exact bj (off j j0 (by omega) c).1
    have aj : a j = 0 := by
      have := H.disjoint j j0 (by omega) (Or.inr jL)
        (Or.inl fun c => by exact absurd (Nat.le_of_dvd j0 c) (by omega))
      exact (mul_eq_zero.1 this).resolve_right bj
    -- the displayed equation
    have E : ∀ y, L < y → y < R → r ∣ y + 1 →
        a 1 * (U (R - j) - U R) + b j * (W y - W (y - j)) = 0 := by
      intro y Ly yR ry
      have jy : j < y := by omega
      obtain ⟨A1, J0, nL⟩ := active y (by omega) yR ry
      have lv : U (y - j) = U R := by
        have ry' : r ∣ y - j + 1 := by
          have := Nat.dvd_sub ry rj
          rwa [show y + 1 - j = y - j + 1 by omega] at this
        exact levelR (y - j) (by omega) (by omega) ry'
      have e := mixed (R - j) y (y - j) (by omega) (by omega) Ly yR.le (by omega)
        (by omega) (by omega) (Or.inr (by omega)) (Or.inl nL)
      simp only [show R - (R - j) = j by omega, aj, J0, A1, zero_mul, zero_add, add_zero] at e
      rwa [lv] at e
    -- `W` repeats by `L` on the class
    have step : ∀ y, L < y → y < R - L → r ∣ y + 1 → W (y + L) = W y := by
      intro y Ly yR ry
      have ryL : r ∣ y + L + 1 := by
        rw [show y + L + 1 = y + 1 + L by omega]
        exact Nat.dvd_add ry rL
      obtain ⟨A1, J0, -⟩ := active (y + L) (by omega) (by omega) ryL
      obtain ⟨-, -, nL⟩ := active y (by omega) (by omega) ry
      have nLL : ¬L ∣ y + L := fun c => nL ((Nat.dvd_add_left dvd_rfl).1 c)
      have lv : U y = U R := levelR y (by omega) (by omega) ry
      have lv' : U (y + L) = U R := levelR (y + L) (by omega) (by omega) ryL
      by_cases q : L ∣ R - j
      swap
      · -- the lower representative `R - j - L`
        have bjL : b (j + L) = b j := H.rep j j0 (by omega) fun _ c =>
          absurd (Nat.le_of_dvd j0 c) (by omega)
        have nq : ¬L ∣ R - j - L := fun c => q (by
          have := Nat.dvd_add c (dvd_refl L)
          rwa [show R - j - L + L = R - j by omega] at this)
        have nj : ¬L ∣ j + L := fun c => absurd
          (Nat.le_of_dvd j0 ((Nat.dvd_add_left dvd_rfl).1 c)) (by omega)
        have ajL : a (j + L) = 0 := by
          have := H.disjoint (j + L) (by omega) (by omega)
            (Or.inl (by rwa [← Nat.sub_sub])) (Or.inl nj)
          exact (mul_eq_zero.1 this).resolve_right (bjL.symm ▸ bj)
        have lower : U (R - j - L) = U (R - j) := by
          have := per (R - j - L) (by omega) (by omega)
          rw [show R - j - L + L = R - j by omega] at this
          exact this.symm
        have e := mixed (R - j - L) (y + L) (y - j) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (Or.inl nq) (Or.inl nLL)
        simp only [show R - (R - j - L) = j + L by omega, ajL, J0, A1, bjL, zero_mul, zero_add,
          add_zero] at e
        have lvz : U (y - j) = U R := by
          have ry' : r ∣ y - j + 1 := by
            have := Nat.dvd_sub ry rj
            rwa [show y + 1 - j = y - j + 1 by omega] at this
          exact levelR (y - j) (by omega) (by omega) ry'
        have e0 := E y Ly (by omega) ry
        rw [lower, lvz] at e
        have : b j * (W (y + L) - W y) = 0 := by linear_combination e - e0
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left bj)
      · -- `j = q₀`: use `R - L`
        have bL : b L = -b j := by
          have sk := H.skew L L0 (by omega)
          have up : ∀ k, j + L * k < R → b (j + L * k) = b j := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              intro lt
              rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at lt ⊢
              rw [H.rep (j + L * k) (by omega) lt fun _ c => by
                have := (Nat.dvd_add_left (dvd_mul_right L k)).1 c
                exact absurd (Nat.le_of_dvd j0 this) (by omega), ih (by omega)]
          obtain ⟨k, hk⟩ := q
          have k1 : 1 ≤ k := by
            rcases k with _ | k
            · omega
            · omega
          have e : j + L * (k - 1) = R - L := by
            rw [Nat.mul_sub, Nat.mul_one]
            have : L ≤ L * k := Nat.le_mul_of_pos_right L k1
            omega
          have := up (k - 1) (by omega)
          rw [e, sk] at this
          rw [← this, neg_neg]
        have nRL : ¬L ∣ R - L := fun c => by
          have d : L ∣ R - j - (R - L) := Nat.dvd_sub q c
          rw [show R - j - (R - L) = L - j by omega] at d
          exact absurd (Nat.le_of_dvd (by omega) d) (by omega)
        have lvR : U (R - L) = U R := by
          have := per (R - L) (by omega) (by omega)
          rw [show R - L + L = R by omega] at this
          exact this.symm
        have e := mixed (R - L) (y + L) y (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (Or.inl nRL) (Or.inl nLL)
        simp only [show R - (R - L) = L by omega, J0, A1, bL, zero_mul, add_zero] at e
        rw [lv, lv', lvR, sub_self, mul_zero, mul_zero, zero_add, zero_add] at e
        exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (neg_ne_zero.2 bj))
    -- sum the displayed equation over the class in `(L + j, 2 L + j]`
    set cls : ℕ → Finset ℕ := fun c => (Ioc c (c + L)).filter fun y => r ∣ y + 1 with hcls
    have split : ∀ (g : ℕ → K) (p q s : ℕ), p ≤ q → q ≤ s →
        ∑ y ∈ (Ioc p s).filter (fun y => r ∣ y + 1), g y
          = ∑ y ∈ (Ioc p q).filter (fun y => r ∣ y + 1), g y
            + ∑ y ∈ (Ioc q s).filter (fun y => r ∣ y + 1), g y := by
      intro g p q s pq qs
      rw [← Ioc_union_Ioc_eq_Ioc pq qs, filter_union, sum_union]
      exact disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
    have shift : ∀ (g : ℕ → K) (p q d : ℕ), r ∣ d →
        ∑ y ∈ (Ioc (p + d) (q + d)).filter (fun y => r ∣ y + 1), g y
          = ∑ y ∈ (Ioc p q).filter (fun y => r ∣ y + 1), g (y + d) := by
      intro g p q d rd
      have e : (Ioc (p + d) (q + d)).filter (fun y => r ∣ y + 1)
          = ((Ioc p q).filter fun y => r ∣ y + 1).map (addRightEmbedding d) := by
        ext y
        simp only [mem_filter, mem_Ioc, mem_map, addRightEmbedding_apply]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨y - d, ⟨by omega, ?_⟩, by omega⟩
          have := Nat.dvd_sub h3 rd
          rwa [show y + 1 - d = y - d + 1 by omega] at this
        · rintro ⟨x, ⟨h1, h3⟩, rfl⟩
          refine ⟨by omega, ?_⟩
          rw [show x + d + 1 = x + 1 + d by omega]
          exact Nat.dvd_add h3 rd
      rw [e, sum_map]
      rfl
    have zero : ∑ y ∈ cls (L + j), (W y - W (y - j)) = 0 := by
      have e1 : ∑ y ∈ cls (L + j), W (y - j) = ∑ y ∈ cls L, W y := by
        simp only [hcls]
        rw [show L + j + L = (L + L) + j by omega, shift _ L (L + L) j rj]
        exact sum_congr rfl fun y _ => by rw [Nat.add_sub_cancel]
      have e2 : ∑ y ∈ cls (L + j), W y - ∑ y ∈ cls L, W y
          = ∑ y ∈ (Ioc (L + L) (L + j + L)).filter (fun y => r ∣ y + 1), W y
            - ∑ y ∈ (Ioc L (L + j)).filter (fun y => r ∣ y + 1), W y := by
        simp only [hcls]
        have s1 := split W L (L + j) (L + j + L) (by omega) (by omega)
        have s2 := split W L (L + L) (L + j + L) (by omega) (by omega)
        linear_combination s2 - s1
      have e3 : ∑ y ∈ (Ioc (L + L) (L + j + L)).filter (fun y => r ∣ y + 1), W y
          = ∑ y ∈ (Ioc L (L + j)).filter (fun y => r ∣ y + 1), W y := by
        rw [shift W L (L + j) L rL]
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨iy, ry⟩ := mem_filter.1 hy
        have := mem_Ioc.1 iy
        exact step y (by omega) (by omega) ry
      rw [sum_sub_distrib, e1, e2, e3, sub_self]
    have nonempty : (cls (L + j)).card ≠ 0 := by
      refine card_ne_zero.2 ?_
      have m := Nat.mod_lt (L + j + 1) r0
      refine ⟨L + j + r - (L + j + 1) % r, mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, ?_⟩⟩
      rw [show L + j + r - (L + j + 1) % r + 1 = r + (L + j + 1 - (L + j + 1) % r) by
        have := Nat.mod_le (L + j + 1) r
        omega]
      exact Nat.dvd_add dvd_rfl (Nat.dvd_sub_mod _)
    have total : ∑ y ∈ cls (L + j), (a 1 * (U (R - j) - U R) + b j * (W y - W (y - j))) = 0 := by
      refine sum_eq_zero fun y hy => ?_
      obtain ⟨iy, ry⟩ := mem_filter.1 hy
      have := mem_Ioc.1 iy
      exact E y (by omega) (by omega) ry
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, zero, mul_zero, add_zero, sum_const,
      nsmul_eq_mul] at total
    have := (mul_eq_zero.1 total).resolve_left a1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 nonempty))
  -- every level of the last period
  have top : ∀ d j, j + d = L → U (R - j) = U R := by
    intro d
    induction d with
    | zero =>
      intro j jd
      have := per (R - L) (by omega) (by omega)
      rw [show R - L + L = R by omega] at this
      rw [show j = L by omega, ← this]
    | succ d ih =>
      intro j jd
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · rw [Nat.sub_zero]
      by_cases bj : b j = 0
      swap
      · exact joint j j0 (by omega) bj
      have npj : ¬L ∣ R - j ∨ R - L < R - j := Or.inr (by omega)
      by_cases aj : a j = 0
      swap
      · exact against (R - j) (by omega) (by omega) npj
          (by rwa [show R - (R - j) = j by omega]) (by rwa [show R - (R - j) = j by omega])
      -- the step at `R - 1`
      have e := mixed (R - j) (R - 1) (R - (j + 1)) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) npj (Or.inr (by omega))
      simp only [show R - (R - j) = j by omega, show R - (R - 1) = 1 by omega, aj, bj, b1,
        zero_mul, zero_add, add_zero] at e
      rw [sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left a1), ih (j + 1) (by omega)]
  exact constant_of_top L0 (by omega) per fun j jL => top (L - j) j (by omega)

omit [CharZero K] in
/-- **The high protected choice without the joint term.**  `J` vanishes on the high protected
arguments: if the shifts `R - y` of the active high
protected `y` generate `ℤ / L`, then `U` is constant on `[1, R]`. -/
theorem high_choice_alone {L R : ℕ} (L0 : 0 < L) (large : 3 * L + 1 ≤ R) {A J U W : ℕ → K}
    (mixed : MixedShort L R A J U W)
    (absent : ∀ y, 0 < y → y ≤ R → (¬L ∣ y ∨ R - L < y) → L < y → J y = 0)
    (per : ∀ y, 0 < y → y + L ≤ R → U (y + L) = U y)
    (generate : AddSubgroup.closure {d : ZMod L | ∃ y, L < y ∧ y < R ∧ (¬L ∣ y ∨ R - L < y) ∧
      A y ≠ 0 ∧ d = ((R - y : ℕ) : ZMod L)} = ⊤) :
    ∀ y, 0 < y → y ≤ R → U y = U R := by
  have : NeZero L := ⟨by omega⟩
  -- the levels as a function on `ℤ / L`
  set V : ZMod L → K := fun c => U (R - c.val) with hV
  have value : ∀ y, 0 < y → y ≤ R → U y = V ((R - y : ℕ) : ZMod L) := by
    intro y y0 yR
    have lt := Nat.mod_lt (R - y) L0
    have e : y + L * ((R - y) / L) = R - (R - y) % L := by
      have := Nat.mod_add_div (R - y) L
      omega
    simp only [hV, ZMod.val_natCast]
    rw [← e, same_class per _ y y0 (by omega)]
  have against : ∀ y, L < y → y < R → (¬L ∣ y ∨ R - L < y) → A y ≠ 0 → U y = U R := by
    intro y Ly yR py Ay
    have e := mixed R y y (by omega) le_rfl Ly yR.le (by omega) yR rfl
      (Or.inr (by omega)) py
    rw [absent y (by omega) yR.le py Ly] at e
    simp only [sub_self, mul_zero, add_zero, zero_mul, zero_add] at e
    exact (sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left Ay)).symm
  -- a nonreference level is preserved by each generator
  have keep : ∀ d ∈ {d : ZMod L | ∃ y, L < y ∧ y < R ∧ (¬L ∣ y ∨ R - L < y) ∧
      A y ≠ 0 ∧ d = ((R - y : ℕ) : ZMod L)}, ∀ c, V c ≠ U R → V (c + d) = V c := by
    rintro d ⟨y, Ly, yR, py, Ay, rfl⟩ c nc
    have j0 : 0 < c.val := by
      refine Nat.pos_of_ne_zero fun h => nc ?_
      simp only [hV, h, Nat.sub_zero]
    have jL : c.val < L := ZMod.val_lt c
    set x := R - c.val with hx
    have px : ¬L ∣ x ∨ R - L < x := Or.inr (by omega)
    have Ux : U x = V c := rfl
    have Ax : A x = 0 := by
      by_contra ne
      exact nc (Ux ▸ against x (by omega) (by omega) px ne)
    have e := mixed x y (y - c.val) (by omega) (by omega) Ly yR.le (by omega) (by omega)
      (by omega) px py
    rw [absent x (by omega) (by omega) px (by omega), absent y (by omega) yR.le py Ly, Ax] at e
    simp only [zero_mul, zero_add, add_zero] at e
    have eq := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left Ay)
    rw [← Ux, eq, value (y - c.val) (by omega) (by omega)]
    congr 1
    rw [show R - (y - c.val) = (R - y) + c.val by omega, Nat.cast_add, ZMod.natCast_zmod_val,
      add_comm]
  have zero : V 0 = U R := by simp [hV]
  have all : ∀ c, V c = U R := by
    intro c
    by_contra nc
    have inv : ∀ d ∈ AddSubgroup.closure {d : ZMod L | ∃ y, L < y ∧ y < R ∧
        (¬L ∣ y ∨ R - L < y) ∧ A y ≠ 0 ∧ d = ((R - y : ℕ) : ZMod L)},
        ∀ c, V c ≠ U R → V (c + d) = V c := by
      intro d hd
      induction hd using AddSubgroup.closure_induction with
      | mem d hd => exact keep d hd
      | zero => intro c _; rw [add_zero]
      | add p q _ _ hp hq =>
        intro c nc
        rw [← add_assoc, hq (c + p) (by rw [hp c nc]; exact nc), hp c nc]
      | neg p _ hp =>
        intro c nc
        have mem : V (c + -p) ≠ U R := by
          intro h
          apply nc
          -- the orbit of `c` under `p` is finite
          have it : ∀ k : ℕ, V (c + -p + k • p) = U R → V (c + -p + (k + 1) • p) = U R := by
            intro k hk
            by_contra ne
            have back : ∀ n : ℕ, V (c + -p + (k + 1) • p + n • p)
                = V (c + -p + (k + 1) • p) := by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                rw [succ_nsmul p n, ← add_assoc,
                  hp (c + -p + (k + 1) • p + n • p) (by rw [ih]; exact ne), ih]
            have e := back (L - 1)
            have period : (k + 1) • p + (L - 1) • p = k • p := by
              rw [← add_nsmul, show k + 1 + (L - 1) = k + L by omega, add_nsmul,
                show L • p = 0 by
                  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul], add_zero]
            rw [add_assoc (c + -p), period, hk] at e
            exact ne e.symm
          have all : ∀ k : ℕ, V (c + -p + k • p) = U R := by
            intro k
            induction k with
            | zero => simpa using h
            | succ k ih => exact it k ih
          have := all 1
          rwa [one_nsmul, neg_add_cancel_right] at this
        have := hp (c + -p) mem
        rw [neg_add_cancel_right] at this
        exact this.symm
    have := inv (-c) (by rw [generate]; trivial) c nc
    rw [add_neg_cancel, zero] at this
    exact nc this.symm
  intro y y0 yR
  rw [value y y0 yR, all]

end SkewExistenceAyb.History
