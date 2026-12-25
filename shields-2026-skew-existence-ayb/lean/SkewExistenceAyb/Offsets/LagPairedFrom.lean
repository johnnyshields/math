/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagPaired
import SkewExistenceAyb.Layers.LateExtension

/-!
# `eq:paired-lag-error` and the identities of `Y'` at `H = t`

* `lag_error`: `eq:paired-lag-error` from `eq:late-residual` at `H = t`, on the data of
  `lem:late-extension`, taking the literal zero.
* `pairedError_of_tests`: the three identities of `Y'` and the formula at the reflected position.
  The cap at `a < α` follows from the post rows and the exchange of exponents; the other two
  identities follow from the reduced test at `(x, n - p, n - q)` and the oddness of the cycles.
-/

namespace SkewExistenceAyb.Offsets

open Finset SkewExistenceAyb.Layers

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- **`eq:paired-lag-error`**: at `H = t`, on the zero probe, with `u = a + v < P` and `T^u_0 = 0`,
the list at an unsafe date `J` differs from its value at zero by `-a_x T^u_x / C_t`, where
`x = J - t`, `a_x = x^0_J` and `T^u_x = C^{t+u}_x`. -/
theorem lag_error (L : Late K) (hH : L.H = L.t) (probe : L.j₀ = 0)
    (hu : L.R + L.v < L.H + L.P) (zero : L.C (L.R + L.v) 0 = 0) {J : ℤ} (hJ : L.Unsafe J) :
    L.W J - L.W 0 = -(L.x 0 J * L.C (L.R + L.v) (J - L.H)) / L.C 0 L.t := by
  obtain ⟨b0, l0, bl, lP, P0, Pp, p0, tP, jP, jl⟩ := L.facts
  have haR := L.haR
  have heb := L.heb
  have hv := L.hv
  have hRe := L.hRe
  have Ct : L.C 0 L.t = -L.β := by
    rcases L.probe with ⟨-, -, -, -, neg⟩ | ⟨c, -, -⟩
    · have := L.ht
      have := jl
      refine neg L.t (by exact_mod_cast L.ht) ?_ (by rw [hH, sub_self]; exact dvd_zero _)
      have := hJ.pos
      have := hJ.lt
      have hm : 0 < L.m := by have := L.hQm; omega
      omega
    · have := L.ht
      omega
  have res := L.residual J hJ 0 (by rw [probe, Nat.cast_zero, sub_zero]; exact dvd_zero _)
    le_rfl (by have := hJ.lt; omega)
  have only : ∑ w ∈ range L.R, L.x w J *
      (L.C (L.R + L.v - w) 0 - L.C (L.R + L.v - w) (0 + J - L.H + w))
      = L.x 0 J * -L.C (L.R + L.v) (J - L.H) := by
    have R0 : 0 < L.R := by omega
    rw [sum_eq_single_of_mem 0 (mem_range.2 R0)]
    · rw [Nat.sub_zero, zero, zero_sub, Nat.cast_zero, add_zero, zero_add]
    intro w hw w0
    rw [mem_range] at hw
    by_cases z : L.x w J = 0
    · rw [z, zero_mul]
    obtain ⟨-, Pw, -⟩ := L.x_supp w hw J z
    have wP : L.P ≤ w := Nat.le_of_dvd (Nat.pos_of_ne_zero w0) Pw
    -- the carrier cost is below the lag
    have vanish : ∀ y, L.C (L.R + L.v - w) y = 0 := by
      intro y
      by_contra c
      have lz := L.C_early _ (by omega) y c
      apply L.hbu
      have h1 : L.l ∣ w := L.hlP.trans Pw
      have h2 : (L.l : ℤ) ∣ (L.R : ℤ) + L.v - w := by
        have := Int.natCast_dvd_natCast.2 lz
        rwa [Nat.cast_sub (by omega), Nat.cast_add] at this
      have h3 : (L.l : ℤ) ∣ (L.R : ℤ) + L.v - L.H := by
        have e := dvd_sub (dvd_add h2 (Int.natCast_dvd_natCast.2 h1))
          (Int.natCast_dvd_natCast.2 L.hlH)
        rwa [sub_add_cancel] at e
      exact dvd_trans (Int.natCast_dvd_natCast.2 L.hbl) h3
    rw [vanish, vanish, sub_self, mul_zero]
  rw [only] at res
  have β0 := L.hβ
  rw [Ct, div_neg, neg_div, neg_neg, eq_div_iff β0]
  linear_combination res

omit [CharZero K] in
/-- **The data of the `H = t` replacement.**  `test` is the equation at `2n + α` on
`(x, n - p, n - q)` with `p + q = x - α`: the leading term `a_x (T_p + T_q)`, and from `α = a` on
the term of the list of grade `α - a`.  `post` says that the rows `t < i < t + b` of `Y'`
vanish, `lagError` is `eq:paired-lag-error`, and `inactive` is `eq:reflected-landing`. -/
theorem pairedError_of_tests {b n t s : ℕ} {a : ℤ} {c : K} {g lead : ℤ → K}
    {Y : ℤ → ℤ → K} {W F : ℕ → ℤ → K} (bn : b ∣ n) (bt : b ∣ t) (sb : s < b)
    (lead_odd : ∀ x, lead (n - t - x) = -lead x)
    (active : ∀ x, lead x ≠ 0 → (b : ℤ) ∣ x ∧ (s : ℤ) < x)
    (at_zero : ∀ v ≤ s, W v 0 = F v 0)
    (grade_zero : ∀ z, Admitted b n a z → W 0 z = F 0 z)
    (nonpositive : ∀ v ≤ s, a + v ≤ 0 → ∀ z, Admitted b n a z → W v z = F v z)
    (skewY : ∀ x y, Y x y = -Y y x)
    (post : ∀ α ≤ s, ∀ x y : ℤ, x + y = (n : ℤ) + t + α → (t : ℤ) < x → x < t + b →
      Y x y = 0)
    (periodic : ∀ v x, F v (x + b) = F v x)
    (odd : ∀ v x, F v x = -F v (-a - v - x))
    (whole : ∀ v ≤ s, ∀ z, Admitted b n a z → z ≠ 0 → lead (n - t - z - a - v) = 0 →
      W v z = F v z)
    (skewW : ∀ v ≤ s, ∀ z, lead (n - t - z - a - v) ≠ 0 → W v z = -W v (n - a - v - z))
    (lagError : ∀ v ≤ s, 0 < v → 0 < a + v → ∀ x, lead x ≠ 0 →
      W v (t + x) - W v 0 = -(lead x * Y (n - x) (x + t + (a + v).toNat)) / c)
    (test : ∀ α ≤ s, ∀ x, lead x ≠ 0 → ∀ p q, Admitted b n a p → Admitted b n a q →
      p + q = x - α → ((α : ℤ) ≤ a ∨ p ≠ 0 ∧ q ≠ 0) →
      lead x * (Y (n - p) (p + t + α) + Y (n - q) (q + t + α))
        = if a ≤ α then g x * (F ((α : ℤ) - a).toNat p + F ((α : ℤ) - a).toNat q) else 0) :
    PairedError b n t s a c lead Y W F := by
  have bn' : (b : ℤ) ∣ n := Int.natCast_dvd_natCast.2 bn
  have bt' : (b : ℤ) ∣ t := Int.natCast_dvd_natCast.2 bt
  have congr : ∀ v (x y : ℤ), (b : ℤ) ∣ y - x → F v y = F v x := by
    intro v x y ⟨m, hm⟩
    have per : Function.Periodic (F v) (b : ℤ) := periodic v
    rw [show y = x + m * b by rw [mul_comm]; omega]
    exact per.int_mul m x
  -- the reduced test: the term of the lists is zero
  have sum : ∀ α ≤ s, ∀ x, lead x ≠ 0 → ∀ p q, Admitted b n a p → Admitted b n a q →
      p + q = x - α → ((α : ℤ) ≤ a ∨ p ≠ 0 ∧ q ≠ 0) →
      Y (n - p) (p + t + α) + Y (n - q) (q + t + α) = 0 := by
    intro α αs x ln p q ap aq e side
    have h := test α αs x ln p q ap aq e side
    have z : (if a ≤ α then g x * (F ((α : ℤ) - a).toNat p + F ((α : ℤ) - a).toNat q)
        else 0) = 0 := by
      split_ifs with aα
      swap
      · rfl
      have cast : ((((α : ℤ) - a).toNat : ℕ) : ℤ) = α - a := Int.toNat_of_nonneg (by omega)
      have mate : F ((α : ℤ) - a).toNat q = -F ((α : ℤ) - a).toNat p := by
        rw [odd _ q, cast]
        congr 1
        refine congr _ _ _ ?_
        rw [show -a - ((α : ℤ) - a) - q - p = -x by linear_combination -e]
        exact dvd_neg.2 (active x ln).1
      rw [mate, add_neg_cancel, mul_zero]
    rw [z] at h
    exact (mul_eq_zero.1 h).resolve_left ln
  refine
    { lead_odd := lead_odd, active := active, at_zero := at_zero, grade_zero := grade_zero
      nonpositive := nonpositive
      error := fun v vs v0 av z az z0 => ?_
      pair := fun α αs x ln p q ap aq p0 q0 e => sum α αs x ln p q ap aq e (Or.inr ⟨p0, q0⟩)
      low := fun α αs αa x ln ax x0 => ?_
      high := fun α αs aα x ln ax x0 => ?_ }
  · set x : ℤ := n - t - z - a - v with hx
    by_cases ln : lead x = 0
    · rw [whole v vs z az z0 ln, sub_self, ln, zero_mul, zero_div]
    have xb := (active x ln).1
    have Wz : W v z = -W v (t + x) := by
      rw [skewW v vs z ln]
      congr 2
      omega
    have Fz : F v z = -W v 0 := by
      rw [odd v z, at_zero v vs]
      congr 1
      refine congr _ _ _ ?_
      rw [show -a - (v : ℤ) - z - 0 = t + x - n by omega]
      exact dvd_sub (dvd_add bt' xb) bn'
    rw [Wz, Fz, show -W v (t + x) - -W v 0 = -(W v (t + x) - W v 0) by ring,
      lagError v vs v0 av x ln, neg_div, neg_neg]
  · have zz : Admitted b n a 0 := by
      have := ax.2.1
      have := (active x ln).2
      have n0 : (0 : ℤ) < n := by
        rcases ax.1 with c' | c'
        · have := le_max_right a 0; omega
        · exact absurd c' x0
      exact ⟨Or.inr rfl, n0, Or.inr rfl⟩
    exact sum α αs x ln 0 (x - α) zz ax (by ring) (Or.inl αa)
  · have α0 : 0 < α := Nat.pos_of_ne_zero fun c' => by
      subst c'
      rw [Nat.cast_zero, sub_zero] at ax x0
      rcases ax.2.2 with off | zero
      · exact off (active x ln).1
      · exact x0 zero
    constructor
    · rw [skewY, post α αs (0 + t + α) (n - 0) (by ring) (by omega) (by omega), neg_zero]
    · rw [skewY (n - (x - α)), neg_inj]
      congr 1 <;> ring

/-! ## Instances -/

/-- The hypotheses of `lag_error` hold at an active unsafe date. -/
theorem lag_error_witness :
    ∃ (L : Late ℚ) (J : ℤ), L.H = L.t ∧ L.j₀ = 0 ∧ L.R + L.v < L.H + L.P ∧
      L.C (L.R + L.v) 0 = 0 ∧ L.Unsafe J ∧ L.x 0 J ≠ 0 :=
  ⟨LateWitness.late, _, rfl, rfl, by decide, by decide +kernel,
    ⟨by decide, by decide, by decide⟩, LateWitness.late.x_least⟩

private def wg (i : ℤ) : ℚ :=
  if i = 8 then 1 else if i = 16 then 1 else if i = 14 then -1 else if i = 6 then -1 else 0

private def wlead (x : ℤ) : ℚ := if x = 8 then 1 else if x = 16 then -1 else 0

private def wY (x y : ℤ) : ℚ := if x + y = 58 then wg (40 - x) else 0

private def wW (v : ℕ) (z : ℤ) : ℚ :=
  if v = 1 then
    (if z = 14 then 1 else if z = 24 then -1 else if z = 6 then -1 else if z = 32 then 1 else 0)
  else 0

/-- **Non-vacuity of `pairedError_of_tests`**: `b = 8`, `n = 40`, `t = 16`, `s = 3`, `a = 1`,
with skew `Y'` and list, and a list differing from its cycle at position `14`. -/
theorem pairedError_of_tests_witness :
    ∃ (lead : ℤ → ℚ) (Y : ℤ → ℤ → ℚ) (W F : ℕ → ℤ → ℚ),
      PairedError 8 40 16 3 1 1 lead Y W F ∧ Admitted 8 40 1 14 ∧ W 1 14 ≠ F 1 14 := by
  refine ⟨wlead, wY, wW, fun _ _ => 0, ?_,
    ⟨Or.inl (by norm_num), by norm_num, Or.inl (by norm_num)⟩, by norm_num [wW]⟩
  have supp : ∀ {x : ℤ}, wlead x ≠ 0 → x = 8 ∨ x = 16 := by
    intro x c
    unfold wlead at c
    split_ifs at c with h1 h2
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd rfl c
  have wT : ∀ (α : ℕ) (i : ℤ),
      wY (((40 : ℕ) : ℤ) - i) (i + ((16 : ℕ) : ℤ) + α) = if α = 2 then wg i else 0 := by
    intro α i
    unfold wY
    by_cases c : α = 2
    · rw [ite_eq_left c, ite_eq_left (by omega), show (40 : ℤ) - (((40 : ℕ) : ℤ) - i) = i by
        push_cast; ring]
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  have skew : ∀ x y, wY x y = -wY y x := by
    intro x y
    unfold wY
    by_cases c : x + y = 58
    swap
    · rw [ite_eq_right c, ite_eq_right (by omega), neg_zero]
    rw [ite_eq_left c, ite_eq_left (by omega), show (40 : ℤ) - y = 22 - (40 - x) by omega]
    generalize (40 : ℤ) - x = i
    unfold wg
    split_ifs <;> first | omega | norm_num
  refine pairedError_of_tests (g := 0) (by norm_num) (by norm_num) (by norm_num)
    (fun x => ?_) (fun x c => ?_) (fun v _ => ?_) (fun z _ => by simp [wW])
    (fun v _ c => by omega) skew (fun α _ x y e x1 x2 => ?_) (fun _ _ => rfl)
    (fun _ _ => by simp) (fun v _ z az z0 ln => ?_) (fun v _ z _ => ?_)
    (fun v _ _ _ x ln => ?_) (fun α _ x ln p q ap aq e side => ?_)
  · unfold wlead
    push_cast
    split_ifs <;> first | omega | norm_num
  · rcases supp c with rfl | rfl <;> norm_num
  · unfold wW
    split_ifs <;> first | omega | rfl
  · unfold wY
    split_ifs with c
    swap
    · rfl
    unfold wg
    push_cast at e x1 x2
    split_ifs <;> first | omega | rfl
  · unfold wW
    split_ifs with c1 c2 c3 c4 c5 <;> try rfl
    all_goals exfalso
    · subst c1 c2
      norm_num [wlead] at ln
    · rcases az.2.2 with h | h
      · exact h (by rw [c3]; norm_num)
      · exact z0 h
    · subst c1 c4
      norm_num [wlead] at ln
    · rcases az.2.2 with h | h
      · exact h (by rw [c5]; norm_num)
      · exact z0 h
  · unfold wW
    by_cases c : v = 1
    swap
    · rw [ite_eq_right c, ite_eq_right c, neg_zero]
    subst c
    push_cast
    split_ifs <;> first | omega | norm_num
  · rw [show x + ((16 : ℕ) : ℤ) + ((1 + (v : ℤ)).toNat : ℕ)
        = x + ((16 : ℕ) : ℤ) + ((1 + v : ℕ) : ℤ) by push_cast; omega, wT, div_one]
    unfold wW
    by_cases c : v = 1
    · subst c
      rcases supp ln with rfl | rfl <;> norm_num [wlead, wg]
    · rw [ite_eq_right c, ite_eq_right c, ite_eq_right (by omega), sub_zero, mul_zero, neg_zero]
  · rw [Pi.zero_apply, zero_mul, ite_self, wT, wT]
    split_ifs with c
    swap
    · rw [add_zero, mul_zero]
    have hx := supp ln
    have side' : p ≠ 0 ∧ q ≠ 0 := by
      rcases side with h | h
      · omega
      · exact h
    have pos : ∀ u : ℤ, Admitted 8 40 1 u → u ≠ 0 → 0 < u ∧ u ≠ 8 := by
      intro u au u0
      constructor
      · rcases au.1 with h | h
        · simp only [max_eq_left (show (0 : ℤ) ≤ 1 by norm_num)] at h; omega
        · exact absurd h u0
      · intro e'
        rcases au.2.2 with h | h
        · exact h (by rw [e']; norm_num)
        · exact u0 h
    obtain ⟨p1, pb⟩ := pos p ap side'.1
    obtain ⟨q1, qb⟩ := pos q aq side'.2
    have zero : ∀ i : ℤ, i ≠ 8 → i ≠ 16 → i ≠ 14 → i ≠ 6 → wg i = 0 := by
      intro i h1 h2 h3 h4
      simp only [wg, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    by_cases p6 : p = 6
    · omega
    by_cases q6 : q = 6
    · omega
    rw [zero p pb (by omega) (by omega) p6, zero q qb (by omega) (by omega) q6, add_zero,
      mul_zero]

end SkewExistenceAyb.Offsets
