/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ReverseEnd.Induction

/-!
# The identity and the two lifts from the two readings

Formalizes, from `shields-2026-skew-existence-ayb.tex`, `subsec:reverse-clock`, the second list
`Z^r_i = X'_{N-i,i-δ+r}` as the list of the turned pair, its reflection, the coefficient identity
on unexcluded positions from `eq:polarized`, and the two lifts of the leading list from its
diagonal.

The list at grade zero is continued by the profile `f` off the board: `ReverseData.z0` asks for
`Z^0 = f` at every integer position, and no list supported on the board satisfies it with
`f ≠ 0`.
-/

namespace SkewExistenceAyb.ReverseEnd

open SkewGluing SkewRestorationClock.Words Finset SkewExistenceAyb.Top
open SkewExistenceAyb.AfterChange
open PowerSeries (coeff X)

variable {F G : Diagram} {N : ℕ}

/-- `Z^t_a = Y'_{N-a,a-δ+t}` on the board, where `Y` is the matrix of the turned pair; off the
board the profile at grade zero and zero at the other grades. -/
noncomputable def zList (h : Coequal F G N) (φ : PowerSeries HField) (δ : ℤ) (f : ℤ → HField)
    (t : ℕ) (a : ℤ) : HField :=
  if 0 ≤ a ∧ a ≤ N ∧ 0 ≤ a - δ + t ∧ a - δ + t ≤ N then
    substXY φ (ent h.turn.xM) (N - a).toNat (a - δ + t).toNat
  else if t = 0 then f a else 0

/-- The inputs of `subsec:reverse-clock` on the two readings of one mate.  `older_grid` says that
the entries of the second reading below total `N - δ` have both exponents on `P`, as for the gcd
of `subsec:pre-change`, `private_` is the profile on private sites, and `lifts` gives the two
equal nonzero lifts of the leading diagonal:
`v` and `v + P`, or `0` and a proper lift `P`. -/
structure WordInputs (h : Coequal F G N) (v : ℕ) (φ : PowerSeries HField) (δ d P H : ℤ)
    (R : ℕ) (f : ℤ → HField) : Prop where
  active : ActiveFirst h v
  zero : PowerSeries.constantCoeff φ = 0
  one : coeff 1 φ = 1
  horizon : R < v
  d_pos : 0 < d
  P_pos : 0 < P
  d_dvd_P : d ∣ P
  d_dvd_N : d ∣ (N : ℤ)
  d_dvd_H : d ∣ H
  d_dvd_v : d ∣ (v : ℤ)
  grid : ∀ i ≤ N, h.diagK i ≠ 0 → d ∣ (i : ℤ)
  δ_nonneg : 0 ≤ δ
  δ_lt : δ < d
  f_periodic : ∀ a b : ℤ, d ∣ a - b → f a = f b
  f_odd : ∀ a, f (δ - a) = -f a
  f_blank : ∀ a, 0 ≤ a → a ≤ δ → f a = 0
  f_least : ∀ s : ℤ, (∀ a, f (a + s) = f a) → d ∣ s
  private_ : ∀ a : ℤ, δ ≤ a → a ≤ N → (¬d ∣ a ∨ 0 < δ) →
    substXY φ (ent h.turn.xM) (N - a).toNat (a - δ).toNat = f a
  P_dvd : P ∣ (N : ℤ) - H
  older_grid : ∀ a ≤ N, ∀ b ≤ N, (a : ℤ) + b + δ < N → substXY φ (ent h.turn.xM) a b ≠ 0 →
    P ∣ (a : ℤ) ∧ P ∣ (b : ℤ)
  period : ∀ r : ℕ, 0 < r → r ≤ R → ∀ a, 0 ≤ a → a + P ≤ N - r →
    (P ∣ H + r → ¬P ∣ a - H) → xList h φ r (a + P) = xList h φ r a
  lifts : (¬P ∣ v - H ∧
      (v + 2 * P + 2 * R ≤ N ∨ 2 * P + 2 * R ≤ N ∧ 2 * v + P + R ≤ N + 1) ∧
      ∃ w : ℕ, (w : ℤ) = v + P ∧
      h.diagK w = h.diagK v) ∨
    (¬P ∣ -H ∧ 2 * P + 2 * R ≤ N ∧ ∃ w : ℕ, (w : ℤ) = P ∧ h.diagK w ≠ 0)

namespace WordInputs

variable {h : Coequal F G N} {v : ℕ} {φ : PowerSeries HField} {δ d P H : ℤ} {R : ℕ}
  {f : ℤ → HField}

/-- **An older entry sits on an excluded position**: row zero of the second reading vanishes,
so the other exponent is a positive multiple of `P`. -/
theorem older (I : WordInputs h v φ δ d P H R f) (a : ℕ) (ha : a ≤ N) (b : ℕ) (hb : b ≤ N)
    (hlt : (a : ℤ) + b + δ < N) (hne : substXY φ (ent h.turn.xM) a b ≠ 0) :
    Excluded P H ((N : ℤ) - a) := by
  obtain ⟨pa, pb⟩ := I.older_grid a ha b hb hlt hne
  have b0 : b ≠ 0 := by
    rintro rfl
    refine hne ?_
    rw [subst_skew h.turn φ, neg_eq_zero]
    unfold substXY
    rw [sum_range_one]
    refine sum_eq_zero fun j _ => ?_
    refine mul_eq_zero_of_right _ ?_
    by_cases hj : j < N + 1
    · rw [ent_of_lt _ (Nat.succ_pos N) hj]
      exact h.turn.xM_zero_row _
    · unfold ent
      rw [dite_eq_right (by omega)]
  have := Int.le_of_dvd (by omega) pb
  have := I.δ_nonneg
  refine ⟨?_, by omega⟩
  rw [show (N : ℤ) - a - H = N - H - a by ring]
  exact I.P_dvd.sub pa

/-- The leading list is the negated diagonal. -/
theorem list_zero (I : WordInputs h v φ δ d P H R f) {w : ℕ} (hw : w ≤ N) :
    xList h φ 0 (w : ℤ) = -h.diagK w := by
  rw [xList, ite_eq_left (by omega), Nat.cast_zero, add_zero, Int.toNat_natCast,
    show ((N : ℤ) - w).toNat = N - w by omega,
    substXY_diag I.zero I.one (M := ent h.xM) (m := N)
      (fun a b hab => (Coequal.Lower.vanishesBelow I.active.lower) a b (by omega) (by omega) hab)
      (by omega), h.ent_skew]
  rfl

/-- **The two lifts** of the leading list. -/
theorem test (I : WordInputs h v φ δ d P H R f) :
    ∃ i0 : ℤ, 0 ≤ i0 ∧ d ∣ i0 ∧ ¬P ∣ i0 - H ∧
      (i0 + 2 * P + 2 * R ≤ N ∨ 2 * P + 2 * R ≤ N ∧ 2 * i0 + P + R ≤ N + 1) ∧
      xList h φ 0 (i0 + P) ≠ 0 ∧
      (xList h φ 0 i0 = xList h φ 0 (i0 + P) ∨ (i0 = 0 ∧ xList h φ 0 0 = 0)) := by
  have hP := I.P_pos
  rcases I.lifts with ⟨hx, room, w, hw, hk⟩ | ⟨hx, room, w, hw, hk⟩
  · have e1 := I.list_zero (w := w) (by omega)
    have e0 := I.list_zero (w := v) (by omega)
    rw [hw, hk] at e1
    refine ⟨v, by omega, I.d_dvd_v, hx, room, ?_, Or.inl (e0.trans e1.symm)⟩
    rw [e1]
    exact neg_ne_zero.2 I.active.active
  · have e1 := I.list_zero (w := w) (by omega)
    have e0 := I.list_zero (w := 0) (Nat.zero_le _)
    rw [hw] at e1
    have k0 : h.diagK 0 = 0 := I.active.first 0 I.active.pos
    rw [k0, neg_zero, Nat.cast_zero] at e0
    refine ⟨0, le_rfl, dvd_zero d, by rwa [zero_sub], Or.inl (by omega), ?_, Or.inr ⟨rfl, e0⟩⟩
    rw [zero_add, e1]
    exact neg_ne_zero.2 hk

/-- **The reflection of the second list.** -/
theorem zList_skew (I : WordInputs h v φ δ d P H R f) (u : ℕ) (a : ℤ) :
    zList h φ δ f u a + zList h φ δ f u (N + δ - u - a) = 0 := by
  unfold zList
  by_cases c : 0 ≤ a ∧ a ≤ N ∧ 0 ≤ a - δ + u ∧ a - δ + u ≤ N
  · rw [ite_eq_left c, ite_eq_left (by omega),
      show ((N : ℤ) - (N + δ - u - a)).toNat = (a - δ + u).toNat by omega,
      show (N + δ - u - a - δ + u : ℤ).toNat = ((N : ℤ) - a).toNat by
        rw [show (N : ℤ) + δ - u - a - δ + u = N - a by ring],
      subst_skew h.turn φ (a - δ + u).toNat, add_neg_cancel]
  · have c' : ¬(0 ≤ N + δ - u - a ∧ N + δ - u - a ≤ N ∧ 0 ≤ N + δ - u - a - δ + u
        ∧ N + δ - u - a - δ + u ≤ N) := by omega
    rw [ite_eq_right c, ite_eq_right c']
    split_ifs
    · subst u
      rw [Nat.cast_zero, sub_zero,
        I.f_periodic (N + δ - a) (δ - a) (by
          rw [show (N : ℤ) + δ - a - (δ - a) = N by ring]; exact I.d_dvd_N),
        I.f_odd, add_neg_cancel]
    · rw [add_zero]

/-- The second list at grade zero is the profile on private sites. -/
theorem zList_zero (I : WordInputs h v φ δ d P H R f) (a : ℤ) (ha : ¬d ∣ a ∨ 0 < δ) :
    zList h φ δ f 0 a = f a := by
  unfold zList
  by_cases c : 0 ≤ a ∧ a ≤ N ∧ 0 ≤ a - δ + (0 : ℕ) ∧ a - δ + (0 : ℕ) ≤ N
  · rw [ite_eq_left c, Nat.cast_zero, add_zero]
    exact I.private_ a (by omega) c.2.1 ha
  · rw [ite_eq_right c, ite_eq_left rfl]

/-- One convolution of `eq:polarized` at complementary exponents is the convolution in the grade
of the two lists. -/
theorem conv (I : WordInputs h v φ δ d P H R f) {r : ℕ} {i j k : ℤ}
    (hsum : i + j + k = N + δ - r) (hi : 0 ≤ i) (hiN : i ≤ N) (hj : 0 ≤ j) (hjN : j ≤ N)
    (hk : 0 ≤ k) (hkN : k ≤ N) (hx : ¬Excluded P H k) :
    ∑ p ∈ range (((N : ℤ) - j).toNat + 1),
        substXY φ (ent h.xM) ((N : ℤ) - i).toNat p
          * substXY φ (ent h.turn.xM) ((N : ℤ) - k).toNat (((N : ℤ) - j).toNat - p)
      = ∑ s ∈ range (r + 1), xList h φ s i * zList h φ δ f (r - s) k := by
  have hδ0 := I.δ_nonneg
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = N - i := ⟨((N : ℤ) - i).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = N - j := ⟨((N : ℤ) - j).toNat, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = N - k := ⟨((N : ℤ) - k).toNat, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = i := ⟨i.toNat, by omega⟩
  rw [show ((N : ℤ) - i).toNat = a by omega, show ((N : ℤ) - j).toNat = b by omega,
    show ((N : ℤ) - k).toNat = c by omega]
  set T : ℕ → HField := fun s => if m + s ≤ b then
    substXY φ (ent h.xM) a (m + s) * substXY φ (ent h.turn.xM) c (b - (m + s)) else 0 with hT
  have left : ∑ p ∈ range (b + 1),
      substXY φ (ent h.xM) a p * substXY φ (ent h.turn.xM) c (b - p)
        = ∑ s ∈ range (b + 1), T s := by
    set g : ℕ → HField := fun p => if p ≤ b then
      substXY φ (ent h.xM) a p * substXY φ (ent h.turn.xM) c (b - p) else 0 with hg
    have e1 : ∑ p ∈ range (b + 1),
        substXY φ (ent h.xM) a p * substXY φ (ent h.turn.xM) c (b - p)
          = ∑ p ∈ range (m + (b + 1)), g p := by
      rw [← sum_subset (range_subset_range.2 (show b + 1 ≤ m + (b + 1) by omega))
        (fun p _ hp => by
          rw [mem_range] at hp
          exact ite_eq_right (by omega))]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_range] at hp
      exact (ite_eq_left (by omega)).symm
    rw [e1, sum_range_add, sum_eq_zero (s := range m) fun p hp => ?_, zero_add]
    rw [mem_range] at hp
    simp only [hg]
    split_ifs
    · rw [substXY_eq_zero (φ := φ) (M := ent h.xM) (m := N) ?_ (by omega), zero_mul]
      intro x y hxy
      exact (Coequal.Lower.vanishesBelow I.active.lower) x y (by omega) (by omega) hxy
    · rfl
  have high : ∀ s, r < s → T s = 0 := by
    intro s hs
    simp only [hT]
    split_ifs with hle
    · refine mul_eq_zero_of_right _ ?_
      by_contra hne
      have := I.older c (by omega) (b - (m + s)) (by omega) (by omega) hne
      rw [show (N : ℤ) - c = k by omega] at this
      exact hx this
    · rfl
  have term : ∀ s ∈ range (r + 1), T s = xList h φ s i * zList h φ δ f (r - s) k := by
    intro s hs
    have hsr : s ≤ r := by have := mem_range.1 hs; omega
    simp only [hT]
    split_ifs with hle
    · rw [xList, ite_eq_left (by omega), zList, ite_eq_left (by omega),
        show ((N : ℤ) - i).toNat = a by omega, show (i + s).toNat = m + s by omega,
        show ((N : ℤ) - k).toNat = c by omega,
        show (k - δ + ((r - s : ℕ) : ℤ)).toNat = b - (m + s) by omega]
    · rw [zList, ite_eq_right (by omega)]
      split_ifs with h0
      · rw [I.f_blank k hk (by omega), mul_zero]
      · rw [mul_zero]
  rw [left, ← sum_congr rfl term]
  have e : ∀ n ∈ [b + 1, r + 1], ∑ s ∈ range n, T s = ∑ s ∈ range (max (b + 1) (r + 1)), T s := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    refine sum_subset (range_subset_range.2 (by omega)) fun s hs hs' => ?_
    rw [mem_range] at hs hs'
    rcases hn with rfl | rfl
    · exact ite_eq_right (by omega)
    · exact high s (by omega)
  rw [e (b + 1) (by simp), e (r + 1) (by simp)]

/-- One term of `eq:polarized` at complementary exponents. -/
theorem polTerm_eq (I : WordInputs h v φ δ d P H R f) {r : ℕ} {i j k : ℤ}
    (hsum : i + j + k = N + δ - r) (hi : 0 ≤ i) (hiN : i ≤ N) (hj : 0 ≤ j) (hjN : j ≤ N)
    (hk : 0 ≤ k) (hkN : k ≤ N) (hx : ¬Excluded P H k) :
    polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM))
        ((N : ℤ) - i).toNat ((N : ℤ) - j).toNat ((N : ℤ) - k).toNat
      = -(∑ s ∈ range (r + 1), xList h φ s i * zList h φ δ f (r - s) k
          + ∑ s ∈ range (r + 1), xList h φ s j * zList h φ δ f (r - s) k) := by
  rw [← I.conv hsum hi hiN hj hjN hk hkN hx,
    ← I.conv (show j + i + k = N + δ - r by omega) hj hjN hi hiN hk hkN hx, polTerm, neg_add,
    ← sum_neg_distrib, ← sum_neg_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun p _ => ?_) (sum_congr rfl fun p _ => ?_)
  · rw [subst_skew h.turn φ (((N : ℤ) - j).toNat - p), mul_neg]
  · rw [subst_skew h φ p, neg_mul]

/-- **The coefficient identity** at cost `r` on unexcluded positions, from `eq:polarized`. -/
theorem identity (I : WordInputs h v φ δ d P H R f) (r : ℕ) (i j k : ℤ)
    (hsum : i + j + k = N + δ - r) (hi : 0 ≤ i) (hiN : i ≤ N) (hj : 0 ≤ j) (hjN : j ≤ N)
    (hk : 0 ≤ k) (hkN : k ≤ N) (xi : ¬Excluded P H i) (xj : ¬Excluded P H j)
    (xk : ¬Excluded P H k) :
    ∑ s ∈ range (r + 1),
      (xList h φ s i * (zList h φ δ f (r - s) j + zList h φ δ f (r - s) k)
        + xList h φ s j * (zList h φ δ f (r - s) i + zList h φ δ f (r - s) k)
        + xList h φ s k * (zList h φ δ f (r - s) i + zList h φ δ f (r - s) j)) = 0 := by
  have pol := polarized_subst (N := N) I.zero (ent h.xM) (ent h.turn.xM)
    (fun a ha b hb c hc => by simpa only [polTerm] using h.polarized ha hb hc)
    (a := ((N : ℤ) - i).toNat) (b := ((N : ℤ) - j).toNat) (c := ((N : ℤ) - k).toNat)
    (by omega) (by omega) (by omega)
  have pol' : polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM))
        ((N : ℤ) - i).toNat ((N : ℤ) - j).toNat ((N : ℤ) - k).toNat
      + polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM))
        ((N : ℤ) - j).toNat ((N : ℤ) - k).toNat ((N : ℤ) - i).toNat
      + polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM))
        ((N : ℤ) - k).toNat ((N : ℤ) - i).toNat ((N : ℤ) - j).toNat = 0 := pol
  rw [I.polTerm_eq hsum hi hiN hj hjN hk hkN xk,
    I.polTerm_eq (show j + k + i = N + δ - r by omega) hj hjN hk hkN hi hiN xi,
    I.polTerm_eq (show k + i + j = N + δ - r by omega) hk hkN hi hiN hj hjN xj] at pol'
  simp only [mul_add, sum_add_distrib]
  linear_combination -pol'

/-- **The inputs of the induction** from the two readings. -/
theorem inputs (I : WordInputs h v φ δ d P H R f) :
    ReverseInputs h v φ δ d P H R (zList h φ δ f) f where
  active := I.active
  zero := I.zero
  one := I.one
  horizon := I.horizon
  d_pos := I.d_pos
  P_pos := I.P_pos
  d_dvd_P := I.d_dvd_P
  d_dvd_N := I.d_dvd_N
  d_dvd_H := I.d_dvd_H
  d_dvd_v := I.d_dvd_v
  grid := I.grid
  δ_nonneg := I.δ_nonneg
  δ_lt := I.δ_lt
  skewZ := I.zList_skew
  f_periodic := I.f_periodic
  f_odd := I.f_odd
  f_blank := I.f_blank
  f_least := I.f_least
  z0 := I.zList_zero
  identity := fun r _ _ => I.identity r
  period := I.period
  test := I.test

end WordInputs

end SkewExistenceAyb.ReverseEnd
