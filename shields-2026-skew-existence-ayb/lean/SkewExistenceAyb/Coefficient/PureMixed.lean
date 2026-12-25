/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Age

/-!
# The pure equation of a single new homogeneous list

`subsec:pure` of `shields-2026-skew-existence-ayb.tex`, from the tests of `eq:lowest` at degrees
`m, k` on the triples which are not all on `p ℤ`: the edge equalities off the two residues
`0, k` modulo `p`, `eq:pure-mixed`, and at `m = N = M p` the age equations for
`A i = f (i p)` and `W i = w ((M - i) p) - w N`, with their solution.
-/

namespace SkewExistenceAyb.Coefficient

variable {K : Type*} [Field K]

/-- The data of a single new homogeneous list: an odd leading list `f` of degree `m ≤ N`
supported on `p ℤ`, an odd list `g` of degree `k > N`, and `eq:lowest` at these degrees on every
triple of the box whose three arguments are not all on `p ℤ`. -/
structure PureData (N m k p : ℕ) (f g : ℕ → K) : Prop where
  le : m ≤ N
  lt : N < k
  dvd : p ∣ m
  f_zero : f 0 = 0
  f_odd : ∀ i ≤ m, f (m - i) = -f i
  f_grid : ∀ i, f i ≠ 0 → p ∣ i
  g_odd : ∀ i ≤ k, g (k - i) = -g i
  lowest : ∀ i j l, i ≤ N → j ≤ N → l ≤ N → i + j + l = m + k → ¬(p ∣ i ∧ p ∣ j ∧ p ∣ l) →
    f i * (g j + g l) + f j * (g l + g i) + f l * (g i + g j) = 0

namespace PureData

variable {N m k p : ℕ} {f g : ℕ → K} (h : PureData N m k p f g)
include h

private theorem f_off {i : ℕ} (hi : ¬p ∣ i) : f i = 0 :=
  by_contra fun c => hi (h.f_grid i c)

/-- **The edge equalities** off the residues `0` and `k` modulo `p`: the triple
`(m - x, j + x, k - j)`. -/
theorem edge {x j : ℕ} (hx : f x ≠ 0) (hxm : x ≤ m) (hj : ¬p ∣ j) (hk : ¬p ∣ k - j)
    (hjx : j + x ≤ N) (hkj : k - N ≤ j) : g (j + x) = g j := by
  have hxp := h.f_grid x hx
  have hjN : j ≤ N := by omega
  have hle := h.le
  have hlt := h.lt
  have hjxp : ¬p ∣ j + x := fun c => hj ((Nat.dvd_add_left hxp).mp c)
  have e := h.lowest (m - x) (j + x) (k - j) (by omega) hjx (by omega) (by omega)
    (fun c => hk c.2.2)
  rw [h.f_off hjxp, h.f_off hk, h.f_odd x hxm, h.g_odd j (by omega), zero_mul, zero_mul,
    add_zero, add_zero, neg_mul, neg_eq_zero, ← sub_eq_add_neg] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hx)

/-- **`eq:pure-mixed`**: for `p ∤ k`, `i, j` on `p ℤ` and `l = i + j - m ≥ k - N`, by the triple
`(i, j, k - l)`. -/
theorem pure_mixed (hpk : ¬p ∣ k) {i j l : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hip : p ∣ i)
    (hjp : p ∣ j) (hl : i + j = m + l) (hkl : k - N ≤ l) :
    f i * (g j - g l) + f j * (g i - g l) = 0 := by
  have hle := h.le
  have hlt := h.lt
  have hlp : p ∣ l := by
    have : p ∣ m + l := hl ▸ dvd_add hip hjp
    exact (Nat.dvd_add_right h.dvd).mp this
  have hklp : ¬p ∣ k - l := fun c => hpk (by
    have := dvd_add c hlp
    rwa [Nat.sub_add_cancel (by omega)] at this)
  have e := h.lowest i j (k - l) (by omega) (by omega) (by omega) (by omega)
    (fun c => hklp c.2.2)
  rw [h.f_off hklp, h.g_odd l (by omega)] at e
  linear_combination e

/-- **The age equations** at `m = N = M p`, `k = N + r`, `N - r = L p + t` with `0 < t < p`, and
`p ∤ k`: `A i * W i = 0` and the age equation for `i, j ≥ 1`, `i + j ≤ L`. -/
theorem ages (hpk : ¬p ∣ k) {M L r t : ℕ} (hmN : m = N) (hN : N = M * p) (hk : k = N + r)
    (hL : N = r + (L * p + t)) :
    let A : ℕ → K := fun i => f (i * p)
    let W : ℕ → K := fun i => g ((M - i) * p) - g N
    (∀ i, 1 ≤ i → i ≤ L → A i * W i = 0) ∧
      ∀ i j, 1 ≤ i → 1 ≤ j → i + j ≤ L → (A i + A j) * W (i + j) = A i * W j + A j * W i := by
  intro A W
  -- the facts about the index `(M - i) p`
  have node : ∀ i ≤ L, (M - i) * p ≤ m ∧ p ∣ (M - i) * p ∧ (M - i) * p + i * p = m ∧
      f ((M - i) * p) = -A i ∧ r ≤ (M - i) * p := by
    intro i hi
    have hip : i * p ≤ L * p := Nat.mul_le_mul_right p hi
    have hiM : i * p ≤ M * p := by omega
    have e : (M - i) * p + i * p = m := by
      rw [Nat.sub_mul, Nat.sub_add_cancel hiM, hmN, hN]
    refine ⟨by omega, dvd_mul_left p _, e, ?_, by omega⟩
    have : (M - i) * p = m - i * p := by omega
    rw [this, h.f_odd (i * p) (by omega)]
  have top : f m = 0 := by
    have := h.f_odd 0 (Nat.zero_le _)
    rwa [Nat.sub_zero, h.f_zero, neg_zero] at this
  refine ⟨fun i _ hiL => ?_, fun i j _ _ hij => ?_⟩
  · obtain ⟨hm, hd, es, hf, hr⟩ := node i hiL
    have e := h.pure_mixed hpk (i := (M - i) * p) (j := m) (l := (M - i) * p) hm le_rfl hd h.dvd
      (by omega) (by omega)
    rw [hf, top, zero_mul, add_zero, hmN, ← hmN] at e
    have : A i * (g ((M - i) * p) - g m) = 0 := by linear_combination e
    simpa only [W, ← hmN] using this
  · obtain ⟨hmi, hdi, esi, hfi, -⟩ := node i (by omega)
    obtain ⟨hmj, hdj, esj, hfj, -⟩ := node j (by omega)
    obtain ⟨-, -, esl, -, hrl⟩ := node (i + j) hij
    have esl' : (M - (i + j)) * p + (i * p + j * p) = m := by rw [← add_mul]; exact esl
    have e := h.pure_mixed hpk (i := (M - i) * p) (j := (M - j) * p) (l := (M - (i + j)) * p)
      hmi hmj hdi hdj (by omega) (by omega)
    rw [hfi, hfj] at e
    change (A i + A j) * (g ((M - (i + j)) * p) - g N)
      = A i * (g ((M - j) * p) - g N) + A j * (g ((M - i) * p) - g N)
    linear_combination e

/-- **The solution of the pure equation**: with `A 1 ≠ 0` only the final position `L` can carry a
nonzero `W`. -/
theorem levels [CharZero K] (hpk : ¬p ∣ k) {M L r t : ℕ} (hmN : m = N) (hN : N = M * p)
    (hk : k = N + r)
    (hL : N = r + (L * p + t)) (hA1 : f p ≠ 0) :
    ∀ i, 1 ≤ i → i < L → g ((M - i) * p) = g N := by
  obtain ⟨hz, heq⟩ := h.ages hpk hmN hN hk hL
  intro i h1 h2
  refine sub_eq_zero.mp (pureMixed_eq_zero (A := fun i => f (i * p))
    (W := fun i => g ((M - i) * p) - g N) hz heq ?_ i h1 h2)
  change f (1 * p) ≠ 0
  rwa [one_mul]

end PureData

end SkewExistenceAyb.Coefficient
