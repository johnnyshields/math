/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Cycle

/-!
# Ordering by support minima

`lem:lowest`.  Two nonzero skew lists `a`, `b` of degrees `m`, `n` satisfying `eq:lowest` have
distinct support minima, and the list with the smaller minimum repeats a periodic profile.

Lists are indexed by `ℤ` and vanish outside `(0, m)`, respectively `(0, n)`.

* `lowest_minima_ne`: the two support minima are distinct.
* `lowest_profile`: the conclusions of the lemma for the reading whose support minimum is larger.
-/

namespace SkewExistenceAyb

open Function

variable {K : Type*} [Field K]

/-- A list of degree `m`: supported in `(0, m)` and odd about `m`. -/
structure SkewList (a : ℤ → K) (m : ℤ) : Prop where
  pos : ∀ i, a i ≠ 0 → 0 < i
  lt : ∀ i, a i ≠ 0 → i < m
  odd : ∀ i, a (m - i) = -a i

/-- `eq:lowest` for the lists `a`, `b` at total `s`, on indices in `[0, N]`. -/
def LowestEq (a b : ℤ → K) (N s : ℤ) : Prop :=
  ∀ i j k, 0 ≤ i → i ≤ N → 0 ≤ j → j ≤ N → 0 ≤ k → k ≤ N → i + j + k = s →
    a i * (b j + b k) + a j * (b k + b i) + a k * (b i + b j) = 0

variable {a b : ℤ → K} {N m n s : ℤ}

theorem LowestEq.symm (h : LowestEq a b N s) : LowestEq b a N s :=
  fun i j k hi hiN hj hjN hk hkN hs => by
    linear_combination h i j k hi hiN hj hjN hk hkN hs

namespace SkewList

theorem apply_nonpos (ha : SkewList a m) {i : ℤ} (hi : i ≤ 0) : a i = 0 :=
  by_contra fun h => by have := ha.pos i h; omega

theorem apply_of_le (ha : SkewList a m) {i : ℤ} (hi : m ≤ i) : a i = 0 :=
  by_contra fun h => by have := ha.lt i h; omega

theorem sub_ne_zero (ha : SkewList a m) {i : ℤ} (hi : a i ≠ 0) : a (m - i) ≠ 0 := by
  rw [ha.odd]
  exact neg_ne_zero.2 hi

theorem odd_sub (ha : SkewList a m) (i j : ℤ) (h : i + j = m) : a i = -a j := by
  rw [show i = m - j by omega, ha.odd]

end SkewList

/-- The data carried by the list `b` of smaller support minimum: a profile `B` of period `p`,
odd about `n`, which `b` repeats away from the exceptional multiples of `p`. -/
structure Profile (a b : ℤ → K) (m n p t : ℤ) (B : ℤ → K) : Prop where
  periodic : Periodic B p
  odd : ∀ i, B (n - i) = -B i
  t_pos : 0 < t
  t_lt : t < p
  room : 2 * p + t < n
  apply_t : b t ≠ 0
  eq_B : ∀ i, 0 < i → i < n → ¬p ∣ i → b i = B i
  eq_B_of_not_dvd : ¬p ∣ n → ∀ i, 0 < i → i < n → b i = B i
  dvd_case : p ∣ n → m ≤ n ∧ B 0 = 0
  blank : n < m → (∀ i, n ≤ i → i ≤ m → B i = 0) ∧ ∀ x, a x ≠ 0 → b x = 0 ∧ x + t < n

/-- Oddness of a periodic profile is read on the representatives. -/
private theorem odd_of_agree {b B : ℤ → K} {p n : ℤ} (hp : 0 < p) (hpn : p < n)
    (hb : ∀ i, b (n - i) = -b i) (hB : Periodic B p)
    (h : ∀ i, 0 < i → i < n → ¬p ∣ i → ¬p ∣ n - i → b i = B i)
    (h0 : ∀ i, p ∣ i ∨ p ∣ n - i → B (n - i) = -B i) (i : ℤ) : B (n - i) = -B i := by
  by_cases hex : p ∣ i ∨ p ∣ n - i
  · exact h0 i hex
  push Not at hex
  set r := rep p i with hr
  have hr0 : 0 < r := rep_pos hp
  have hrp : r ≤ p := rep_le hp
  obtain ⟨d, hd⟩ : p ∣ i - r := dvd_sub_rep p i
  have hBr : ∀ x y : ℤ, p ∣ x - y → B x = B y := by
    rintro x y ⟨e, he⟩
    have := hB.int_mul e y
    simp only [Int.cast_id] at this
    rw [show y + e * p = x by linear_combination -he] at this
    exact this
  have h1 : ¬p ∣ r := fun hc => hex.1 <| by
    have := hc.add ⟨d, hd⟩
    rwa [add_sub_cancel] at this
  have h2 : ¬p ∣ n - r := fun hc => hex.2 <| by
    have := hc.sub ⟨d, hd⟩
    rwa [show n - r - (i - r) = n - i by ring] at this
  rw [hBr (n - i) (n - r) ⟨-d, by linear_combination -hd⟩, hBr i r ⟨d, hd⟩,
    ← h r hr0 (by omega) h1 h2, ← h (n - r) (by omega) (by omega) h2 (by
      rwa [sub_sub_cancel]), hb]

omit [Field K] in
private theorem periodic_rep {f : ℤ → K} {p : ℤ} : Periodic (fun i => f (rep p i)) p := fun i => by
  change f (rep p (i + p)) = f (rep p i)
  rw [rep_eq_of_dvd (show p ∣ i + p - i by rw [add_sub_cancel_left])]

variable [CharZero K]

/-! ### Degrees differ and `b m ≠ 0` -/

/-- With `m < n`, the list `b` takes the single value `b m` on the support of `a`. -/
theorem apply_eq_of_degree_lt (ha : SkewList a m) (hb : SkewList b n) (hE : LowestEq a b N (m + n))
    (hmn : m < n) (hnN : n ≤ N) {i : ℤ} (hi : a i ≠ 0) : b i = b m := by
  induction hk : i.toNat using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    have hi0 := ha.pos i hi
    have him := ha.lt i hi
    have h1 : b (m - i) = b i := by
      have h := hE i (m - i) n (by omega) (by omega) (by omega) (by omega) (by omega) hnN (by ring)
      rw [ha.odd, ha.apply_of_le hmn.le, hb.apply_of_le le_rfl] at h
      have : a i * (b (m - i) - b i) = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hi)
    have h2 : a i * (b m - b i) = a (i - (n - m)) * (b m + b i) := by
      have h := hE i (n - i) m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by ring)
      have e : a (n - i) = -a (i - (n - m)) := by
        rw [show n - i = m - (i - (n - m)) by ring, ha.odd]
      rw [e, ha.apply_of_le le_rfl, hb.odd] at h
      linear_combination h
    by_cases hprev : a (i - (n - m)) = 0
    · rw [hprev, zero_mul] at h2
      exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hi)).symm
    have h3 : b (i - (n - m)) = b m := by
      have := ha.pos _ hprev
      exact ih _ (by omega) hprev rfl
    have h4 : b i = -b m := by
      have e : b (m - (i - (n - m))) = b (i - (n - m)) := by
        have h := hE (i - (n - m)) (m - (i - (n - m))) n (by have := ha.pos _ hprev; omega)
          (by omega) (by have := ha.lt _ hprev; omega) (by have := ha.pos _ hprev; omega)
          (by omega) hnN (by ring)
        rw [ha.odd, ha.apply_of_le hmn.le, hb.apply_of_le le_rfl] at h
        have : a (i - (n - m)) * (b (m - (i - (n - m))) - b (i - (n - m))) = 0 := by
          linear_combination h
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hprev)
      rw [show m - (i - (n - m)) = n - i by ring, hb.odd] at e
      linear_combination -e - h3
    rw [h4, ← sub_eq_add_neg, sub_self, mul_zero] at h2
    have : a i * b m = 0 := by
      have h5 : (2 : K) * (a i * b m) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 h5).resolve_left two_ne_zero
    have h0 := (mul_eq_zero.1 this).resolve_left hi
    rw [h4, h0, neg_zero]

/-- The case `m < n`, `b m ≠ 0`: the list of smaller degree has the larger support minimum, and
`b` repeats a profile with the period of the support of `a`. -/
theorem profile_of_degree_lt (ha : SkewList a m) (hb : SkewList b n) (hE : LowestEq a b N (m + n))
    (hmn : m < n) (hnN : n ≤ N) (hbm : b m ≠ 0) (hane : a ≠ 0) {p : ℤ} (hp : 0 < p)
    (hA : AddSubgroup.closure (support a) = AddSubgroup.zmultiples p) :
    p ∣ m ∧ ∃ t B, Profile a b m n p t B ∧ (∀ i, 0 < i → i < t → b i = 0) ∧
      ∀ x, a x ≠ 0 → t < x := by
  obtain ⟨x0, hx0⟩ := Function.ne_iff.1 hane
  replace hx0 : a x0 ≠ 0 := hx0
  set c : ℤ → K := fun i => b i / b m with hc
  have hcm : c m = 1 := div_self hbm
  have hcA : ∀ x, a x ≠ 0 → c x = 1 := fun x hx => by
    simp only [hc, apply_eq_of_degree_lt ha hb hE hmn hnN hx, div_self hbm]
  have hcodd : ∀ i, c (n - i) = -c i := fun i => by
    simp only [hc, hb.odd, neg_div]
  have hcb : ∀ i, c i ≠ 0 → b i ≠ 0 := fun i h h0 => h (by simp [hc, h0])
  have hm0 : 0 < m := (ha.pos x0 hx0).trans (ha.lt x0 hx0)
  -- the three-point formula
  have hform : ∀ x j, a x ≠ 0 → x < j → j < n →
      a x * (c j - c (j - x)) = a j * (1 - c (j - x)) + a (n - j + x) * (c j + 1) := by
    intro x j hx hxj hjn
    have hx0' := ha.pos x hx
    have hxm := ha.lt x hx
    have h := hE (m - x) j (n - j + x) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by ring)
    have e1 : b (n - j + x) = -b (j - x) := by
      rw [show n - j + x = n - (j - x) by ring, hb.odd]
    have e2 : b (m - x) = b m := by
      have h' := apply_eq_of_degree_lt ha hb hE hmn hnN (ha.sub_ne_zero hx)
      exact h'
    rw [ha.odd, e1, e2] at h
    simp only [hc]
    field_simp
    linear_combination -h
  have hneg : ∀ x j, a x ≠ 0 → x < j → j < n → c j = -1 → c (j - x) = -1 := by
    intro x j hx hxj hjn hj
    have haj : a j = 0 := by
      by_contra h
      have h1 := hcA j h
      rw [hj] at h1
      exact two_ne_zero (α := K) (by linear_combination -h1)
    have h := hform x j hx hxj hjn
    rw [hj, haj] at h
    have : a x * (-1 - c (j - x)) = 0 := by linear_combination h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx)).symm
  have hup : ∀ x i, a x ≠ 0 → 0 < i → i + x < n → c i = 1 → c (i + x) = 1 := by
    intro x i hx hi hix h1
    have h := hneg x (n - i) hx (by omega) (by omega) (by rw [hcodd, h1])
    rw [show n - i - x = n - (i + x) by ring, hcodd] at h
    exact neg_injective h
  -- failing shifts
  have hwit : ∀ x, a x ≠ 0 → ((∃ j, x < j ∧ j < n ∧ c j ≠ c (j - x)) ↔
      ∃ z, a z ≠ 0 ∧ x < z ∧ c (z - x) ≠ 1) := by
    intro x hx
    constructor
    · rintro ⟨j, hxj, hjn, hne⟩
      have h := hform x j hx hxj hjn
      have hlhs : a x * (c j - c (j - x)) ≠ 0 := mul_ne_zero hx (_root_.sub_ne_zero.2 hne)
      rw [h] at hlhs
      by_cases h1 : a j * (1 - c (j - x)) = 0
      · rw [h1, zero_add] at hlhs
        obtain ⟨hz, hc1⟩ := mul_ne_zero_iff.1 hlhs
        refine ⟨n - j + x, hz, by omega, fun h2 => hc1 ?_⟩
        rw [show n - j + x - x = n - j by ring, hcodd] at h2
        linear_combination -h2
      · obtain ⟨hz, hc1⟩ := mul_ne_zero_iff.1 h1
        exact ⟨j, hz, hxj, fun h2 => hc1 (by rw [h2, sub_self])⟩
    · rintro ⟨z, hz, hxz, hne⟩
      have hzm := ha.lt z hz
      exact ⟨z, hxz, by omega, fun h => hne (by rw [← h, hcA z hz])⟩
  have hshift : ∀ x, a x ≠ 0 → ∀ j, x < j → j < n → c j = c (j - x) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x1, hx1, hfail1⟩ := hcon
    classical
    obtain ⟨x, ⟨hx, hfail⟩, hmin⟩ := Int.exists_least_of_bdd
      (P := fun x => a x ≠ 0 ∧ ∃ j, x < j ∧ j < n ∧ c j ≠ c (j - x))
      ⟨0, fun z hz => (ha.pos z hz.1).le⟩ ⟨x1, hx1, hfail1⟩
    have hx0' := ha.pos x hx
    have hxm := ha.lt x hx
    set h := m - x with hh
    have hah : a h ≠ 0 := ha.sub_ne_zero hx
    have hh0 : 0 < h := by omega
    have hper : ∀ j, h < j → j < n → c j = c (j - h) := by
      intro j hj hjn
      by_contra hne
      obtain ⟨z, hz, hhz, hcz⟩ := (hwit h hah).1 ⟨j, hj, hjn, hne⟩
      have hzm := ha.lt z hz
      have hmz : a (m - z) ≠ 0 := ha.sub_ne_zero hz
      have := hmin (m - z) ⟨hmz, (hwit _ hmz).2 ⟨x, hx, by omega, by
        rwa [show x - (m - z) = z - h by omega]⟩⟩
      omega
    obtain ⟨z, hz, hxz, hcz⟩ := (hwit x hx).1 hfail
    have hzm := ha.lt z hz
    -- the step `x` preserves the level one on the cycle of length `h`
    have hrep : ∀ j, 0 < j → j < n → c j = c (rep h j) := fun j hj hjn =>
      apply_rep_of_period hh0 hper hj hjn
    classical
    set f : ℤ → K := fun r => if c r = 1 then 1 else 0 with hf
    have hrot := rot_eq (x := x) (f := f) hh0 (fun r hr hrh hfr => by
      have hcr : c r = 1 := by
        by_contra h0
        exact hfr (ite_eq_right h0)
      have h1 := hup x r hx hr (by omega) hcr
      rw [hrep (r + x) (by omega) (by omega)] at h1
      simp only [hf, ite_eq_left h1, ite_eq_left hcr])
    have h1 := hrot (rep h (z - x)) (rep_pos hh0) (rep_le hh0)
    rw [rep_add_rep, sub_add_cancel] at h1
    simp only [hf, ← hrep z (by omega) (by omega), ← hrep (z - x) (by omega) (by omega),
      hcA z hz, ite_true, ite_eq_right hcz] at h1
    exact one_ne_zero h1
  have hdvd : ∀ x, a x ≠ 0 → p ∣ x := fun x hx => by
    have : x ∈ AddSubgroup.zmultiples p := hA ▸ AddSubgroup.subset_closure hx
    exact Int.mem_zmultiples_iff.1 this
  have hpm : p ∣ m := by
    have := (hdvd x0 hx0).add (hdvd _ (ha.sub_ne_zero hx0))
    rwa [add_sub_cancel] at this
  have hper : ∀ j, 0 < j → j ≤ n - 1 → c j = c (rep p j) := by
    refine apply_eq_apply_rep (A := support a) (M := m) hp (by omega)
      (fun x hx => ⟨ha.pos x hx, ha.lt x hx⟩) (fun x hx => ha.sub_ne_zero hx) ⟨x0, hx0⟩ hA
      (fun x hx j hj hjx => ?_)
    have hx0' := ha.pos x hx
    have h := hshift x hx (j + x) (by omega) (by omega)
    rwa [add_sub_cancel_right] at h
  have hpx0 : p ≤ x0 := Int.le_of_dvd (ha.pos x0 hx0) (hdvd x0 hx0)
  have hx0m := ha.lt x0 hx0
  have hpm' : p < m := by omega
  have hcp : c p = 1 := by
    have h := hper m hm0 (by omega)
    rw [rep_eq_of_dvd (k := p) (dvd_sub hpm dvd_rfl), rep_eq_self hp le_rfl, hcm] at h
    exact h.symm
  have hcmul : ∀ i, p ∣ i → 0 < i → i < n → c i = 1 := fun i hi hi0 hin => by
    rw [hper i hi0 (by omega), rep_eq_of_dvd (k := p) (dvd_sub hi dvd_rfl),
      rep_eq_self hp le_rfl, hcp]
  have hcnp : c (n - p) = -1 := by rw [hcodd, hcp]
  have hpn : ¬p ∣ n := fun h => by
    have h1 := hcmul (n - p) (dvd_sub h dvd_rfl) (by omega) (by omega)
    rw [hcnp] at h1
    exact two_ne_zero (α := K) (by linear_combination -h1)
  set r := rep p n with hr
  have hr0 : 0 < r := rep_pos hp
  have hrp : r ≤ p := rep_le hp
  have hcr : c r = -1 := by
    rw [← hcnp, hper (n - p) (by omega) (by omega),
      rep_eq_of_dvd (k := n) (h := p) (j := n - p) (by
        rw [show n - p - n = -p by ring]; exact dvd_neg.2 dvd_rfl)]
  have hrp' : r < p := by
    refine lt_of_le_of_ne hrp fun h => ?_
    rw [h, hcp] at hcr
    exact two_ne_zero (α := K) (by linear_combination hcr)
  -- the least support point of `b`
  have hbr : b r ≠ 0 := hcb r (by rw [hcr]; exact neg_ne_zero.2 one_ne_zero)
  obtain ⟨t, ⟨ht0, htb⟩, htmin⟩ := Int.exists_least_of_bdd (P := fun t => 0 < t ∧ b t ≠ 0)
    ⟨0, fun z hz => hz.1.le⟩ ⟨r, hr0, hbr⟩
  have htr : t ≤ r := htmin r ⟨hr0, hbr⟩
  set B : ℤ → K := fun i => b m * c (rep p i) with hB
  have hbc : ∀ i, b i = b m * c i := fun i => by
    simp only [hc]
    field_simp
  have heq : ∀ i, 0 < i → i < n → b i = B i := fun i hi hin => by
    rw [hbc i, hper i hi (by omega)]
  have hperB : Periodic B p := periodic_rep (f := fun i => b m * c i)
  have h3p : 3 * p ≤ m := by
    have h1 := hdvd _ (ha.sub_ne_zero hx0)
    have h2 := Int.le_of_dvd (by have := ha.lt x0 hx0; omega) h1
    have hne : x0 ≠ m - x0 := fun h => by
      have h3 := ha.odd x0
      rw [← h] at h3
      have h4 : (2 : K) * a x0 = 0 := by linear_combination h3
      exact hx0 ((mul_eq_zero.1 h4).resolve_left two_ne_zero)
    obtain ⟨u, hu⟩ := hdvd x0 hx0
    obtain ⟨v, hv⟩ := h1
    have hu1 : 1 ≤ u := by
      have := ha.pos x0 hx0
      by_contra h
      have : p * u ≤ p * 0 := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    have hv1 : 1 ≤ v := by
      by_contra h
      have : p * v ≤ p * 0 := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    have huv : 3 ≤ u + v := by
      by_contra h
      have h1u : u = 1 := by omega
      have h1v : v = 1 := by omega
      rw [h1u] at hu
      rw [h1v] at hv
      omega
    have : p * 3 ≤ p * (u + v) := mul_le_mul_of_nonneg_left huv hp.le
    rw [mul_add] at this
    omega
  refine ⟨hpm, t, B, ⟨hperB, ?_, ht0, by omega, ?_, htb, fun i hi hin _ => heq i hi hin,
    fun _ => heq, fun h => absurd h hpn, fun h => by omega⟩, fun i hi hit => ?_, fun x hx => ?_⟩
  · exact odd_of_agree hp (by omega) hb.odd hperB (fun i hi hin _ _ => heq i hi hin) (by
      intro i hi
      have hmod : ∀ x y : ℤ, p ∣ x - y → B x = B y := fun x y h => by
        simp only [hB, rep_eq_of_dvd h]
      set u := rep p i with hu
      have hu0 : 0 < u := rep_pos hp
      have hup' : u ≤ p := rep_le hp
      have hiu : p ∣ i - u := dvd_sub_rep p i
      rw [hmod (n - i) (n - u) (by
          rw [show n - i - (n - u) = -(i - u) by ring]; exact hiu.neg_right),
        hmod i u hiu, ← heq (n - u) (by omega) (by omega), ← heq u hu0 (by omega), hb.odd])
  · omega
  · by_contra h
    have := htmin i ⟨hi, h⟩
    omega
  · have := Int.le_of_dvd (ha.pos x hx) (hdvd x hx)
    omega

/-! ### Disjoint supports -/

omit [Field K] [CharZero K] in
/-- Two periods `y`, `L - y` of a list on `[1, L - 1]` identify its values at `y` and `L - y`. -/
private theorem walk {f : ℤ → K} {L y : ℤ} (hy : 0 < y) (hyL : y < L)
    (h1 : ∀ z, 0 < z → z + y < L → f (z + y) = f z)
    (h2 : ∀ z, 0 < z → z + (L - y) < L → f (z + (L - y)) = f z) : f y = f (L - y) := by
  have hL : 0 < L := by omega
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ L ∣ (k : ℤ) * y :=
    ⟨L.toNat, by omega, by rw [Int.toNat_of_nonneg hL.le]; exact dvd_mul_right _ _⟩
  obtain ⟨hk0, hkd⟩ := Nat.find_spec hex
  have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  set k := Nat.find hex with hk
  have hk2 : 2 ≤ k := by
    by_contra h
    have h1' : k = 1 := by omega
    rw [h1', Nat.cast_one, one_mul] at hkd
    have := Int.le_of_dvd hy hkd
    omega
  have hstay : ∀ j : ℕ, 0 < j → j < k → f (rep L (j * y)) = f y := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      simp only [Nat.succ_eq_add_one, Nat.zero_add, Nat.cast_one, one_mul,
        rep_eq_self hy hyL.le]
    | succ j hj ih =>
      intro hjk
      rw [← ih (by omega)]
      have hne : ∀ i : ℕ, 0 < i → i < k → rep L (i * y) ≠ L := by
        intro i hi hik h
        have hd := dvd_sub_rep L (i * y)
        rw [h] at hd
        exact hmin i hik ⟨hi, by simpa using hd.add (dvd_refl L)⟩
      have hr0 : 0 < rep L (j * y) := rep_pos hL
      have hr1 : rep L (j * y) < L := lt_of_le_of_ne (rep_le hL) (hne j (by omega) (by omega))
      have hr2 := hne (j + 1) (by omega) hjk
      have e : rep L ((j + 1 : ℕ) * y) = rep L (rep L (j * y) + y) := by
        rw [rep_add_rep, Nat.cast_succ, add_mul, one_mul]
      rw [e] at hr2 ⊢
      set r := rep L (j * y) with hr
      rcases lt_trichotomy (r + y) L with h | h | h
      · rw [rep_eq_self (by omega) h.le, h1 r hr0 h]
      · rw [h, rep_eq_self hL le_rfl] at hr2
        exact absurd rfl hr2
      · have e' : rep L (r + y) = r + y - L := by
          rw [rep_eq_of_dvd (k := r + y - L) (by rw [show r + y - (r + y - L) = L by ring]),
            rep_eq_self (by omega) (by omega)]
        rw [e']
        have := h2 (r + y - L) (by omega) (by omega)
        rw [show r + y - L + (L - y) = r by ring] at this
        exact this.symm
  have h := hstay (k - 1) (by omega) (by omega)
  have e : rep L (((k - 1 : ℕ) : ℤ) * y) = L - y := by
    rw [rep_eq_of_dvd (k := L - y), rep_eq_self (by omega) (by omega)]
    rw [show ((k - 1 : ℕ) : ℤ) = k - 1 by omega,
      show (k - 1 : ℤ) * y - (L - y) = k * y - L by ring]
    exact hkd.sub dvd_rfl
  rw [e] at h
  exact h.symm

/-- The case of disjoint supports, the list `a` having the larger support minimum `q`. -/
theorem profile_of_disjoint (ha : SkewList a m) (hb : SkewList b n) (hE : LowestEq a b N (m + n))
    (hmN : m ≤ N) (hnN : n ≤ N) (hdisj : ∀ i, a i = 0 ∨ b i = 0) {p q t : ℤ} (hp : 0 < p)
    (hA : AddSubgroup.closure (support a) = AddSubgroup.zmultiples p)
    (hq : a q ≠ 0) (hqmin : ∀ x, a x ≠ 0 → q ≤ x)
    (ht : b t ≠ 0) (htmin : ∀ y, b y ≠ 0 → t ≤ y) (htq : t < q) :
    p ∣ m ∧ ∃ B, Profile a b m n p t B := by
  set H := max m n with hH
  have hmH : m ≤ H := le_max_left _ _
  have hnH : n ≤ H := le_max_right _ _
  have hHN : H ≤ N := max_le hmN hnN
  have hq0 := ha.pos q hq
  have hqm := ha.lt q hq
  have ht0 := hb.pos t ht
  have htn := hb.lt t ht
  have dA : ∀ i, a i ≠ 0 → b i = 0 := fun i h => (hdisj i).resolve_left h
  have dB : ∀ i, b i ≠ 0 → a i = 0 := fun i h => (hdisj i).resolve_right h
  -- the two mixed rules
  have R1 : ∀ x y, a x ≠ 0 → b y ≠ 0 → x + y ≤ H → a (x + y) = a x ∨ b (x + y) = b y := by
    intro x y hx hy hxy
    have := ha.pos x hx
    have := ha.lt x hx
    have := hb.pos y hy
    have := hb.lt y hy
    have h := hE (m - x) (n - y) (x + y) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by ring)
    rw [ha.odd x, hb.odd y, dB (n - y) (by rw [hb.odd]; exact neg_ne_zero.2 hy),
      dA (m - x) (ha.sub_ne_zero hx)] at h
    have h' : a x * b y = a x * b (x + y) + a (x + y) * b y := by linear_combination h
    rcases hdisj (x + y) with h0 | h0
    · rw [h0, zero_mul, add_zero] at h'
      exact Or.inr (mul_left_cancel₀ hx h').symm
    · rw [h0, mul_zero, zero_add] at h'
      exact Or.inl (mul_right_cancel₀ hy h').symm
  have R2 : ∀ x y, a x ≠ 0 → b y ≠ 0 → x < y → b (y - x) = b y ∨ a (n - y + x) = a x := by
    intro x y hx hy hxy
    have := ha.pos x hx
    have := ha.lt x hx
    have := hb.pos y hy
    have := hb.lt y hy
    have h := hE (m - x) y (n - y + x) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by ring)
    have e : b (n - y + x) = -b (y - x) := by
      rw [show n - y + x = n - (y - x) by ring, hb.odd]
    rw [ha.odd x, dB y hy, dA (m - x) (ha.sub_ne_zero hx), e] at h
    have h' : a x * b (y - x) + a (n - y + x) * b y = a x * b y := by linear_combination h
    rcases hdisj (n - y + x) with h0 | h0
    · rw [h0, zero_mul, add_zero] at h'
      exact Or.inl (mul_left_cancel₀ hx h')
    · rw [e, neg_eq_zero] at h0
      rw [h0, mul_zero, zero_add] at h'
      exact Or.inr (mul_right_cancel₀ hy h')
  -- the largest active position of `a`
  set h := m - q with hh
  have hah : a h ≠ 0 := ha.sub_ne_zero hq
  have hh0 := ha.pos h hah
  have hmax : ∀ x, a x ≠ 0 → x ≤ h := fun x hx => by
    have := hqmin _ (ha.sub_ne_zero hx)
    omega
  have hqh : q ≠ h := fun e => by
    have h1 := ha.odd q
    rw [← hh, ← e] at h1
    have h2 : (2 : K) * a q = 0 := by linear_combination h1
    exact hq ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
  have hdvd : ∀ x, a x ≠ 0 → p ∣ x := fun x hx => by
    have : x ∈ AddSubgroup.zmultiples p := hA ▸ AddSubgroup.subset_closure hx
    exact Int.mem_zmultiples_iff.1 this
  have hpm : p ∣ m := by
    have := (hdvd q hq).add (hdvd h hah)
    rwa [hh, add_sub_cancel] at this
  have hpq : p ≤ q := Int.le_of_dvd hq0 (hdvd q hq)
  have hqhp : q + p ≤ h := by
    have h1 := hqmin h hah
    have := Int.le_of_dvd (by omega : 0 < h - q) ((hdvd h hah).sub (hdvd q hq))
    omega
  have hper : ∀ y, 0 ≤ y → y + h ≤ H → b (y + h) = b y := by
    intro y hy hyh
    by_cases hby : b y = 0
    swap
    · rw [add_comm]
      refine (R1 h y hah hby (by omega)).resolve_left fun e => ?_
      have := hb.pos y hby
      have := hmax (h + y) (by rw [e]; exact hah)
      omega
    rw [hby]
    by_contra hne
    rcases eq_or_lt_of_le hy with rfl | hy0
    · rw [zero_add] at hne
      exact hne (dA h hah)
    rcases R2 h (y + h) hah hne (by omega) with e | e
    · rw [add_sub_cancel_right, hby] at e
      exact hne e.symm
    · rw [show n - (y + h) + h = n - y by ring] at e
      have := hb.lt _ hne
      have := hmax (n - y) (by rw [e]; exact hah)
      omega
  set L := n - h with hL
  have htL : t < L := by
    have h1 := hper t ht0.le (by omega)
    have := hb.lt (t + h) (by rw [h1]; exact ht)
    omega
  have hrefl : ∀ y, 0 ≤ y → y ≤ L → b (L - y) = -b y := fun y hy hyL => by
    have h1 := hper (L - y) (by omega) (by omega)
    rw [show L - y + h = n - y by omega, hb.odd] at h1
    exact h1.symm
  -- positive differences of active positions of `a` below `L` are periods
  have hdiff : ∀ x e, a x ≠ 0 → a (x + e) ≠ 0 → 0 < e → e < L →
      ∀ z, 0 < z → z + e < L → b (z + e) = b z := by
    intro x
    induction hx : x.toNat using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      intro e hax haxe he heL z hz hzeL
      by_contra hne
      obtain ⟨y, hy, hyeL, hy2, hyne⟩ : ∃ y, 0 < y ∧ y + e < L ∧ 2 * y + e ≤ L ∧
          b y ≠ b (y + e) := by
        rcases le_or_gt (2 * z + e) L with h2 | h2
        · exact ⟨z, hz, hzeL, h2, Ne.symm hne⟩
        refine ⟨L - z - e, by omega, by omega, by omega, fun hc => hne ?_⟩
        rw [show L - z - e + e = L - z by ring, show L - z - e = L - (z + e) by ring,
          hrefl (z + e) (by omega) (by omega), hrefl z (by omega) (by omega)] at hc
        exact neg_injective hc
      have key : ∀ u, a u ≠ 0 → a (u + e) ≠ 0 → a (u + e + y) ≠ 0 := by
        intro u hu hue hw
        have := ha.pos u hu
        have := hmax _ hue
        have hbw : b (u + e + y) ≠ 0 := by
          by_cases h1 : b y = 0
          · have h2 : b (y + e) ≠ 0 := fun h2 => hyne (by rw [h1, h2])
            rcases R1 u (y + e) hu h2 (by omega) with c | c
            · rw [show u + (y + e) = u + e + y by ring, hw] at c
              exact absurd c.symm hu
            · rw [show u + (y + e) = u + e + y by ring] at c
              rwa [c]
          · rcases R1 (u + e) y hue h1 (by omega) with c | c
            · rw [hw] at c
              exact absurd c.symm hue
            · rwa [c]
        have e1 : b y = b (u + e + y) := by
          rcases R2 (u + e) _ hue hbw (by omega) with c | c
          · rwa [show u + e + y - (u + e) = y by ring] at c
          · rw [show n - (u + e + y) + (u + e) = n - y by ring] at c
            have := hmax (n - y) (by rw [c]; exact hue)
            omega
        have e2 : b (y + e) = b (u + e + y) := by
          rcases R2 u _ hu hbw (by omega) with c | c
          · rwa [show u + e + y - u = y + e by ring] at c
          · rw [show n - (u + e + y) + u = n - y - e by ring] at c
            have := hmax (n - y - e) (by rw [c]; exact hu)
            omega
        exact hyne (e1.trans e2.symm)
      have hxy : a (x - y) ≠ 0 := by
        have h1 := key (m - x - e) (by
            rw [show m - x - e = m - (x + e) by ring]; exact ha.sub_ne_zero haxe) (by
            rw [show m - x - e + e = m - x by ring]; exact ha.sub_ne_zero hax)
        have h2 := ha.sub_ne_zero h1
        rwa [show m - (m - x - e + e + y) = x - y by ring] at h2
      have hxy0 := ha.pos _ hxy
      have p1 := ih (x - y).toNat (by omega) (x - y) rfl y hxy (by rwa [sub_add_cancel]) hy
        (by omega)
      have p2 := ih (x - y).toNat (by omega) (x - y) rfl (y + e) hxy (by
        rwa [show x - y + (y + e) = x + e by ring]) (by omega) hyeL
      rcases lt_or_eq_of_le hy2 with h2 | h2
      · have e1 := p2 y hy (by omega)
        have e2 := p1 (y + e) (by omega) (by omega)
        rw [show y + e + y = y + (y + e) by ring] at e2
        exact hyne (e1.symm.trans e2)
      · have hLy : L - y = y + e := by omega
        have := walk (f := b) (L := L) hy (by omega) p1 (by rw [hLy]; exact p2)
        rw [hLy] at this
        exact hyne this
  -- free positions
  set Free : ℤ → Prop := fun y => ∀ u, a u ≠ 0 → a (u + y) = 0 with hFree
  have hstep : ∀ x y, a x ≠ 0 → b y ≠ 0 → Free y → x + y ≤ H → b (x + y) = b y ∧ Free (x + y) := by
    intro x y hx hy hfree hxy
    have hbxy : b (x + y) = b y :=
      (R1 x y hx hy hxy).resolve_left fun e => hx (e ▸ hfree x hx)
    refine ⟨hbxy, fun u hu => ?_⟩
    by_contra hv
    have := ha.pos x hx
    have := ha.pos u hu
    have := ha.lt _ hv
    have := hb.pos y hy
    have hb' : b (x + y) ≠ 0 := by rwa [hbxy]
    have e1 : a (u + (x + y)) = a u :=
      (R1 u (x + y) hu hb' (by omega)).resolve_right fun c => by
        rw [dA _ hv] at c
        exact hb' c.symm
    have huy : b (u + y) = b y :=
      (R1 u y hu hy (by omega)).resolve_left fun c => hu (c ▸ hfree u hu)
    have hmv := ha.sub_ne_zero hv
    have hmvy : b (m - (u + (x + y)) + y) = b y :=
      (R1 _ y hmv hy (by omega)).resolve_left fun c => hmv (c ▸ hfree _ hmv)
    have e2 : a (u + (x + y)) = a x := by
      have c := R1 x (u + y) hx (by rwa [huy]) (by omega)
      rw [show x + (u + y) = u + (x + y) by ring] at c
      exact c.resolve_right fun c => by
        rw [dA _ hv, huy] at c
        exact hy c.symm
    have e3 : a (m - u) = a x := by
      have c := R1 x _ hx (by rwa [hmvy]) (show x + (m - (u + (x + y)) + y) ≤ H by omega)
      rw [show x + (m - (u + (x + y)) + y) = m - u by ring] at c
      exact c.resolve_right fun c => by
        rw [dA _ (ha.sub_ne_zero hu), hmvy] at c
        exact hy c.symm
    have h2 : (2 : K) * a u = 0 := by
      linear_combination (e2.symm.trans e1).symm + e3.symm + ha.odd u
    exact hu ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
  have hfr : ∀ x y, a x ≠ 0 → b y ≠ 0 → Free y → y < L →
      b (n - y - x) = -b y ∧ Free (n - y - x) := by
    intro x y hx hy hfree hyL
    have := ha.pos x hx
    have := hmax x hx
    have := hb.pos y hy
    obtain ⟨hbxy, hfxy⟩ := hstep x y hx hy hfree (by omega)
    have hbz : b (n - y - x) = -b y := by
      rw [show n - y - x = n - (x + y) by ring, hb.odd, hbxy]
    refine ⟨hbz, fun u hu => ?_⟩
    by_contra huz
    set z := n - y - x with hz
    have := ha.pos u hu
    have := hmax _ huz
    have hw : a (m - u - z) ≠ 0 := by
      rw [show m - u - z = m - (u + z) by ring]
      exact ha.sub_ne_zero huz
    have hwz : a (m - u - z + z) ≠ 0 := by
      rw [sub_add_cancel]
      exact ha.sub_ne_zero hu
    have hbxm : ∀ v, a v ≠ 0 → a (v + z) ≠ 0 → v + (m - z - v) = m - z → v < x →
        a x = a v := by
      intro v hv hvz _ hvx
      have := ha.pos v hv
      have := hmax _ hvz
      have h1 : b (v + z + y) = b y :=
        (R1 _ y hvz hy (by omega)).resolve_left fun c => hvz (c ▸ hfree _ hvz)
      have h2 : b (x - v) = -b y := by
        rw [show x - v = n - (v + z + y) by omega, hb.odd, h1]
      have c := R1 v (x - v) hv (by rw [h2]; exact neg_ne_zero.2 hy) (by
        have := ha.lt x hx
        omega)
      rw [add_sub_cancel] at c
      exact c.resolve_right fun c => by
        rw [dA _ hx, h2] at c
        exact neg_ne_zero.2 hy c.symm
    have huw : u + (m - u - z) < x + q := by omega
    have := hqmin u hu
    have := hqmin _ hw
    have e1 := hbxm u hu huz (by ring) (by omega)
    have e2 := hbxm (m - u - z) hw hwz (by ring) (by omega)
    have e3 : a (m - u - z) = -a (u + z) := by
      rw [show m - u - z = m - (u + z) by ring, ha.odd]
    have e4 : a (u + z) = a u := by
      refine (R1 u z hu (by rw [hbz]; exact neg_ne_zero.2 hy) (by omega)).resolve_right fun c => ?_
      rw [dA _ huz, hbz] at c
      exact neg_ne_zero.2 hy c.symm
    have h2 : (2 : K) * a u = 0 := by
      linear_combination e2 - e1 + e3 - e4
    exact hu ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
  have hallfree : ∀ y, b y ≠ 0 → y < L → Free y := by
    intro y hy hyL u hu
    by_contra huy
    have hy0 := hb.pos y hy
    have hbLy : b (L - y) = -b y := hrefl y hy0.le hyL.le
    have hbLy0 : b (L - y) ≠ 0 := by
      rw [hbLy]
      exact neg_ne_zero.2 hy
    have hnf : ¬Free (L - y) := fun hf => by
      have h1 := (hfr h (L - y) hah hbLy0 hf (by omega)).2
      rw [show n - (L - y) - h = y by omega] at h1
      exact huy (h1 u hu)
    obtain ⟨v, hv, hvy⟩ : ∃ v, a v ≠ 0 ∧ a (v + (L - y)) ≠ 0 := by
      by_contra c
      exact hnf fun v hv => by_contra fun hv' => c ⟨v, hv, hv'⟩
    have p1 := hdiff u y hu huy hy0 hyL
    have p2 := hdiff v (L - y) hv hvy (by omega) (by omega)
    have h1 := walk (f := b) hy0 hyL p1 p2
    rw [hbLy] at h1
    have h2 : (2 : K) * b y = 0 := by linear_combination h1
    exact hy ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
  -- every shift of `a` preserves the levels of `b` on the first `q` positions
  have hbq : b q = 0 := dA q hq
  have hclass : ∀ x y j, a x ≠ 0 → b y ≠ 0 → y ≤ q → q ∣ j - (x + y) → 0 < j → j ≤ H →
      b j = b y := by
    intro x y j hx hy hyq hdj hj hjH
    have := ha.pos x hx
    have := hmax x hx
    have := hb.pos y hy
    have hyL : y < L := by
      have h1 := hper y (by omega) (by omega)
      have := hb.lt (y + h) (by rw [h1]; exact hy)
      omega
    have hfree := hallfree y hy hyL
    have up : ∀ w, b w ≠ 0 → Free w → ∀ i : ℕ, w + q * i ≤ H →
        b (w + q * i) = b w ∧ Free (w + q * i) := by
      intro w hw hfw i
      induction i with
      | zero => exact fun _ => by simpa using hfw
      | succ i ih =>
        intro hi
        have e : w + q * ((i + 1 : ℕ) : ℤ) = q + (w + q * i) := by push_cast; ring
        rw [e] at hi ⊢
        obtain ⟨h1, h2⟩ := ih (by omega)
        obtain ⟨h3, h4⟩ := hstep q _ hq (by rwa [h1]) h2 hi
        exact ⟨h3.trans h1, h4⟩
    obtain ⟨d, hd⟩ := hdj
    rcases le_or_gt 0 d with hd0 | hd0
    · obtain ⟨hw, hfw⟩ := hstep x y hx hy hfree (by omega)
      have e : j = x + y + q * (d.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hd0]
        omega
      rw [e, (up _ (by rwa [hw]) hfw d.toNat (by omega)).1, hw]
    · obtain ⟨hz, hfz⟩ := hfr x y hx hy hfree hyL
      have e : n - j = n - y - x + q * ((-d).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega), mul_neg]
        omega
      have h1 := (up _ (by rw [hz]; exact neg_ne_zero.2 hy) hfz (-d).toNat (by omega)).1
      rw [← e, hz, hb.odd] at h1
      exact neg_injective h1
  have hrot : ∀ x, a x ≠ 0 → ∀ r, 0 < r → r ≤ q → b (rep q (r + x)) = b r := by
    intro x hx
    refine rot_eq hq0 fun r hr hrq hbr => ?_
    have := rep_le (j := r + x) hq0
    refine hclass x r _ hx hbr hrq ?_ (rep_pos hq0) (by omega)
    rw [show rep q (r + x) - (x + r) = -(r + x - rep q (r + x)) by ring]
    exact (dvd_sub_rep q (r + x)).neg_right
  let S : AddSubgroup ℤ :=
    { carrier := {d | ∀ r, 0 < r → r ≤ q → b (rep q (r + d)) = b r}
      zero_mem' := fun r hr hrq => by rw [add_zero, rep_eq_self hr hrq]
      add_mem' := fun {d e} hd he r hr hrq => by
        rw [← add_assoc, ← rep_add_rep, he _ (rep_pos hq0) (rep_le hq0), hd r hr hrq]
      neg_mem' := fun {d} hd r hr hrq => by
        have h1 := hd (rep q (r + -d)) (rep_pos hq0) (rep_le hq0)
        rw [rep_add_rep, neg_add_cancel_right, rep_eq_self hr hrq] at h1
        exact h1.symm }
  have hpS : AddSubgroup.zmultiples p ≤ S :=
    hA ▸ (AddSubgroup.closure_le S).2 fun x hx => hrot x hx
  have hqper : ∀ r, 0 < r → r ≤ q → b (rep p r) = b r := by
    intro r hr hrq
    have hd : rep p r - r ∈ AddSubgroup.zmultiples p := by
      rw [Int.mem_zmultiples_iff, show rep p r - r = -(r - rep p r) by ring]
      exact (dvd_sub_rep p r).neg_right
    have h1 := hpS hd r hr hrq
    have := rep_le (j := r) hp
    rwa [add_sub_cancel, rep_eq_self (rep_pos hp) (by omega)] at h1
  have hbp : b p = 0 := by
    have h1 := hqper q hq0 le_rfl
    rwa [rep_eq_of_dvd (k := p) (dvd_sub (hdvd q hq) dvd_rfl), rep_eq_self hp le_rfl, hbq] at h1
  have htp : t < p := by
    have h1 := htmin (rep p t) (by rw [hqper t ht0 htq.le]; exact ht)
    have h2 := rep_le (j := t) hp
    refine lt_of_le_of_ne (by omega) fun e => ht ?_
    rw [e, hbp]
  have hroom : 2 * p + t < n := by omega
  -- the rules off the multiples of `p`
  have hoff : ∀ x y, a x ≠ 0 → 0 < y → x + y ≤ H → ¬p ∣ y → ¬p ∣ n - y → b (x + y) = b y := by
    intro x y hx hy hxy h1 h2
    have := ha.pos x hx
    have hax : ¬a (x + y) ≠ 0 := fun c => h1 <| by
      have := (hdvd _ c).sub (hdvd x hx)
      rwa [add_sub_cancel_left] at this
    by_cases hby : b y = 0
    swap
    · exact (R1 x y hx hby hxy).resolve_left fun c => hax (by rw [c]; exact hx)
    by_contra hne
    rw [hby] at hne
    rcases R2 x (x + y) hx hne (by omega) with c | c
    · rw [add_sub_cancel_left, hby] at c
      exact hne c.symm
    · rw [show n - (x + y) + x = n - y by ring] at c
      exact h2 (hdvd _ (by rw [c]; exact hx))
  -- the multiples of `p` vanish when `p ∤ n`
  have hvanish : ¬p ∣ n → ∀ j, 0 < j → j ≤ H → p ∣ j → b j = 0 := by
    intro hpn
    classical
    set I : ℤ → K := fun j => if p ∣ j ∧ b j ≠ 0 then 1 else 0 with hI
    have hI1 : ∀ j, I j ≠ 0 → p ∣ j ∧ b j ≠ 0 := fun j hj => by
      by_contra c
      exact hj (ite_eq_right c)
    have hIeq : ∀ i j, (p ∣ i ∧ b i ≠ 0 ↔ p ∣ j ∧ b j ≠ 0) → I i = I j := fun i j c => by
      simp only [hI, c]
    have hmono : ∀ x j, a x ≠ 0 → 0 < j → p ∣ j → b (j + x) ≠ 0 → b j = b (j + x) := by
      intro x j hx hj hpj hbj
      have := ha.pos x hx
      have c := R2 x (j + x) hx hbj (by omega)
      rw [add_sub_cancel_right, show n - (j + x) + x = n - j by ring] at c
      refine c.resolve_right fun c => hpn ?_
      have := (hdvd (n - j) (by rw [c]; exact hx)).add hpj
      rwa [sub_add_cancel] at this
    have hwit : ∀ x j, a x ≠ 0 → p ∣ j → b j ≠ 0 → j + x ≤ H → b (j + x) = 0 →
        a (x + j) ≠ 0 := by
      intro x j hx _ hbj hjx hb0
      rcases R1 x j hx hbj (by omega) with c | c
      · rw [c]; exact hx
      · rw [add_comm, hb0] at c
        exact absurd c.symm hbj
    have hnodrop : ∀ x, a x ≠ 0 → ∀ j, p ∣ j → b j ≠ 0 → j + x ≤ H → b (j + x) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x1, hx1, j1, hj1⟩ := hcon
      classical
      obtain ⟨x, ⟨hx, j, hpj, hbj, hjx, hb0⟩, hmin⟩ := Int.exists_least_of_bdd
        (P := fun x => a x ≠ 0 ∧ ∃ j, p ∣ j ∧ b j ≠ 0 ∧ j + x ≤ H ∧ b (j + x) = 0)
        ⟨0, fun z hz => (ha.pos z hz.1).le⟩ ⟨x1, hx1, j1, hj1⟩
      have hx0 := ha.pos x hx
      have hxm := ha.lt x hx
      have hj0 := hb.pos j hbj
      set h' := m - x with hh'
      have hah' : a h' ≠ 0 := ha.sub_ne_zero hx
      have hh'0 := ha.pos h' hah'
      have hnd : ∀ i, p ∣ i → b i ≠ 0 → i + h' ≤ H → b (i + h') ≠ 0 := by
        intro i hpi hbi hih hc
        have hz := hwit h' i hah' hpi hbi hih hc
        have hmz := ha.sub_ne_zero hz
        have hi0 := hb.pos i hbi
        have h1 := ha.pos _ hmz
        have h2 := hmin (m - (h' + i)) ⟨hmz, i, hpi, hbi, by omega, by
          rw [show i + (m - (h' + i)) = x by omega]
          exact dA x hx⟩
        omega
      have hfper : ∀ i, h' < i → i < H + 1 → I i = I (i - h') := by
        intro i hi hiH
        have hph : p ∣ h' := hdvd h' hah'
        refine hIeq _ _ ⟨fun ⟨c1, c2⟩ => ?_, fun ⟨c1, c2⟩ => ?_⟩
        · have c3 := c1.sub hph
          have e := hmono h' (i - h') hah' (by omega) c3 (by rwa [sub_add_cancel])
          rw [sub_add_cancel] at e
          exact ⟨c3, by rwa [e]⟩
        · have c3 := hnd (i - h') c1 c2 (by omega)
          rw [sub_add_cancel] at c3
          exact ⟨by simpa using c1.add hph, c3⟩
      have hrep : ∀ i, 0 < i → i ≤ H → I i = I (rep h' i) := fun i hi hiH =>
        apply_rep_of_period hh'0 hfper hi (by omega)
      have hrot' := rot_eq (x := -x) (f := I) hh'0 (fun r hr hrh hIr => by
        obtain ⟨hpr, hbr⟩ := hI1 r hIr
        set s := rep h' (r + -x) with hs
        have hs0 : 0 < s := rep_pos hh'0
        have hsh : s ≤ h' := rep_le hh'0
        have hsr : rep h' (s + x) = r := by
          rw [hs, rep_add_rep, neg_add_cancel_right, rep_eq_self hr hrh]
        have hpsx : I (s + x) = I r := by
          rw [hrep (s + x) (by omega) (by omega), hsr]
        obtain ⟨c1, c2⟩ := hI1 (s + x) (by rwa [hpsx])
        have c3 : p ∣ s := by simpa using c1.sub (hdvd x hx)
        have e := hmono x s hx hs0 c3 c2
        exact hIeq _ _ ⟨fun _ => ⟨hpr, hbr⟩, fun _ => ⟨c3, by rwa [e]⟩⟩)
      set r := rep h' j with hr
      have hr0 : 0 < r := rep_pos hh'0
      have hrh : r ≤ h' := rep_le hh'0
      have e1 : I (j + x) = I (rep h' (r + x)) := by
        rw [hr, rep_add_rep, hrep (j + x) (by omega) hjx]
      have e2 : I (rep h' (r + x)) = I r := by
        have h1 := hrot' (rep h' (r + x)) (rep_pos hh'0) (rep_le hh'0)
        rwa [rep_add_rep, add_neg_cancel_right, rep_eq_self hr0 hrh, eq_comm] at h1
      have e3 : I j = 1 := ite_eq_left ⟨hpj, hbj⟩
      have e4 : I (j + x) = 0 := ite_eq_right fun c => c.2 hb0
      rw [e1, e2, hr, ← hrep j hj0 (by have := hb.lt j hbj; omega), e3] at e4
      exact one_ne_zero e4
    have hIper : ∀ x ∈ support a, ∀ j, 0 < j → j + x ≤ H → I (j + x) = I j := by
      intro x hx j hj hjx
      refine hIeq _ _ ⟨fun ⟨c1, c2⟩ => ?_, fun ⟨c1, c2⟩ => ?_⟩
      · have c3 : p ∣ j := by simpa using c1.sub (hdvd x hx)
        have e := hmono x j hx hj c3 c2
        exact ⟨c3, by rwa [e]⟩
      · exact ⟨c1.add (hdvd x hx), hnodrop x hx j c1 c2 hjx⟩
    intro j hj hjH hpj
    have h1 := apply_eq_apply_rep (f := I) (A := support a) (M := m) hp hmH
      (fun x hx => ⟨ha.pos x hx, ha.lt x hx⟩) (fun x hx => ha.sub_ne_zero hx) ⟨q, hq⟩ hA hIper
    have e1 : rep p j = rep p q := rep_eq_of_dvd (dvd_sub hpj (hdvd q hq))
    have e2 : I j = I q := by rw [h1 j hj hjH, h1 q hq0 (by omega), e1]
    rw [show I q = 0 from ite_eq_right fun c => c.2 hbq] at e2
    by_contra hbj
    rw [show I j = 1 from ite_eq_left ⟨hpj, hbj⟩] at e2
    exact one_ne_zero e2
  -- vanishing on the two exceptional classes
  have hzero : ¬p ∣ n → ∀ j, 0 < j → p ∣ j ∨ p ∣ n - j → j ≤ H → b j = 0 := by
    intro hpn j hj hc hjH
    rcases hc with hc | hc
    · exact hvanish hpn j hj hjH hc
    rcases lt_or_ge j n with hjn | hjn
    · have h1 := hvanish hpn (n - j) (by omega) (by omega) hc
      rw [hb.odd, neg_eq_zero] at h1
      exact h1
    · exact hb.apply_of_le hjn
  set f : ℤ → K := fun j => if p ∣ j then 0 else b j with hf
  have hfinv : ∀ x ∈ support a, ∀ j, 0 < j → j + x ≤ H → f (j + x) = f j := by
    intro x hx j hj hjx
    have hpx := hdvd x hx
    have hx0 := ha.pos x hx
    by_cases hpj : p ∣ j
    · simp only [hf, ite_eq_left hpj, ite_eq_left (hpj.add hpx)]
    have hpjx : ¬p ∣ j + x := fun c => hpj (by simpa using c.sub hpx)
    simp only [hf, ite_eq_right hpj, ite_eq_right hpjx]
    by_cases hnj : p ∣ n - j
    · have hpn : ¬p ∣ n := fun c => hpj (by
        have := c.sub hnj
        rwa [sub_sub_cancel] at this)
      rw [hzero hpn j hj (Or.inr hnj) (by omega),
        hzero hpn (j + x) (by omega) (Or.inr (by
          rw [show n - (j + x) = n - j - x by ring]
          exact hnj.sub hpx)) hjx]
    rw [add_comm]
    exact hoff x j hx hj (by omega) hpj hnj
  have hfrep := apply_eq_apply_rep (f := f) (A := support a) (M := m) hp hmH
    (fun x hx => ⟨ha.pos x hx, ha.lt x hx⟩) (fun x hx => ha.sub_ne_zero hx) ⟨q, hq⟩ hA hfinv
  set B : ℤ → K := fun i => f (rep p i) with hB
  have hBper : Periodic B p := periodic_rep
  have hfB : ∀ i, 0 < i → i ≤ H → f i = B i := hfrep
  have hbB : ∀ i, 0 < i → i < n → ¬p ∣ i → b i = B i := fun i hi hin hpi => by
    rw [← hfB i hi (by omega)]
    exact (ite_eq_right hpi).symm
  have hBz : ∀ i, p ∣ i → B i = 0 := fun i hi => by
    have e : rep p i = p := by
      rw [rep_eq_of_dvd (k := p) (dvd_sub hi dvd_rfl), rep_eq_self hp le_rfl]
    change f (rep p i) = 0
    rw [e]
    exact ite_eq_left dvd_rfl
  have hbB' : ¬p ∣ n → ∀ i, 0 < i → i < n → b i = B i := by
    intro hpn i hi hin
    by_cases hpi : p ∣ i
    · rw [hBz i hpi, hzero hpn i hi (Or.inl hpi) (by omega)]
    · exact hbB i hi hin hpi
  have hmn : p ∣ n → m ≤ n := by
    intro hpn
    by_contra hc
    have h1 := Int.le_of_dvd (by omega : 0 < m - n) (hpm.sub hpn)
    have hpt : ¬p ∣ n + t := fun c => by
      have := c.sub hpn
      rw [add_sub_cancel_left] at this
      have := Int.le_of_dvd ht0 this
      omega
    have hpt' : ¬p ∣ t := fun c => by
      have := Int.le_of_dvd ht0 c
      omega
    have e : B (n + t) = B t := by
      change f (rep p (n + t)) = f (rep p t)
      rw [rep_eq_of_dvd (k := t) (by rwa [add_sub_cancel_right])]
    rw [← hfB (n + t) (by omega) (by omega), ← hfB t ht0 (by omega)] at e
    simp only [hf, ite_eq_right hpt, ite_eq_right hpt'] at e
    rw [hb.apply_of_le (show n ≤ n + t by omega)] at e
    exact ht e.symm
  refine ⟨hpm, B, ⟨hBper, ?_, ht0, htp, hroom, ht, fun i hi hin h => hbB i hi hin h, hbB',
    fun hpn => ⟨hmn hpn, hBz 0 (dvd_zero p)⟩, fun hnm => ?_⟩⟩
  · refine odd_of_agree hp (by omega) hb.odd hBper (fun i hi hin h _ => hbB i hi hin h) ?_
    intro i hi
    by_cases hpn : p ∣ n
    · have h1 : p ∣ i := hi.elim id fun c => by
        have := hpn.sub c
        rwa [sub_sub_cancel] at this
      rw [hBz i h1, hBz (n - i) (hpn.sub h1), neg_zero]
    have hn0 : B n = 0 := by
      set r := rep p n with hr
      have hr0 : 0 < r := rep_pos hp
      have hrp : r ≤ p := rep_le hp
      have hpr : p ∣ n - r := dvd_sub_rep p n
      have e : B n = B r := by
        change f (rep p n) = f (rep p r)
        rw [rep_eq_of_dvd hpr]
      rw [e, ← hfB r hr0 (by omega)]
      simp only [hf]
      split_ifs with c
      · rfl
      · exact hzero hpn r hr0 (Or.inr hpr) (by omega)
    have hmod : ∀ x y : ℤ, p ∣ x - y → B x = B y := fun x y c => by
      simp only [hB, rep_eq_of_dvd c]
    rcases hi with hi | hi
    · rw [hBz i hi, neg_zero, hmod (n - i) n (by
        rw [sub_sub_cancel_left]; exact hi.neg_right), hn0]
    · rw [hBz (n - i) hi, hmod i n (by
        rw [show i - n = -(n - i) by ring]; exact hi.neg_right), hn0, neg_zero]
  · have hpn : ¬p ∣ n := fun c => by
      have := hmn c
      omega
    refine ⟨fun i hi him => ?_, fun x hx => ⟨dA x hx, by have := hmax x hx; omega⟩⟩
    rw [← hfB i (by omega) (by omega)]
    simp only [hf]
    split_ifs
    · rfl
    · exact hb.apply_of_le hi

/-! ### The lemma -/

/-- The reading whose support minimum is larger: the other list repeats a profile. -/
theorem exists_profile (ha : SkewList a m) (hb : SkewList b n) (hE : LowestEq a b N (m + n))
    (hmN : m ≤ N) (hnN : n ≤ N) {p q t : ℤ} (hp : 0 < p)
    (hA : AddSubgroup.closure (support a) = AddSubgroup.zmultiples p)
    (hq : a q ≠ 0) (hqmin : ∀ x, a x ≠ 0 → q ≤ x)
    (ht : b t ≠ 0) (htmin : ∀ y, b y ≠ 0 → t ≤ y) (htq : t < q) :
    p ∣ m ∧ ∃ B, Profile a b m n p t B := by
  by_cases hdisj : ∀ i, a i = 0 ∨ b i = 0
  · exact profile_of_disjoint ha hb hE hmN hnN hdisj hp hA hq hqmin ht htmin htq
  push Not at hdisj
  obtain ⟨i, hai, hbi⟩ := hdisj
  have hane : a ≠ 0 := fun h => hq (by rw [h]; rfl)
  have hbne : b ≠ 0 := fun h => ht (by rw [h]; rfl)
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · have hbm : b m ≠ 0 := by
      rwa [← apply_eq_of_degree_lt ha hb hE hmn hnN hai]
    obtain ⟨hpm, t', B, hP, hlow, -⟩ := profile_of_degree_lt ha hb hE hmn hnN hbm hane hp hA
    have htt : t' = t := by
      have h1 := htmin t' hP.apply_t
      refine le_antisymm ?_ h1
      by_contra h
      exact ht (hlow t (hb.pos t ht) (by omega))
    exact ⟨hpm, B, htt ▸ hP⟩
  · subst hmn
    have h := hE i (m - i) m (ha.pos i hai).le (by have := ha.lt i hai; omega)
      (by have := ha.lt i hai; omega) (by have := ha.pos i hai; omega)
      (by have := ha.pos i hai; have := ha.lt i hai; omega) hmN (by ring)
    rw [ha.odd, ha.apply_of_le le_rfl, hb.apply_of_le le_rfl, hb.odd] at h
    have h2 : (2 : K) * (a i * b i) = 0 := by linear_combination -h
    exact absurd ((mul_eq_zero.1 h2).resolve_left two_ne_zero) (mul_ne_zero hai hbi)
  · have han : a n ≠ 0 := by
      have hE' : LowestEq b a N (n + m) := by
        rw [add_comm]
        exact hE.symm
      rwa [← apply_eq_of_degree_lt hb ha hE' hmn hmN hbi]
    obtain ⟨d, hd⟩ := Int.subgroup_cyclic (AddSubgroup.closure (support b))
    rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hd
    have hd0 : (0 : ℤ) < d.natAbs := by
      have h1 : t ∈ AddSubgroup.zmultiples (d.natAbs : ℤ) := hd ▸ AddSubgroup.subset_closure ht
      obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.1 h1
      have := hb.pos t ht
      refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_)
      rw [c, Nat.cast_zero, zero_mul] at hk
      omega
    have hE' : LowestEq b a N (n + m) := by
      rw [add_comm]
      exact hE.symm
    obtain ⟨-, t', B, hP, hlow, hgt⟩ := profile_of_degree_lt hb ha hE' hmn hmN han hbne hd0 hd
    have h1 := hgt t ht
    have h2 : q ≤ t' := hqmin t' hP.apply_t
    omega

/-- **`lem:lowest`**, first assertion: the two support minima are distinct. -/
theorem lowest_minima_ne (ha : SkewList a m) (hb : SkewList b n) (hE : LowestEq a b N (m + n))
    (hmN : m ≤ N) (hnN : n ≤ N) {q t : ℤ} (hq : a q ≠ 0) (hqmin : ∀ x, a x ≠ 0 → q ≤ x)
    (ht : b t ≠ 0) (htmin : ∀ y, b y ≠ 0 → t ≤ y) : q ≠ t := by
  rintro rfl
  have hane : a ≠ 0 := fun h => hq (by rw [h]; rfl)
  have hbne : b ≠ 0 := fun h => ht (by rw [h]; rfl)
  have hbm : ∀ {a b : ℤ → K} {m n : ℤ}, SkewList a m → SkewList b n → LowestEq a b N (m + n) →
      n ≤ N → m < n → a ≠ 0 → ∀ {x}, a x ≠ 0 → b x ≠ 0 → (∀ y, a y ≠ 0 → x ≤ y) →
      (∀ y, b y ≠ 0 → x ≤ y) → False := by
    intro a b m n ha hb hE hnN hmn hane x hax hbx hamin hbmin
    have hbm : b m ≠ 0 := by
      rwa [← apply_eq_of_degree_lt ha hb hE hmn hnN hax]
    obtain ⟨d, hd⟩ := Int.subgroup_cyclic (AddSubgroup.closure (support a))
    rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hd
    have hd0 : (0 : ℤ) < d.natAbs := by
      have h1 : x ∈ AddSubgroup.zmultiples (d.natAbs : ℤ) := hd ▸ AddSubgroup.subset_closure hax
      obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.1 h1
      have := ha.pos x hax
      refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_)
      rw [c, Nat.cast_zero, zero_mul] at hk
      omega
    obtain ⟨-, t', B, hP, -, hgt⟩ := profile_of_degree_lt ha hb hE hmn hnN hbm hane hd0 hd
    have h1 := hgt x hax
    have h2 := hbmin t' hP.apply_t
    omega
  by_cases hdisj : ∀ i, a i = 0 ∨ b i = 0
  · exact (hdisj q).elim hq ht
  push Not at hdisj
  obtain ⟨i, hai, hbi⟩ := hdisj
  have hE' : LowestEq b a N (n + m) := by
    rw [add_comm]
    exact hE.symm
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact hbm ha hb hE hnN hmn hane hq ht hqmin htmin
  · subst hmn
    have h := hE i (m - i) m (ha.pos i hai).le (by have := ha.lt i hai; omega)
      (by have := ha.lt i hai; omega) (by have := ha.pos i hai; omega)
      (by have := ha.pos i hai; have := ha.lt i hai; omega) hmN (by ring)
    rw [ha.odd, ha.apply_of_le le_rfl, hb.apply_of_le le_rfl, hb.odd] at h
    have h2 : (2 : K) * (a i * b i) = 0 := by linear_combination -h
    exact absurd ((mul_eq_zero.1 h2).resolve_left two_ne_zero) (mul_ne_zero hai hbi)
  · exact hbm hb ha hE' hmN hmn hbne ht hq htmin hqmin

end SkewExistenceAyb
