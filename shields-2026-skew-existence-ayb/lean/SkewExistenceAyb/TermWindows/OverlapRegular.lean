/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapCosts

/-!
# The regular steps at `H < t`

The paragraph after `eq:overlap-shift` in `subsec:later-measure`: at a cost `s = H - δ + γ ≠ t`,
`B^β = tabX X n H s`, `β = γ - δ = s - H`, has the step `p` at every start `i` off `H` and `-β`
modulo `p` on the interval `-e ≤ i`, `i + p ≤ n`, `i + p ≤ K + e`, where `K = n - β`.

* `Cycle` : the current-cost data beyond `Signed`: the carrier `C` as a cycle of least period `L`;
* `Cycle.delta_zero` : `Δ_0 = 0` for `β ≠ 0`, from the start `n - p - t` and `j = 0`;
* `Cycle.active_step` : starts with either level `C_i`, `C_{i+β}` active;
* `Cycle.regular_step` : all regular starts;
* `Cycle.regular_multiple` : the steps by multiples of `p`;
* `cycle_witness`, `regular_witness` : all premises at `s = 6 > R = 5` on the tables of
  `signed_witness`.

The periods of the earlier costs stay premises (`ih`, `Cper`, `Bper`).
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal

variable {K : Type*} [Field K]

/-- The data of `subsec:later-measure` used at the current cost: the pivot `C_t`, and `C` on
`[0, n]` as a cycle `F` of least period `L`. -/
structure Cycle (X Y : ℕ → ℕ → K) (n e H δ d t p L : ℕ) (f : ZMod d → K) (F : ZMod L → K) :
    Prop extends Signed X Y n e H δ d t p L f where
  tL : t + e < L
  big : 3 * p ≤ n - H
  pivot : tabC Y n 0 t ≠ 0
  cycle : ∀ x : ℕ, x ≤ n → tabC Y n 0 x = F x
  least : ∀ a : ZMod L, (∀ x, F x = F (x - a)) → a = 0

/-- The periods of the earlier costs `0 < z ≤ γ`: the band support, the `p`-period of `C^z` on its
padded interval `[-e, n - z + e]` and at the negative starts, and a `p`-periodic completion of
`B^{s-z}` on its padded interval, off its two axes. -/
structure Earlier (X Y : ℕ → ℕ → K) (n e H δ d t p s γ : ℕ) : Prop where
  ih : ∀ z ≤ γ, BandAt Y n d t z
  Cper : ∀ z, 0 < z → z ≤ γ → d ∣ z → ∀ x : ℤ, -(e : ℤ) ≤ x → x + p ≤ n →
    x < 0 ∨ x + p + z ≤ (n : ℤ) + e → tabC Y n z (x + p) = tabC Y n z x
  Bper : ∀ z, 0 < z → z ≤ γ → d ∣ z → ∃ B : ℤ → K, Function.Periodic B p ∧
    ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ n → x ≤ (n : ℤ) + δ - γ + z + e → x ≠ z + δ - γ → x ≠ n →
      B x = tabX X n H (s - z) x

namespace Cycle

variable {X Y : ℕ → ℕ → K} {n e H δ d t p L s γ : ℕ} {f : ZMod d → K} {F : ZMod L → K}

/-- The carrier vanishes below the lag, at negative positions too. -/
theorem C_low (S : Cycle X Y n e H δ d t p L f F) {x : ℤ} (h : x < t) : tabC Y n 0 x = 0 := by
  unfold tabC zent
  split_ifs with c
  swap
  · rfl
  rw [S.band.Y_skew, S.below _ (by omega), neg_zero]

/-- The leading list `C` moves by multiples of `p`. -/
theorem C_mul (S : Cycle X Y n e H δ d t p L f F) {x : ℤ} (x0 : -(e : ℤ) ≤ x) (k : ℕ)
    (h : x + k * p ≤ n) : tabC Y n 0 (x + k * p) = tabC Y n 0 x := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_mul, add_zero]
  | succ k ih =>
    have e1 : x + ((k + 1 : ℕ) : ℤ) * p = x + k * p + p := by push_cast; ring
    have k0 : 0 ≤ (k : ℤ) * p := by positivity
    rw [e1] at h ⊢
    rw [S.C_period _ (by omega) h, ih (by omega)]

/-- The size relations used below. -/
theorem sizes (S : Cycle X Y n e H δ d t p L f F) :
    e < d ∧ δ + e < H ∧ H < t ∧ t + e < L ∧ L ≤ p ∧ 3 * p + H ≤ n ∧ δ + e < d ∧ d ∣ t := by
  have tL := S.tL
  have big := S.big
  have R := S.R_gt
  have Ht := S.Ht
  have width := S.band.width
  have Hp := S.H_p
  have Lp : L ≤ p := Nat.le_of_dvd (by have := S.e_p; omega) S.L_p
  exact ⟨by omega, R, Ht, tL, Lp, by omega, by omega, S.band.d_t⟩

/-- **`Δ_0 = 0` for `β ≠ 0`.**  At the start `n - p - t` and `j = 0` the levels are `-C_t` and
`0`: `C_{t-β}` vanishes below the lag for `β > 0` and off `d` for `β < 0`. -/
theorem delta_zero (S : Cycle X Y n e H δ d t p L f F) (hs : s = H - δ + γ) (st : s ≤ t + e)
    (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ) (β0 : γ ≠ δ) :
    tabX X n H s (0 + p) = tabX X n H s 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  -- the other level is inactive
  have Ck : tabC Y n 0 ((t : ℤ) - (γ - δ)) = 0 := by
    rcases lt_or_gt_of_ne β0 with neg | pos
    swap
    · exact S.C_low (by omega)
    by_contra c
    have h := ((E.ih 0 (Nat.zero_le _)).1 (Nat.zero_le _) _ c).1
    have h1 := h.sub (Int.natCast_dvd_natCast.2 dt)
    rw [show (t : ℤ) - (γ - δ) - t = (δ : ℤ) - γ by ring] at h1
    have := Int.le_of_dvd (by omega) h1
    omega
  -- `Δ` is symmetric, so it suffices to know it at `0` through the pair `(n - p - t, 0)`
  have Ci : tabC Y n 0 ((n : ℤ) - p - t) = -tabC Y n 0 t := by
    rw [S.band.V_skew 0, show (n : ℤ) - (0 : ℕ) - (n - p - t) = t + p by push_cast; ring,
      S.C_period t (by omega) (by omega)]
  have land : tabC Y n 0 ((n : ℤ) - p - t + 0 + (γ - δ)) = 0 := by
    rw [S.band.V_skew 0, show (n : ℤ) - (0 : ℕ) - (n - p - t + 0 + (γ - δ))
      = t - (γ - δ) + p by push_cast; ring, S.C_period _ (by omega) (by omega), Ck, neg_zero]
  have C0 : tabC Y n 0 0 = 0 := S.C_low (by omega)
  have pZ : ∀ y : ℤ, -(p : ℤ) < y → y < p → y ≠ 0 → ¬(p : ℤ) ∣ y := fun y y1 y2 y0 c =>
    y0 (Int.eq_zero_of_abs_lt_dvd c (abs_lt.2 ⟨y1, y2⟩))
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  have oi : ¬(p : ℤ) ∣ (n : ℤ) - p - t - H := fun c => by
    have h := (pm.sub (dvd_refl (p : ℤ))).sub c
    rw [show (n : ℤ) - H - p - (n - p - t - H) = t by ring] at h
    exact pZ t (by omega) (by omega) (by omega) h
  have oj : ¬(p : ℤ) ∣ (0 : ℤ) - H := pZ _ (by omega) (by omega) (by omega)
  have ok : ¬(p : ℤ) ∣ (t : ℤ) - (γ - δ) - H :=
    pZ _ (by omega) (by omega) (by omega)
  have P := S.toSigned.overlap_shift hs st E.ih E.Cper E.Bper (i := (n : ℤ) - p - t) (j := 0)
    (k := (t : ℤ) - (γ - δ)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by ring) (by omega) oi oj ok
  rw [C0, land, Ci, sub_self, zero_mul, sub_zero] at P
  exact sub_eq_zero.1 ((mul_eq_zero.1 P.symm).resolve_left (neg_ne_zero.2 S.pivot))

/-- **Starts with an active level.**  If `C_i` or `C_{i+β}` is not zero, the step at the regular
start `i` vanishes: by the zero test `j = 0`, after a reflection in the first case. -/
theorem active_step (S : Cycle X Y n e H δ d t p L f F) (hs : s = H - δ + γ) (st : s ≤ t + e)
    (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ) {i : ℤ} (i0 : -(e : ℤ) ≤ i)
    (i1 : i + p ≤ n) (i2 : i + p ≤ (n : ℤ) + δ - γ + e) (oH : ¬(p : ℤ) ∣ i - H)
    (oβ : ¬(p : ℤ) ∣ i + (γ - δ))
    (active : tabC Y n 0 i ≠ 0 ∨ tabC Y n 0 (i + (γ - δ)) ≠ 0) :
    tabX X n H s (i + p) = tabX X n H s i := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  have C0 : tabC Y n 0 0 = 0 := S.C_low (by omega)
  -- the zero test
  have zero : ∀ i : ℤ, -(e : ℤ) ≤ i → i + p ≤ n → i + p ≤ (n : ℤ) + δ - γ + e →
      ¬(p : ℤ) ∣ i - H → ¬(p : ℤ) ∣ i + (γ - δ) → tabC Y n 0 (i + (γ - δ)) ≠ 0 →
      tabX X n H s (i + p) = tabX X n H s i := by
    intro i i0 i1 i2 oH oβ level
    have land : (t : ℤ) ≤ i + (γ - δ) := by
      by_contra c
      exact level (S.C_low (by omega))
    have oj : ¬(p : ℤ) ∣ (0 : ℤ) - H := fun c => by
      have := Int.eq_zero_of_abs_lt_dvd c (by rw [abs_lt]; omega)
      omega
    have ok : ¬(p : ℤ) ∣ (n : ℤ) + δ - γ - p - i - H := fun c => oβ <| by
      have h := (pm.sub (dvd_refl (p : ℤ))).sub c
      rwa [show (n : ℤ) - H - p - (n + δ - γ - p - i - H) = i + (γ - δ) by ring] at h
    have P := S.toSigned.overlap_shift hs st E.ih E.Cper E.Bper (i := i) (j := 0)
      (k := (n : ℤ) + δ - γ - p - i) i0 i1 (by omega) (by omega) (by omega) (by omega)
      (by ring) (by omega) oH oj ok
    rw [C0, add_zero, zero_sub] at P
    have rhs : (tabC Y n 0 i - tabC Y n 0 (i + (γ - δ))) * (tabX X n H s (0 + p)
        - tabX X n H s 0) = 0 := by
      by_cases β0 : γ = δ
      · rw [show i + ((γ : ℤ) - δ) = i by omega, sub_self, zero_mul]
      · rw [S.delta_zero hs st ne E β0, sub_self, mul_zero]
    rw [rhs] at P
    exact sub_eq_zero.1 ((mul_eq_zero.1 P).resolve_left (neg_ne_zero.2 level))
  rcases eq_or_ne (tabC Y n 0 (i + (γ - δ))) 0 with blank | level
  swap
  · exact zero i i0 i1 i2 oH oβ level
  have level := active.resolve_right (not_not.2 blank)
  have ti : (t : ℤ) ≤ i := by
    by_contra c
    exact level (S.C_low (by omega))
  -- reflect: `i' = K - p - i`
  set i' : ℤ := (n : ℤ) + δ - γ - p - i with hi'
  have Ci : tabC Y n 0 (i' + (γ - δ)) = -tabC Y n 0 i := by
    rw [S.band.V_skew 0, show (n : ℤ) - (0 : ℕ) - (i' + (γ - δ)) = i + p by omega,
      S.C_period i i0 i1]
  have oH' : ¬(p : ℤ) ∣ i' - H := fun c => oβ <| by
    have h := (pm.sub (dvd_refl (p : ℤ))).sub c
    rwa [show (n : ℤ) - H - p - (i' - H) = i + (γ - δ) by omega] at h
  have oβ' : ¬(p : ℤ) ∣ i' + (γ - δ) := fun c => oH <| by
    have h := (pm.sub (dvd_refl (p : ℤ))).sub c
    rw [show (n : ℤ) - H - p - (i' + (γ - δ)) = i - H by omega] at h
    exact h
  have step := zero i' (by omega) (by omega) (by omega) oH' oβ' (by
    rw [Ci]
    exact neg_ne_zero.2 level)
  have Z1 := S.band.Z_skew γ (i' + p)
  have Z2 := S.band.Z_skew γ i'
  have conv : ∀ y : ℤ, tabX X n δ γ y = tabX X n H s y := fun y => by
    have := S.band.δ_le
    unfold tabX
    congr 1
    omega
  rw [conv, conv, show (n : ℤ) + δ - γ - (i' + p) = i by omega] at Z1
  rw [conv, conv, show (n : ℤ) + δ - γ - i' = i + p by omega] at Z2
  linear_combination step - Z1 + Z2

/-- **The moved active level.**  For `a ≠ 0` there is an active `j ∈ [t, L + H - t]` at which the
cycle moves under `a`, with landing off zero. -/
theorem exists_moved [CharZero K] (S : Cycle X Y n e H δ d t p L f F) {a : ZMod L} (a0 : a ≠ 0) :
    ∃ j : ℕ, j < L ∧ t ≤ j ∧ j + t ≤ L + H ∧ tabC Y n 0 j = F j ∧
      F (j : ZMod L) ≠ F ((j : ZMod L) + a) ∧ (j : ZMod L) + a ≠ 0 ∧ F (j : ZMod L) ≠ 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have : NeZero L := ⟨by omega⟩
  have Lm : (L : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 (S.L_p.trans S.p_m)
    rwa [Nat.cast_sub (by omega)] at this
  -- the cycle is odd about `H`
  have cn : (n : ZMod L) = H := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Lm
    push_cast at h
    exact sub_eq_zero.1 h
  have odd : ∀ x : ZMod L, F (H - x) = -F x := by
    intro x
    have xv := ZMod.val_lt x
    have h := S.band.V_skew 0 (x.val : ℤ)
    have nx : x.val ≤ n := by omega
    rw [S.cycle _ nx, show (n : ℤ) - (0 : ℕ) - x.val = ((n - x.val : ℕ) : ℤ) by
      rw [Nat.cast_sub nx]; push_cast; ring, S.cycle _ (Nat.sub_le _ _), Nat.cast_sub nx, cn,
      ZMod.natCast_zmod_val] at h
    rw [h, neg_neg]
  obtain ⟨x, x0, xa, xne⟩ := exists_loss (f := F) (δ := (H : ZMod L)) (i := a) odd (by
    by_contra c
    exact a0 (S.least a fun x => by_contra fun h => c ⟨x, h⟩))
  set y : ZMod L := H - x with hy
  have Fy : F y ≠ 0 := by
    rw [hy, odd]
    exact neg_ne_zero.2 x0
  have moved : F y ≠ F (y + a) := by
    rw [show y + a = H - (x - a) by rw [hy]; ring, hy, odd, odd]
    exact fun h => xa (neg_injective h)
  have off : y + a ≠ 0 := fun c => xne (by
    rw [hy] at c
    linear_combination -c)
  -- its representative
  set j : ℕ := y.val with hj
  have jL : j < L := ZMod.val_lt y
  have jy : (j : ZMod L) = y := ZMod.natCast_zmod_val y
  have Cj : tabC Y n 0 j = F y := by rw [S.cycle _ (by omega), jy]
  have tj : t ≤ j := by
    by_contra c
    exact Fy (by rw [← Cj, S.C_low (by omega)])
  have jup : j + t ≤ L + H := by
    by_contra c
    have h1 : L + H - j < t := by omega
    have h2 := S.C_low (x := ((L + H - j : ℕ) : ℤ)) (by exact_mod_cast h1)
    rw [S.cycle _ (by omega), Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
      zero_add, jy, odd] at h2
    exact Fy (neg_eq_zero.1 h2)
  refine ⟨j, jL, tj, jup, ?_, ?_, ?_, ?_⟩ <;> rw [jy]
  exacts [Cj, moved, off, Fy]

/-- **Every regular step.**  At two blank levels take the reflection with `L ∤ i + β` and enough
room, then an active `j ∈ [t, L + H - t]` moved by `i + β` with landing off `L`. -/
theorem regular_step [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (hs : s = H - δ + γ)
    (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ) {i : ℤ}
    (i0 : -(e : ℤ) ≤ i) (i1 : i + p ≤ n) (i2 : i + p ≤ (n : ℤ) + δ - γ + e)
    (oH : ¬(p : ℤ) ∣ i - H) (oβ : ¬(p : ℤ) ∣ i + (γ - δ)) :
    tabX X n H s (i + p) = tabX X n H s i := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have L0 : 0 < L := by omega
  have : NeZero L := ⟨by omega⟩
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  have Lp' : (L : ℤ) ∣ p := Int.natCast_dvd_natCast.2 S.L_p
  have Lm : (L : ℤ) ∣ (n : ℤ) - H := Lp'.trans pm
  -- the choice of the reflection
  have main : ∀ i : ℤ, -(e : ℤ) ≤ i → i + p ≤ n → i + p ≤ (n : ℤ) + δ - γ + e →
      ¬(p : ℤ) ∣ i - H → ¬(p : ℤ) ∣ i + (γ - δ) → ¬(L : ℤ) ∣ i + (γ - δ) →
      (L : ℤ) + H - t - e ≤ (n : ℤ) + δ - γ - p - i →
      tabX X n H s (i + p) = tabX X n H s i := by
    intro i i0 i1 i2 oH oβ oL room
    by_cases act : tabC Y n 0 i ≠ 0 ∨ tabC Y n 0 (i + (γ - δ)) ≠ 0
    · exact S.active_step hs st ne E i0 i1 i2 oH oβ act
    rw [not_or, not_not, not_not] at act
    obtain ⟨Ci, Cib⟩ := act
    set a : ZMod L := ((i + (γ - δ) : ℤ) : ZMod L) with ha
    have a0 : a ≠ 0 := fun c => oL ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 c)
    obtain ⟨j, jL, tj, jup, Cj, moved, off, Fj⟩ := S.exists_moved a0
    have land0 : 0 ≤ i + j + (γ - δ) := by omega
    have landn : i + j + (γ - δ) ≤ n := by omega
    have Cland : tabC Y n 0 (i + j + (γ - δ)) = F ((j : ZMod L) + a) := by
      have h := S.cycle (i + j + (γ - δ)).toNat (by omega)
      rw [Int.toNat_of_nonneg land0] at h
      rw [h, ← Int.cast_natCast, Int.toNat_of_nonneg land0]
      congr 1
      rw [ha]
      push_cast
      ring
    have oj : ¬(p : ℤ) ∣ (j : ℤ) - H := fun c => by
      have := Int.le_of_dvd (by omega) c
      omega
    have ok : ¬(p : ℤ) ∣ (n : ℤ) + δ - γ - p - i - j - H := fun c => by
      have h := (pm.sub (dvd_refl (p : ℤ))).sub c
      rw [show (n : ℤ) - H - p - (n + δ - γ - p - i - j - H) = i + j + (γ - δ) by ring] at h
      have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Lp'.trans h)
      apply off
      rw [← h', ha]
      push_cast
      ring
    have P := S.toSigned.overlap_shift hs st E.ih E.Cper E.Bper (i := i) (j := j)
      (k := (n : ℤ) + δ - γ - p - i - j) i0 i1 (by omega) (by omega) (by omega) (by omega)
      (by ring) (by omega) oH oj ok
    rw [Ci, Cj, Cland, zero_sub] at P
    -- the second product vanishes
    have rhs : -F ((j : ZMod L) + a) * (tabX X n H s ((j : ℤ) + p) - tabX X n H s j) = 0 := by
      by_cases c : (p : ℤ) ∣ (j : ℤ) + (γ - δ)
      · obtain ⟨k, hk⟩ := c
        have k0 : 0 ≤ k := by
          by_contra h
          have : (p : ℤ) * k < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
          omega
        have e1 : i + j + (γ - δ) = i + (k.toNat : ℕ) * (p : ℤ) := by
          rw [Int.toNat_of_nonneg k0, mul_comm, ← hk]
          ring
        rw [← Cland, e1, S.C_mul i0 _ (by omega), Ci, neg_zero, zero_mul]
      · rw [S.active_step hs st ne E (i := (j : ℤ)) (by omega) (by omega) (by omega) oj c
          (Or.inl (by rwa [Cj])), sub_self, mul_zero]
    rw [rhs] at P
    exact sub_eq_zero.1 ((mul_eq_zero.1 P).resolve_left (sub_ne_zero.2 moved))
  set i' : ℤ := (n : ℤ) + δ - γ - p - i with hi'
  -- the other start
  have other : -(δ : ℤ) + γ + i ≥ 0 → -(e : ℤ) ≤ i' → ¬(L : ℤ) ∣ i' + (γ - δ) →
      (L : ℤ) + H - t - e ≤ i → tabX X n H s (i + p) = tabX X n H s i := by
    intro fit low oL room
    have oH' : ¬(p : ℤ) ∣ i' - H := fun c => oβ <| by
      have h := (pm.sub (dvd_refl (p : ℤ))).sub c
      rwa [show (n : ℤ) - H - p - (i' - H) = i + (γ - δ) by omega] at h
    have oβ' : ¬(p : ℤ) ∣ i' + (γ - δ) := fun c => oH <| by
      have h := (pm.sub (dvd_refl (p : ℤ))).sub c
      rw [show (n : ℤ) - H - p - (i' + (γ - δ)) = i - H by omega] at h
      exact h
    have step := main i' low (by omega) (by omega) oH' oβ' oL (by omega)
    have Z1 := S.band.Z_skew γ (i' + p)
    have Z2 := S.band.Z_skew γ i'
    have conv : ∀ y : ℤ, tabX X n δ γ y = tabX X n H s y := fun y => by
      have := S.band.δ_le
      unfold tabX
      congr 1
      omega
    rw [conv, conv, show (n : ℤ) + δ - γ - (i' + p) = i by omega] at Z1
    rw [conv, conv, show (n : ℤ) + δ - γ - i' = i + p by omega] at Z2
    linear_combination step - Z1 + Z2
  -- the two shifts add up to `s` modulo `L`
  have both : (L : ℤ) ∣ i + (γ - δ) → ¬(L : ℤ) ∣ i' + (γ - δ) := by
    intro c c'
    have h := (c.add c').sub (Lm.sub Lp')
    rw [show i + ((γ : ℤ) - δ) + (i' + (γ - δ)) - ((n : ℤ) - H - p) = H - δ + γ by omega] at h
    have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
    omega
  have large : (L : ℤ) ∣ i + (γ - δ) → (L : ℤ) - (γ - δ) ≤ i := by
    intro c
    have z : i + ((γ : ℤ) - δ) ≠ 0 := fun h => oβ (h ▸ dvd_zero _)
    have pos : 0 < i + ((γ : ℤ) - δ) := by
      by_contra h
      exact z (Int.eq_zero_of_abs_lt_dvd c (by rw [abs_lt]; omega))
    have := Int.le_of_dvd pos c
    omega
  by_cases oL : (L : ℤ) ∣ i + (γ - δ)
  · have := large oL
    exact other (by omega) (by omega) (both oL) (by omega)
  by_cases room : (L : ℤ) + H - t - e ≤ (n : ℤ) + δ - γ - p - i
  · exact main i i0 i1 i2 oH oβ oL room
  -- `i` is the larger start
  by_cases oL' : (L : ℤ) ∣ i' + (γ - δ)
  · -- then the smaller start `i'` is at least `L - β`, so `i` has room
    have z : i' + ((γ : ℤ) - δ) ≠ 0 := fun h => oH <| by
      have h1 := pm.sub (dvd_refl (p : ℤ))
      rwa [show (n : ℤ) - H - p = i - H by omega] at h1
    have pos : 0 < i' + ((γ : ℤ) - δ) := by
      by_contra h
      exact z (Int.eq_zero_of_abs_lt_dvd oL' (by rw [abs_lt]; omega))
    have := Int.le_of_dvd pos oL'
    omega
  exact other (by omega) (by omega) oL' (by omega)

/-- **The steps by multiples of `p`** on the same interval. -/
theorem regular_multiple [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (hs : s = H - δ + γ)
    (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ) {y : ℤ} {x : ℕ}
    (px : p ∣ x) (y0 : -(e : ℤ) ≤ y) (y1 : y + x ≤ n) (y2 : y + x ≤ (n : ℤ) + δ - γ + e)
    (oH : ¬(p : ℤ) ∣ y - H) (oβ : ¬(p : ℤ) ∣ y + (γ - δ)) :
    tabX X n H s (y + x) = tabX X n H s y := by
  obtain ⟨k, rfl⟩ := px
  induction k with
  | zero => rw [mul_zero, Nat.cast_zero, add_zero]
  | succ k ih =>
    have e1 : y + ((p * (k + 1) : ℕ) : ℤ) = y + (p * k : ℕ) + p := by push_cast; ring
    rw [e1] at y1 y2 ⊢
    have pk : (p : ℤ) ∣ ((p * k : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (dvd_mul_right p k)
    have oH' : ¬(p : ℤ) ∣ y + (p * k : ℕ) - H := fun c => oH (by
      have h := c.sub pk
      rwa [show y + ((p * k : ℕ) : ℤ) - H - (p * k : ℕ) = y - H by ring] at h)
    have oβ' : ¬(p : ℤ) ∣ y + (p * k : ℕ) + (γ - δ) := fun c => oβ (by
      have h := c.sub pk
      rwa [show y + ((p * k : ℕ) : ℤ) + (γ - δ) - (p * k : ℕ) = y + (γ - δ) by ring] at h)
    rw [S.regular_step hs st ne E (by omega) y1 y2 oH' oβ', ih (by omega) (by omega)]

end Cycle

open SignedWitness in
/-- **Non-vacuity of the current-cost data**, on the tables of `signed_witness`. -/
theorem cycle_witness : Cycle X Y 65 1 5 0 5 10 20 20 SkewExistenceAyb.Terminal.Witness.f
    (fun x : ZMod 20 => if x = 10 then 1 else if x = 15 then -1 else 0) := by
  have C : ∀ x : ℕ, x ≤ 65 → tabC Y 65 0 x = c x := by
    intro x hx
    unfold tabC zent
    rw [ite_eq_left (by omega), show ((65 : ℕ) - (x : ℤ)).toNat = 65 - x by omega,
      show ((x : ℤ) + (0 : ℕ)).toNat = x by omega]
    exact ite_eq_left (by omega)
  refine
    { toSigned := signed_witness.1
      tL := by omega
      big := by omega
      pivot := by
        rw [show ((10 : ℕ) : ℤ) = (10 : ℕ) from rfl, C 10 (by omega)]
        decide
      cycle := fun x hx => by
        have key : ∀ x < 66, c x
            = if (x : ZMod 20) = 10 then 1 else if (x : ZMod 20) = 15 then -1 else 0 := by
          decide +kernel
        rw [C x hx]
        exact key x (by omega)
      least := by decide +kernel }

open SignedWitness in
/-- **Non-vacuity of the whole step**: at `s = 6 > R = 5` all premises of
`Cycle.regular_step` hold on the same tables, at the start `0`. -/
theorem regular_witness : Earlier X Y 65 1 5 0 5 10 20 6 1 ∧
    tabX X 65 5 6 (0 + (20 : ℕ)) = tabX X 65 5 6 0 := by
  have E : Earlier X Y 65 1 5 0 5 10 20 6 1 := by
    have one : ∀ i : ℤ, tabC Y 65 1 i = 0 := by
      intro i
      unfold tabC zent
      split_ifs
      swap
      · rfl
      exact ite_eq_right (by omega)
    have grid : ∀ i : ℤ, tabC Y 65 0 i ≠ 0 → (5 : ℤ) ∣ i := by
      intro i h
      unfold tabC zent at h
      split_ifs at h with k
      swap
      · exact absurd rfl h
      unfold Y LagWitness.tab at h
      split_ifs at h with k'
      swap
      · exact absurd rfl h
      unfold c at h
      split_ifs at h <;> first | omega | exact absurd rfl h
    refine ⟨fun z hz => ?_, fun z z0 z1 dz => by omega, fun z z0 z1 dz => by omega⟩
    refine ⟨fun _ i h => ?_, fun a => by omega⟩
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · exact ⟨grid i h, by simpa using grid i h⟩
    · exact absurd (one i) h
  refine ⟨E, cycle_witness.regular_step (by omega) (by omega) (by omega) E (by omega) (by omega)
    (by omega) (by omega) (by omega)⟩

end SkewExistenceAyb.TermWindows
