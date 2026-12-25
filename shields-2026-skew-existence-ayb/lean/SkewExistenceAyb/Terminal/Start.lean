/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.FirstFull

/-!
# The identity below the projected end

`eq:projected-full`, the identity in the shifted coordinates of `subsec:projected-start`, and the
equal-center case of `eq:projected-start`.

Here `V_i^u = Y'_{n-i, i+u}` (`tabC Y n u i`), `Z_i^r = X'_{n-i, i-δ+r}` (`tabX X n δ r i`) and
`X_i(y) = X'_{n-i, i+y-H}` (`tabX X n H y i`).
-/

namespace SkewExistenceAyb.Terminal

open Finset SkewExistenceAyb

variable {K : Type*} [Field K]

/-- The cyclic sum over three sites. -/
def cyc (F : ℤ → ℤ → ℤ → K) (i j l : ℤ) : K := F i j l + F j l i + F l i j

/-- **`eq:projected-full`.**  With `a = -δ`, `R = H + a`, and `i + j + l = n + δ - s`, the
polarized identity reads
`∑_cyc (∑_{u ≤ s} V_i^u (Z_j^{s-u} + Z_l^{s-u}) + ∑_{y < R} X_i(y) (V_j^{R+s-y} + V_l^{R+s-y}))
= 0`. -/
theorem projected_full {X Y : ℕ → ℕ → K} (hX : ∀ i j, X i j = -X j i)
    (hY : ∀ i j, Y i j = -Y j i) {n e H δ s : ℕ} (hδ : δ ≤ H)
    (hXlow : ∀ i j, i + j < n - H → X i j = 0) (hYlow : ∀ i j, i + j < n → Y i j = 0)
    (pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
      (∑ p ∈ range (β + 1), X α p * Y (β - p) γ + ∑ p ∈ range (α + 1), X p β * Y γ (α - p))
        + (∑ p ∈ range (γ + 1), X β p * Y (γ - p) α
          + ∑ p ∈ range (β + 1), X p γ * Y α (β - p))
        + (∑ p ∈ range (α + 1), X γ p * Y (α - p) β
          + ∑ p ∈ range (γ + 1), X p α * Y β (γ - p)) = 0)
    {i j l : ℤ} (hi : -(e : ℤ) ≤ i) (hi' : i ≤ n) (hj : -(e : ℤ) ≤ j) (hj' : j ≤ n)
    (hl : -(e : ℤ) ≤ l) (hl' : l ≤ n) (sum : i + j + l = n + δ - s) :
    cyc (fun i j l =>
      (∑ u ∈ range (s + 1), tabC Y n u i * (tabX X n δ (s - u) j + tabX X n δ (s - u) l))
        + ∑ y ∈ range (H - δ),
            tabX X n H y i * (tabC Y n (H - δ + s - y) j + tabC Y n (H - δ + s - y) l))
      i j l = 0 := by
  have G := graded_identity (w := H - δ + s) hX hY hXlow hYlow pol hi hi' hj hj' hl hl'
    (by omega)
  simp only at G
  set w := H - δ + s with hw
  -- the two landings are reflections of each other
  have refl : ∀ i j l : ℤ, i + j + l = n + δ - s → ∀ z ∈ range (w + 1),
      tabC Y n z i * (tabX X n H (w - z) j - tabX X n H (w - z) (j + i + z))
        = tabC Y n z i * tabX X n H (w - z) j + tabC Y n z i * tabX X n H (w - z) l := by
    intro i j l h z hz
    have := mem_range.1 hz
    have r : tabX X n H (w - z) (j + i + z) = -tabX X n H (w - z) l := by
      unfold tabX
      rw [zent_skew hX]
      congr 2 <;> omega
    rw [r]
    ring
  have split : ∀ i j : ℤ, ∑ z ∈ range (w + 1), tabC Y n z i * tabX X n H (w - z) j
      = (∑ u ∈ range (s + 1), tabC Y n u i * tabX X n δ (s - u) j)
        + ∑ y ∈ range (H - δ), tabX X n H y j * tabC Y n (w - y) i := by
    intro i j
    rw [show w + 1 = (s + 1) + (H - δ) by omega, sum_range_add]
    congr 1
    · refine sum_congr rfl fun u hu => ?_
      have := mem_range.1 hu
      congr 1
      unfold tabX
      congr 1
      omega
    · rw [← sum_range_reflect (fun y => tabX X n H y j * tabC Y n (w - y) i)]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      rw [mul_comm, show w - (s + 1 + k) = H - δ - 1 - k by omega,
        show w - (H - δ - 1 - k) = s + 1 + k by omega]
  rw [sum_congr rfl (refl i j l sum), sum_congr rfl (refl j l i (by omega)),
    sum_congr rfl (refl l i j (by omega))] at G
  simp only [sum_add_distrib, split] at G
  simp only [cyc, mul_add, sum_add_distrib]
  linear_combination G

/-- **`eq:projected-start`, the equal-center case** (`δ = 0`).  The list `f` on `ℤ/q` is odd,
vanishes on the multiple `0` of `q`, and is the actual list `U^0` off `q`.  Before the projected
end both indices of `X'` are on `L`, the carrier `C = V^0` is on `q`, and `C_{t+L}` is not zero.
Then `f` vanishes on `[-e, e]`.  The identity is used at the sites `(-z, t + L, n + z - t - L)`,
where the only product left is `C_{t+L} f(z)`. -/
theorem projected_start_equal {X Y : ℕ → ℕ → K} (hX : ∀ i j, X i j = -X j i)
    (hY : ∀ i j, Y i j = -Y j i) {n e H q L t : ℕ} [NeZero q] [CharZero K] {f : ZMod q → K}
    (hXlow : ∀ i j, i + j < n - H → X i j = 0) (hYlow : ∀ i j, i + j < n → Y i j = 0)
    (pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
      (∑ p ∈ range (β + 1), X α p * Y (β - p) γ + ∑ p ∈ range (α + 1), X p β * Y γ (α - p))
        + (∑ p ∈ range (γ + 1), X β p * Y (γ - p) α
          + ∑ p ∈ range (β + 1), X p γ * Y α (β - p))
        + (∑ p ∈ range (α + 1), X γ p * Y (α - p) β
          + ∑ p ∈ range (γ + 1), X p α * Y β (γ - p)) = 0)
    (old : ∀ u v, X u v ≠ 0 → u + v < n → L ∣ u ∧ L ∣ v)
    (carrier : ∀ u v, Y u v ≠ 0 → u + v = n → q ∣ u ∧ q ∣ v)
    (odd : ∀ x, f (-x) = -f x)
    (actual : ∀ s : ℕ, 0 < s → s < n → ¬q ∣ s → X (n - s) s = f s)
    (t0 : 0 < t) (te : t + e < L) (tn : t + L ≤ n) (qt : q ∣ t) (qL : q ∣ L) (qn : q ∣ n)
    (Ln : L ∣ n) (active : tabC Y n 0 (t + L : ℕ) ≠ 0) :
    ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ e → f x = 0 := by
  have f0 : f 0 = 0 := by
    have := odd 0
    rw [neg_zero] at this
    exact CharZero.eq_neg_self_iff.1 this
  have pos : ∀ z : ℕ, 0 < z → z ≤ e → f z = 0 := by
    intro z z0 ze
    by_cases qz : q ∣ z
    · rw [(ZMod.natCast_eq_zero_iff z q).2 qz, f0]
    set l : ℕ := n + z - t - L with hl
    have P := projected_full (s := 0) (δ := 0) (H := H) (e := e) (n := n) hX hY (Nat.zero_le H)
      hXlow hYlow pol (i := -(z : ℤ)) (j := ((t + L : ℕ) : ℤ)) (l := (l : ℤ))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    -- the older terms are absent
    have X0 : ∀ y ∈ range H, tabX X n H y (-(z : ℤ)) = 0 := by
      intro y hy
      have := mem_range.1 hy
      unfold tabX
      exact zent_neg_right X (by omega)
    have Xoff : ∀ s : ℕ, s ≤ n → ¬L ∣ n - s → ∀ y ∈ range H, tabX X n H y (s : ℤ) = 0 := by
      intro s sn off y hy
      have := mem_range.1 hy
      unfold tabX zent
      split_ifs with h
      swap
      · rfl
      by_contra c
      have := (old _ _ c (by omega)).1
      rw [show ((n : ℤ) - (s : ℤ)).toNat = n - s by omega] at this
      exact off this
    have Lt : ¬L ∣ t := fun c => by
      have := Nat.le_of_dvd t0 c
      omega
    have Xj : ∀ y ∈ range H, tabX X n H y ((t + L : ℕ) : ℤ) = 0 := by
      refine Xoff _ tn fun c => Lt ?_
      have h := Nat.dvd_sub Ln c
      rw [show n - (n - (t + L)) = t + L by omega] at h
      exact (Nat.dvd_add_self_right).1 h
    have Xl : ∀ y ∈ range H, tabX X n H y (l : ℤ) = 0 := by
      refine Xoff _ (by omega) fun c => ?_
      rw [show n - l = t + L - z by omega] at c
      have c' : L ∣ t + L - z := c
      rcases lt_trichotomy z t with h | h | h
      · rw [show t + L - z = (t - z) + L by omega] at c'
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_self_right).1 c')
        omega
      · exact qz (h ▸ qt)
      · have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub (dvd_refl L) c')
          (show L - (t + L - z) < L by omega)
        omega
    have Ci : tabC Y n 0 (-(z : ℤ)) = 0 := by
      unfold tabC
      exact zent_neg_right Y (by omega)
    have Cl : tabC Y n 0 (l : ℤ) = 0 := by
      unfold tabC zent
      split_ifs with h
      swap
      · rfl
      by_contra c
      have := (carrier _ _ c (by omega)).1
      rw [show ((n : ℤ) - (l : ℤ)).toNat = t + L - z by omega] at this
      refine qz ?_
      have h := Nat.dvd_sub (dvd_add qt qL) this
      rwa [show t + L - (t + L - z) = z by omega] at h
    have Zi : tabX X n 0 0 (-(z : ℤ)) = 0 := by
      unfold tabX
      exact zent_neg_right X (by omega)
    have ql : ¬q ∣ l := fun c => qz <| by
      have h := Nat.dvd_sub (dvd_add c (dvd_add qt qL)) qn
      rwa [show l + (t + L) - n = z by omega] at h
    have Zl : tabX X n 0 0 (l : ℤ) = f z := by
      have h1 : tabX X n 0 0 (l : ℤ) = X (n - l) l := by
        unfold tabX zent
        rw [ite_eq_left (by omega)]
        (congr 1; omega)
      rw [h1, actual l (by omega) (by omega) ql]
      congr 1
      have h2 : l + (t + L) = z + n := by omega
      have h3 := congrArg (fun k : ℕ => (k : ZMod q)) h2
      simp only [Nat.cast_add, (ZMod.natCast_eq_zero_iff t q).2 qt,
        (ZMod.natCast_eq_zero_iff L q).2 qL, (ZMod.natCast_eq_zero_iff n q).2 qn,
        add_zero] at h3
      exact_mod_cast h3
    have s1 : ∀ A : ℕ → K, ∑ y ∈ range H, tabX X n H y (-(z : ℤ)) * A y = 0 := fun A =>
      sum_eq_zero fun y hy => by rw [X0 y hy, zero_mul]
    have s2 : ∀ A : ℕ → K, ∑ y ∈ range H, tabX X n H y ((t + L : ℕ) : ℤ) * A y = 0 := fun A =>
      sum_eq_zero fun y hy => by rw [Xj y hy, zero_mul]
    have s3 : ∀ A : ℕ → K, ∑ y ∈ range H, tabX X n H y (l : ℤ) * A y = 0 := fun A =>
      sum_eq_zero fun y hy => by rw [Xl y hy, zero_mul]
    simp only [cyc, Nat.sub_zero, add_zero, zero_add, sum_range_one, s1, s2, s3, Ci, Cl, Zi, Zl,
      zero_mul] at P
    exact (mul_eq_zero.1 P).resolve_left active
  intro x h1 h2
  rcases lt_trichotomy x 0 with h | h | h
  · obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x by omega)
    rw [show x = -(z : ℤ) by omega, Int.cast_neg, odd]
    rw [Int.cast_natCast, pos z (by omega) (by omega), neg_zero]
  · rw [h, Int.cast_zero, f0]
  · obtain ⟨z, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    rw [Int.cast_natCast]
    exact pos z (by omega) (by omega)

end SkewExistenceAyb.Terminal
