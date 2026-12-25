/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapShortLagMate

/-! # Independent physical zeros on the far row interval -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e δ d t p L Q w : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- On the original pre-gauge table, the singular projected test gives real physical zeros
for every `j+w<t`, except the old singular site `j=d`. No current anchor or period is used. -/
theorem Cycle.short_far_blank_interval [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    {j : ℕ} (jw : j + w < t) (jd : j ≠ d) :
    Y (Q + w + j) (n - Q - j) = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have δd' := S.band.δ_le
  have Qbig := T.big
  have tdL := S.lag_add_le (E.ih 0 (by omega))
  have two : 2 * d ≤ t := by
    have dv := Nat.dvd_sub dt (dvd_refl d)
    have le := Nat.le_of_dvd (show 0 < t - d by omega) dv
    omega
  have j0 : tabC Y n 0 j = 0 := S.C_low (by omega)
  have jw0 : tabC Y n 0 ((j : ℤ) + w) = 0 := S.C_low (by omega)
  have current0 : tabC Y n w j = 0 := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have h2 : ((j : ℤ) + w).toNat = j + w := by omega
    rw [S.band.Y_skew, h2, S.below _ jw, neg_zero]
  have pm : (p : ℤ) ∣ (n : ℤ) - d := by
    have h := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at h
  have pq : (p : ℤ) ∣ Q := Int.natCast_dvd_natCast.2 T.p_Q
  have offj : ¬(p : ℤ) ∣ (j : ℤ) - d := fun h => by
    have zero := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
    have : j = d := by omega
    exact jd this
  have offk : ¬(p : ℤ) ∣ (n : ℤ) - w - Q - j - d := fun h => by
    have diff := (pm.sub pq).sub h
    have div : (p : ℤ) ∣ (j : ℤ) + w := by
      convert diff using 1
      omega
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < j + w) div
    omega
  have lead : tabX X n d 0 (d + Q) = X (n - d - Q) Q := by
    unfold tabX zent
    rw [ite_eq_left (by omega)]
    congr 1 <;> omega
  have eq := S.singular (s := w) (γ := w - (d - δ)) (by omega) (by omega) (by omega) E
    T.Q_pos T.p_Q (j := (j : ℤ)) (k := (n : ℤ) - w - Q - j)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) offj offk
  rw [lead, j0, jw0, sub_self, zero_mul, add_zero, current0, zero_sub] at eq
  have zero : tabC Y n w ((j : ℤ) + Q) = 0 := neg_eq_zero.mp
    ((mul_eq_zero.mp eq).resolve_left T.lead)
  have physical : tabC Y n w ((j : ℤ) + Q) = -Y (Q + w + j) (n - Q - j) := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have h1 : ((n : ℤ) - (j + Q)).toNat = n - Q - j := by omega
    have h2 : ((j : ℤ) + Q + w).toNat = Q + w + j := by omega
    rw [h1, h2, S.band.Y_skew]
  rw [physical, neg_eq_zero] at zero
  exact zero

/-- The entire first block is inside the below-lag region and avoids its singular site. -/
theorem Cycle.short_far_initial_interval [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    {j : ℕ} (jd : j < d) : Y (Q + w + j) (n - Q - j) = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have dv := Nat.dvd_sub dt (dvd_refl d)
  have le := Nat.le_of_dvd (show 0 < t - d by omega) dv
  exact S.short_far_blank_interval T wR wd E (by omega) (by omega)

/-- Along the genuine physical total `n+w`, the far row is zero from `Q+w` right up to,
but excluding, `Q+t`, with the sole possible old singular row `Q+w+d` omitted. -/
theorem Cycle.short_far_physical_interval [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    {x : ℕ} (low : Q + w ≤ x) (high : x < Q + t) (singular : x ≠ Q + w + d) :
    Y x (n + w - x) = 0 := by
  let j := x - (Q + w)
  have xeq : x = Q + w + j := by omega
  have jw : j + w < t := by omega
  have jd : j ≠ d := by omega
  have h := S.short_far_blank_interval T wR wd E jw jd
  have Qbig := T.big
  have nfit : Q + j ≤ n := by
    have sizes := S.sizes
    omega
  have col : n + w - x = n - Q - j := by omega
  conv_lhs => rw [col, xeq]
  exact h

/-- The coefficient immediately preceding the requested far row vanishes unless it is
exactly the old singular row. -/
theorem Cycle.short_far_previous_row [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (avoid : t - 1 ≠ w + d) :
    Y (Q + t - 1) (n + w - (Q + t - 1)) = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have dv := Nat.dvd_sub dt (dvd_refl d)
  have le := Nat.le_of_dvd (show 0 < t - d by omega) dv
  apply S.short_far_physical_interval T wR wd E
  all_goals omega

/-- The independently proved far interval ends before the requested lag-mate row. -/
theorem Cycle.short_far_interval_before_target [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F)
    {j : ℕ} (jd : j < d) (wd : w < d) :
    Q + w + j < Q + t := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have dv := Nat.dvd_sub dt (dvd_refl d)
  have le := Nat.le_of_dvd (show 0 < t - d by omega) dv
  omega

/-- The fitted zero-interval probe excludes its endpoint `j=t-w`: there the shifted leading
factor is the nonzero true pivot. -/
theorem Cycle.short_far_endpoint_is_active
    (S : Cycle X Y n e d δ d t p L f F) :
    tabC Y n 0 (((t : ℤ) - w) + w) = tabC Y n 0 t ∧
      tabC Y n 0 t ≠ 0 := by
  rw [show (t : ℤ) - w + w = t by ring]
  exact ⟨rfl, S.pivot⟩

/-- At that endpoint the same genuine fitted comparison is not a zero test: it measures
the lag-mate difference against the pre-change anchor defect. -/
theorem Cycle.short_far_endpoint_residual [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    X (n - d - Q) Q *
        (Y (t + Q) (n - t + w - Q) - Y t (n - t + w)) =
      tabC Y n 0 t * (tabX X n d w (d + Q) - tabX X n d w d) :=
  S.short_lag_mate_measured T wR wd E

/-- Without assuming that either physical entry is zero, the exact necessary and sufficient
condition for the target far-row zero is cancellation between the near entry and the
pre-change anchor defect. -/
theorem Cycle.short_far_zero_iff_near_defect [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    Y (t + Q) (n - t + w - Q) = 0 ↔
      X (n - d - Q) Q * Y t (n - t + w) +
        tabC Y n 0 t * (tabX X n d w (d + Q) - tabX X n d w d) = 0 := by
  have measured := S.short_far_endpoint_residual T wR wd E
  constructor
  · intro zero
    rw [zero] at measured
    linear_combination -measured
  · intro balance
    have prod : X (n - d - Q) Q * Y (t + Q) (n - t + w - Q) = 0 := by
      linear_combination measured + balance
    exact (mul_eq_zero.mp prod).resolve_left T.lead

/-- The target comparison is a proper positive physical pair, not an artificial completed
axis or padded position. -/
theorem Cycle.short_far_target_fits [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wd : w < d) :
    0 < t + Q ∧ 0 < n - t + w - Q ∧
      t + Q + (n - t + w - Q) = n + w ∧ t + Q ≤ n + e ∧
      n - t + w - Q ≤ n + e := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have tdL := S.lag_add_le
  have Qbig := T.big
  omega

/-- The existing interval gives the first physically fitted far coefficient, as an immediate
special case; it is a different physical entry from the requested `t+Q` row. -/
theorem Cycle.short_far_first_zero [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    Y (Q + w) (n - Q) = 0 := by
  have h := S.short_far_initial_interval T wR wd E (j := 0) (by
    have width := S.band.width
    omega)
  simpa using h

end SkewExistenceAyb.TermWindows
