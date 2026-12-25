/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapNarrowGauge
import SkewExistenceAyb.Cases.OldUndo

/-! # The first regular read of a short gauge row -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e H δ d t w s : ℕ} {f : ZMod d → K}

/-- The first private layer at the actual first-read probe has both leading sources. -/
theorem Band.first_read_private_update (B : Band X Y n e H δ d t f)
    (θ : K) (w0 : 0 < w) (above : H < w + δ)
    {x : ℕ} (xH : H ≤ x) (fit : x + w ≤ n) :
    tabX (substXY (shift θ w) X) n δ (w - (H - δ)) x =
      tabX X n δ (w - (H - δ)) x +
        θ * (((n - x - w : ℕ) : K) * X (n - x - w) (x + w - H) +
          ((x - H : ℕ) : K) * X (n - x) (x - H)) :=
  B.narrow_first_private_update θ w0 above xH fit

/-- Earliest fitted regular read of `t+w`: its position is `d-e-1`. -/
theorem first_read_geometry {R i : ℕ} (width : 2 * e + δ + 3 ≤ d)
    (Rdef : R = d - δ) (Re : e < R) (wR : R < w) (short : w + R < d)
    (idef : i = d - e - 1) (row : i + s = t + w) :
    0 < i ∧ i < d ∧ i + e < d ∧ d < i + w ∧ i + w < 2 * d ∧ s < t := by
  omega

/-- No other regular start in the fitted short window reaches this row at an earlier cost. -/
theorem first_read_is_earliest {i i' s' : ℕ} (idef : i = d - e - 1)
    (row : i + s = t + w) (other : i' + s' = t + w) (short : i' + e < d) :
    s ≤ s' := by
  omega

/-- Below two shift orders, the only possible new power coefficient is the first one. -/
theorem first_read_power (θ : K) {q b : ℕ} (bq : b ≤ q)
    (short : q - b < 2 * w) :
    powC (shift θ w) q b =
      (if b = q then 1 else 0) + (b : K) * (if q - b = w then θ else 0) := by
  have dvd : (PowerSeries.X : PowerSeries K) ^ w ∣ PowerSeries.C θ * PowerSeries.X ^ w :=
    dvd_mul_left _ _
  rw [shift_eq, powC_X_mul_one_add dvd bq short, PowerSeries.coeff_C_mul_X_pow]

/-- At the first read both the unshifted and singly shifted partner are off the `d`-grid. -/
theorem first_read_partners_offgrid (dn : d ∣ n) {i : ℕ}
    (i0 : 0 < i) (id : i < d) (larger : d < i + w) (smaller : i + w < 2 * d)
    (room : i + w ≤ n) : ¬d ∣ n - i ∧ ¬d ∣ n - i - w := by
  have ioff : ¬d ∣ i := fun h => by
    have h' := Nat.le_of_dvd i0 h
    omega
  have sumoff : ¬d ∣ i + w := fun h => by
    have h' := Nat.dvd_sub h (dvd_refl d)
    have pos : 0 < i + w - d := by omega
    have le := Nat.le_of_dvd pos h'
    omega
  constructor
  · intro h
    apply ioff
    have h' := Nat.dvd_sub dn h
    rwa [show n - (n - i) = i by omega] at h'
  · intro h
    apply sumoff
    have h' := Nat.dvd_sub dn h
    rwa [show n - (n - i - w) = i + w by omega] at h'

/-- If the lag span left of the first read is shorter than two shift orders, the exact
lag convolution is zero: grid support removes both possible shift-power contributions. -/
theorem Band.first_read_lag_sum_zero (B : Band X Y n e H δ d t f)
    (θ : K) (w0 : 0 < w) {i : ℕ}
    (i0 : 0 < i) (iN : i ≤ n) (tN : t ≤ n) (row : i + s = t + w)
    (ih : ∀ u < s, BandAt Y n d t u)
    (short : t - i < 2 * w) (room : i + w ≤ n)
    (qoff : ¬d ∣ n - i) (sourceoff : ¬d ∣ n - i - w) :
    (∑ b ∈ range (n - i + 1), powC (shift θ w) (n - i) b * Y t b) = 0 := by
  rw [B.narrow_lag_grid_sum θ w0 i0 iN tN row ih]
  apply sum_eq_zero
  intro b hb
  obtain ⟨br, bg⟩ := mem_filter.1 hb
  have bq : b ≤ n - i := by have := mem_range.1 br; omega
  by_cases below : t + b < n
  · rw [B.Y_low _ _ below, mul_zero]
  · have bshort : n - i - b < 2 * w := by omega
    have neq : b ≠ n - i := fun h => qoff (h ▸ bg)
    have news : n - i - b ≠ w := fun h => sourceoff (by
      have : b = n - i - w := by omega
      rwa [← this])
    rw [first_read_power θ bq bshort, ite_eq_right neq, ite_eq_right news]
    simp

/-- In this branch the nontrivial gauge does not change the first regular-read entry. -/
theorem Cycle.first_read_row_unchanged
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (wd : w < d) {i : ℕ}
    (i0 : 0 < i) (iN : i ≤ n) (tN : t ≤ n) (row : i + s = t + w)
    (sn : s < t) (rowFit : t + w ≤ n) (ih : ∀ u < s, BandAt Y n d t u)
    (short : t - i < 2 * w) (room : i + w ≤ n)
    (qoff : ¬d ∣ n - i) (sourceoff : ¬d ∣ n - i - w) :
    substXY (shift θ w) Y (t + w) (n - i) = Y (t + w) (n - i) := by
  have h := S.narrow_row_grid_correction θ w0 wd i0 iN tN row sn rowFit ih
  rw [← S.band.narrow_lag_grid_sum θ w0 i0 iN tN row ih,
    S.band.first_read_lag_sum_zero θ w0 i0 iN tN row ih short room qoff sourceoff,
    mul_zero, add_zero] at h
  exact h

/-- For a nontrivial gauge and a zero pre-change test, the first additional relation is
exactly the vanishing of the grid-supported earlier lag-row convolution. -/
theorem Cycle.first_read_residual_obligation [CharZero K]
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (θ0 : θ ≠ 0) (w0 : 0 < w) (wd : w < d)
    {i : ℕ} (i0 : 0 < i) (id : i < d) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u) (old : Y (t + w) (n - i) = 0) :
    substXY (shift θ w) Y (t + w) (n - i) = 0 ↔
      (∑ b ∈ (range (n - i + 1)).filter (fun b => d ∣ b ∧ b + w ≤ n - i),
        powC (shift θ w) (n - i) b * Y t b) = 0 := by
  have t0 : (t : K) ≠ 0 := Nat.cast_ne_zero.2 (by have := S.Ht; omega)
  rw [S.narrow_row_grid_correction θ w0 wd i0 iN tN row sn rowFit ih, old, zero_add,
    S.band.narrow_lag_grid_cutoff θ i0 id iN]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero t0 θ0)
  · intro h
    rw [h, mul_zero]

/-- At a fitted polarized probe, the three separate earlier-layer corrections really cancel
in this branch; this is stronger than merely invoking substitution invariance. -/
theorem Cycle.first_read_paired_cancellation
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (wd : w < d) (above : H < w + δ)
    {i : ℕ} {j k : ℤ} (i0 : 0 < i) (id : i < d) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u)
    (short : t - i < 2 * w) (room : i + w ≤ n)
    (qoff : ¬d ∣ n - i) (sourceoff : ¬d ∣ n - i - w)
    (j0 : 0 ≤ j) (jN : j ≤ n) (k0 : 0 ≤ k) (kN : k ≤ n)
    (dj : ¬(d : ℤ) ∣ j) (dk : ¬(d : ℤ) ∣ k)
    (sum : (i : ℤ) + j + k = n + δ - s) :
    narrowResidual (fun a b => substXY (shift θ w) X a b - X a b) Y n H δ s i j k +
    narrowResidual X (fun a b => substXY (shift θ w) Y a b - Y a b) n H δ s i j k +
    narrowResidual (fun a b => substXY (shift θ w) X a b - X a b)
      (fun a b => substXY (shift θ w) Y a b - Y a b) n H δ s i j k = 0 := by
  have h := S.narrow_three_term_residual θ w0 wd above i0 id iN tN row sn rowFit ih
    j0 jN k0 kN dj dk sum
  have zero := S.band.first_read_lag_sum_zero θ w0 i0 iN tN row ih short room qoff sourceoff
  rw [S.band.narrow_lag_grid_sum θ w0 i0 iN tN row ih,
    S.band.narrow_lag_grid_cutoff θ i0 id iN] at zero
  rw [zero, mul_zero, zero_mul] at h
  exact h.symm

/-- In the short-span branch, the first actual regular test survives the common shift.
The pre-change test is used, rather than assuming a post-change row vanishes. -/
theorem Cycle.first_read_regular_test [CharZero K]
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e d δ d t p L f F)
    (θ : K) {i : ℕ} (idef : i = d - e - 1) (row : i + s = t + w)
    (wR : d - δ < w) (shortWindow : w + (d - δ) < d)
    (shortLag : t - i < 2 * w) (ih : ∀ u < s, BandAt Y n d t u)
    (pre : PostRowsUpTo Y n e d t s) :
    substXY (shift θ w) Y (t + w) (n - i) = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  obtain ⟨i0, id, ilow, large, small, sn⟩ :=
    first_read_geometry width rfl (by omega) wR shortWindow idef row
  have dw : w < d := by omega
  have w0 : 0 < w := by omega
  have dle : d ≤ t := Nat.le_of_dvd (by omega) dt
  have iN : i ≤ n := by omega
  have tN : t ≤ n := by omega
  have room : i + w ≤ n := by omega
  have rowFit : t + w ≤ n := by omega
  obtain ⟨qoff, sourceoff⟩ := first_read_partners_offgrid S.band.d_n i0 id large small room
  have offi : ¬(d : ℤ) ∣ (i : ℤ) := fun h => by
    have h' := Nat.le_of_dvd i0 (Int.natCast_dvd_natCast.1 h)
    omega
  have offis : ¬(d : ℤ) ∣ (i : ℤ) + s := fun h => by
    have h' : (d : ℤ) ∣ (w : ℤ) := by
      have ht := Int.natCast_dvd_natCast.2 dt
      have h'' := h.sub ht
      convert h'' using 1
      omega
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < w) h'
    omega
  have old := pre s le_rfl ih i offi offis (by omega)
  have value : tabC Y n s i = -Y (t + w) (n - i) := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have h1 : ((n : ℤ) - i).toNat = n - i := by omega
    have h2 : ((i : ℤ) + s).toNat = t + w := by omega
    rw [h1, h2, S.band.Y_skew]
  rw [value, neg_eq_zero] at old
  rw [S.first_read_row_unchanged θ w0 dw i0 iN tN row sn rowFit ih
    shortLag room qoff sourceoff, old]

/-- In `H=d`, the preceding cancellation applies at the first fitted regular probe itself. -/
theorem Cycle.first_read_fitted_cancellation
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e d δ d t p L f F)
    (θ : K) {i : ℕ} {j k : ℤ} (idef : i = d - e - 1) (row : i + s = t + w)
    (wR : d - δ < w) (shortWindow : w + (d - δ) < d)
    (shortLag : t - i < 2 * w) (ih : ∀ u < s, BandAt Y n d t u)
    (j0 : 0 ≤ j) (jN : j ≤ n) (k0 : 0 ≤ k) (kN : k ≤ n)
    (dj : ¬(d : ℤ) ∣ j) (dk : ¬(d : ℤ) ∣ k)
    (sum : (i : ℤ) + j + k = n + δ - s) :
    narrowResidual (fun a b => substXY (shift θ w) X a b - X a b) Y n d δ s i j k +
    narrowResidual X (fun a b => substXY (shift θ w) Y a b - Y a b) n d δ s i j k +
    narrowResidual (fun a b => substXY (shift θ w) X a b - X a b)
      (fun a b => substXY (shift θ w) Y a b - Y a b) n d δ s i j k = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  obtain ⟨i0, id, ilow, large, small, sn⟩ :=
    first_read_geometry width rfl (by omega) wR shortWindow idef row
  have dw : w < d := by omega
  have w0 : 0 < w := by omega
  have dle : d ≤ t := Nat.le_of_dvd (by omega) dt
  have iN : i ≤ n := by omega
  have tN : t ≤ n := by omega
  have room : i + w ≤ n := by omega
  have rowFit : t + w ≤ n := by omega
  obtain ⟨qoff, sourceoff⟩ := first_read_partners_offgrid S.band.d_n i0 id large small room
  exact S.first_read_paired_cancellation θ w0 dw (by omega) i0 id iN tN row sn rowFit ih
    shortLag room qoff sourceoff j0 jN k0 kN dj dk sum

/-- Arithmetic fit check for the short-lag branch, not a witness to the fitted equations. -/
theorem first_read_short_branch_fits :
    ∃ (d δ R w e t s N n p L Q i : ℕ),
      d = 15 ∧ δ = 10 ∧ R = d - δ ∧ 2 ≤ δ ∧ 2 * e + δ + 3 ≤ d ∧
      e < R ∧ 2 * R < d ∧ R < w ∧ w + R < d ∧
      d ∣ t ∧ d ∣ n ∧ L ∣ p ∧ p ∣ n - d ∧ t + e < L ∧
      3 * p + d ≤ n ∧ 0 < Q ∧ p ∣ Q ∧ 2 * Q + p ≤ n - d ∧
      i = d - e - 1 ∧ i + s = t + w ∧ i + e < d ∧ t - i < 2 * w ∧
      ¬d ∣ i ∧ ¬d ∣ i + s ∧ s + R ≤ N ∧ N ≤ t + e := by
  refine ⟨15, 10, 5, 9, 0, 30, 25, 30, 150, 45, 45, 45, 14, ?_⟩
  norm_num

end SkewExistenceAyb.TermWindows
