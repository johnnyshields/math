/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapNarrowAnchorSource

/-! # The ungauged short-cost comparison -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e δ d t p L Q w : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- Every positive `C` cost in the old overlap remainder is zero by the settled bands:
its cost lies strictly below `d`. This uses no current-cost support or current period. -/
theorem Cycle.short_remainder_zero
    (S : Cycle X Y n e d δ d t p L f F) (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    ∀ z, 0 < z → z ≤ w - (d - δ) → ∀ x : ℤ, tabC Y n z x = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  intro z z0 zg
  exact short_current_band_zero (E.ih z zg) (by omega) z0 (by omega)

/-- No positive cost in this remainder is divisible by `d`. -/
theorem short_remainder_has_no_grid_cost (wd : w < d) {z : ℕ}
    (z0 : 0 < z) (zg : z ≤ w - (d - δ)) : ¬d ∣ z := by
  intro dz
  have le := Nat.le_of_dvd z0 dz
  omega

/-- At a short cost the period and completion clauses in `Earlier` are vacuous; the content
of that hypothesis is exactly its settled band data. -/
theorem short_earlier_iff_bands (wd : w < d) :
    Earlier X Y n e d δ d t p w (w - (d - δ)) ↔
      ∀ z ≤ w - (d - δ), BandAt Y n d t z := by
  constructor
  · intro E
    exact E.ih
  · intro bands
    refine ⟨bands, ?_, ?_⟩
    · intro z z0 zg dz
      exact False.elim (short_remainder_has_no_grid_cost wd z0 zg dz)
    · intro z z0 zg dz
      exact False.elim (short_remainder_has_no_grid_cost wd z0 zg dz)

/-- The actual ungauged projected equation after all positive earlier overlap grades are
removed. The current unknown `B^w` is retained on every leg. -/
theorem Cycle.short_ungauged_equation
    (S : Cycle X Y n e d δ d t p L f F) (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    {i j k : ℤ} (i0 : -(e : ℤ) ≤ i) (iN : i ≤ n)
    (j0 : -(e : ℤ) ≤ j) (jN : j ≤ n) (k0 : -(e : ℤ) ≤ k) (kN : k ≤ n)
    (sum : i + j + k = n + δ - (w - (d - δ) : ℕ)) :
    cyc (fun i j k => tabX X n d 0 i * (tabC Y n w j - tabC Y n w (j + i - d)) +
      tabC Y n 0 i * (tabX X n d w j + tabX X n d w k)) i j k = 0 := by
  have h := S.toSigned.overlap_old (s := w) (γ := w - (d - δ)) (by omega)
    i0 iN j0 jN k0 kN sum
  have only : ∀ a b c : ℤ,
      (∑ z ∈ range (w - (d - δ) + 1), tabC Y n z a *
        (tabX X n d (w - z) b + tabX X n d (w - z) c)) =
      tabC Y n 0 a * (tabX X n d w b + tabX X n d w c) := by
    intro a b c
    rw [sum_eq_single 0]
    · simp
    · intro z hz ne
      rw [S.short_remainder_zero wR wd E z (by omega) (by have := mem_range.1 hz; omega), zero_mul]
    · intro h0
      exact False.elim (h0 (mem_range.2 (by omega)))
  simp only [cyc] at h ⊢
  rw [only i j k, only j k i, only k i j] at h
  exact h

/-- Every physically fitted `p`-lift of the active probe gives the same old singular equation.
The leading value is the actual unshifted pivot, not a completed or post-gauge value. -/
theorem Cycle.short_ungauged_lift_balance [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (m : ℕ) (fit : t + m * p + Q + w ≤ n) :
    X (n - d - Q) Q *
        (tabC Y n w ((t : ℤ) + (m : ℤ) * p) -
          tabC Y n w ((t : ℤ) + (m : ℤ) * p + Q)) +
      tabC Y n 0 t * (tabX X n d w (d + Q) - tabX X n d w d) = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  have δd' := S.band.δ_le
  have Qbig := T.big
  have band0 := E.ih 0 (by omega)
  have tdL := S.lag_add_le band0
  have w0 : 0 < w := by omega
  have fitZ : (t : ℤ) + (m : ℤ) * p + Q + w ≤ n := by exact_mod_cast fit
  have mp : (p : ℤ) ∣ (m : ℤ) * p := dvd_mul_left _ _
  have offj : ¬(p : ℤ) ∣ (t : ℤ) + (m : ℤ) * p - d := fun h => by
    have h' := h.sub mp
    have step : (p : ℤ) ∣ (t : ℤ) - d := by
      convert h' using 1
      omega
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < t - d) step
    omega
  have pm : (p : ℤ) ∣ (n : ℤ) - d := by
    have h := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at h
  have pq : (p : ℤ) ∣ Q := Int.natCast_dvd_natCast.2 T.p_Q
  have offk : ¬(p : ℤ) ∣ (n : ℤ) - w - Q - t - (m : ℤ) * p - d := fun h => by
    have h' := ((pm.sub pq).sub mp).sub h
    have step : (p : ℤ) ∣ (t : ℤ) + w := by
      convert h' using 1
      omega
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < t + w) step
    omega
  have blank : tabC Y n 0 ((t : ℤ) + w) = 0 := by
    by_contra h
    have grid := (band0.1 (by omega) _ h).1
    have dw := grid.sub (Int.natCast_dvd_natCast.2 dt)
    have dw' : (d : ℤ) ∣ w := by
      convert dw using 1
      omega
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < w) dw'
    omega
  have ct : tabC Y n 0 ((t : ℤ) + (m : ℤ) * p) = tabC Y n 0 t :=
    S.C_mul (by omega) m (by omega)
  have ctw : tabC Y n 0 ((t : ℤ) + (m : ℤ) * p + w) = 0 := by
    have h := S.C_mul (x := (t : ℤ) + w) (by omega) m (by omega)
    have eq : (t : ℤ) + (m : ℤ) * p + w = (t : ℤ) + w + (m : ℤ) * p := by ring
    rw [eq, h, blank]
  have lead : tabX X n d 0 (d + Q) = X (n - d - Q) Q := by
    unfold tabX zent
    rw [ite_eq_left (by omega)]
    congr 1 <;> omega
  have eq := S.singular (s := w) (γ := w - (d - δ)) (by omega) (by omega) (by omega) E
    T.Q_pos T.p_Q (j := (t : ℤ) + (m : ℤ) * p)
    (k := (n : ℤ) - w - Q - t - (m : ℤ) * p)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) offj offk
  rw [lead, ct, ctw, sub_zero] at eq
  exact eq

/-- Comparing two actual fitted probes removes the common old-anchor defect, but establishes
only equality of their current `Q`-increments, not their vanishing. -/
theorem Cycle.short_ungauged_lift_increment [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (m : ℕ) (fit : t + m * p + Q + w ≤ n) :
    tabC Y n w ((t : ℤ) + (m : ℤ) * p) -
        tabC Y n w ((t : ℤ) + (m : ℤ) * p + Q) =
      tabC Y n w t - tabC Y n w ((t : ℤ) + Q) := by
  have first := S.short_old_anchor_balance T wR wd E
  have lift := S.short_ungauged_lift_balance T wR wd E m fit
  apply mul_left_cancel₀ T.lead
  linear_combination lift - first

/-- In particular, the first two physical lifts fit under the actual overlap size bounds. -/
theorem Cycle.short_ungauged_two_lifts [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    tabC Y n w ((t : ℤ) + p) - tabC Y n w ((t : ℤ) + p + Q) =
      tabC Y n w t - tabC Y n w ((t : ℤ) + Q) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have tdL := S.lag_add_le (E.ih 0 (by omega))
  have Qbig := T.big
  have pQ := Nat.le_of_dvd T.Q_pos T.p_Q
  have fit : t + 1 * p + Q + w ≤ n := by omega
  simpa using S.short_ungauged_lift_increment T wR wd E 1 fit

/-- A second physical split probes `j=t-w`, below the leading lag, so its multiplier is
`-C^0_t`. It has the opposite anchor-defect term and still retains the current increment. -/
theorem Cycle.short_ungauged_below_lag_balance [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    X (n - d - Q) Q *
        (tabC Y n w ((t : ℤ) - w) - tabC Y n w ((t : ℤ) - w + Q)) -
      tabC Y n 0 t * (tabX X n d w (d + Q) - tabX X n d w d) = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  have δd' := S.band.δ_le
  have Qbig := T.big
  have tdL := S.lag_add_le (E.ih 0 (by omega))
  have w0 : 0 < w := by omega
  have two : 2 * d ≤ t := by
    have div := Nat.dvd_sub dt (dvd_refl d)
    have le := Nat.le_of_dvd (show 0 < t - d by omega) div
    omega
  have offj : ¬(p : ℤ) ∣ (t : ℤ) - w - d := fun h => by
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < t - w - d) h
    omega
  have pm : (p : ℤ) ∣ (n : ℤ) - d := by
    have h := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at h
  have pq : (p : ℤ) ∣ Q := Int.natCast_dvd_natCast.2 T.p_Q
  have offk : ¬(p : ℤ) ∣ (n : ℤ) - Q - t - d := fun h => by
    have h' := (pm.sub pq).sub h
    have step : (p : ℤ) ∣ t := by
      convert h' using 1
      omega
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < t) step
    omega
  have blank : tabC Y n 0 ((t : ℤ) - w) = 0 := S.C_low (by omega)
  have lead : tabX X n d 0 (d + Q) = X (n - d - Q) Q := by
    unfold tabX zent
    rw [ite_eq_left (by omega)]
    congr 1 <;> omega
  have eq := S.singular (s := w) (γ := w - (d - δ)) (by omega) (by omega) (by omega) E
    T.Q_pos T.p_Q (j := (t : ℤ) - w) (k := (n : ℤ) - Q - t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) offj offk
  rw [lead, blank, show (t : ℤ) - w + w = t by ring, zero_sub] at eq
  simpa only [neg_mul, sub_eq_add_neg] using eq

/-- The below-lag split and the active split constrain opposite increments, but do not by
themselves make either increment zero. -/
theorem Cycle.short_ungauged_opposite_increment [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    tabC Y n w ((t : ℤ) - w) - tabC Y n w ((t : ℤ) - w + Q) =
      -(tabC Y n w t - tabC Y n w ((t : ℤ) + Q)) := by
  have first := S.short_old_anchor_balance T wR wd E
  have second := S.short_ungauged_below_lag_balance T wR wd E
  apply mul_left_cancel₀ T.lead
  linear_combination first + second

/-- The active and below-lag fitted splits give equivalent zero-step tests. -/
theorem Cycle.short_ungauged_two_probes_iff [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    (tabC Y n w (t : ℤ) = tabC Y n w ((t : ℤ) + Q)) ↔
      (tabC Y n w ((t : ℤ) - w) = tabC Y n w ((t : ℤ) - w + Q)) := by
  have eq := S.short_ungauged_opposite_increment T wR wd E
  constructor
  · intro h
    rw [h, sub_self, neg_zero] at eq
    exact sub_eq_zero.mp eq
  · intro h
    rw [h, sub_self] at eq
    exact sub_eq_zero.mp (neg_eq_zero.mp eq.symm)

/-- The exact extra pre-change physical comparison needed by either ungauged probe:
it compares the actual lag-row coefficient with its `Q`-shifted physical mate. -/
theorem Cycle.short_old_anchor_iff_lag_mate [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    (tabX X n d w (d + Q) = tabX X n d w d) ↔
      Y t (n - t + w) = Y (t + Q) (n - t + w - Q) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have Qbig := T.big
  have δd' := S.band.δ_le
  have left : tabC Y n w ((t : ℤ) - w) = -Y t (n - t + w) := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have h1 : ((n : ℤ) - (t - w)).toNat = n - t + w := by omega
    have h2 : ((t : ℤ) - w + w).toNat = t := by omega
    rw [h1, h2, S.band.Y_skew]
  have right : tabC Y n w ((t : ℤ) - w + Q) =
      -Y (t + Q) (n - t + w - Q) := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    have h1 : ((n : ℤ) - (t - w + Q)).toNat = n - t + w - Q := by omega
    have h2 : ((t : ℤ) - w + Q + w).toNat = t + Q := by omega
    rw [h1, h2, S.band.Y_skew]
  rw [S.short_old_anchor_iff T wR wd E,
    S.short_ungauged_two_probes_iff T wR wd E, left, right, neg_inj]

/-- On the pre-change `Stage` itself, the unresolved anchor is equivalent to this single
physical lag-mate comparison; the stage's older bands supply all other inputs. -/
theorem Stage.short_old_anchor_iff_lag_mate [CharZero K] {X' Y' : ℕ → ℕ → K} {N : ℕ}
    (G : Stage X Y X' Y' n e d δ d t p L Q N f F w)
    (NT : N ≤ t + e) (wR : d - δ < w) (wN : w ≤ N) (wd : w < d) :
    (tabX X' n d w (d + Q) = tabX X' n d w d) ↔
      Y' t (n - t + w) = Y' (t + Q) (n - t + w - Q) := by
  have E := G.earlier le_rfl NT (by omega) wN
  exact G.cycle.short_old_anchor_iff_lag_mate G.sites wR wd E

end SkewExistenceAyb.TermWindows
