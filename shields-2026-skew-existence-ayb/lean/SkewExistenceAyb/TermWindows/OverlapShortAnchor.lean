/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapSupport

/-! # Short anchor: fitted comparison and the physical gauge row -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e H δ d t p L Q w γ : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- The fitted physical comparison at the short cost, together with the actual padded pulse.
No post row is used in either identity. -/
theorem short_fitted_pulse (S : Cycle X Y n e H δ d t p L f F)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (hw : w = H - δ + γ) {i j k : ℤ}
    (i0 : -(e : ℤ) ≤ i) (i1 : i ≤ n) (j0 : -(e : ℤ) ≤ j) (j1 : j ≤ n)
    (k0 : -(e : ℤ) ≤ k) (k1 : k ≤ n) (sum : i + j + k = n + δ - γ) :
    (cyc (fun i j k => tabX X n H 0 i * (tabC Y n w j - tabC Y n w (j + i - H))
      + ∑ z ∈ range (γ + 1), tabC Y n z i *
        (tabX X n H (w - z) j + tabX X n H (w - z) k)) i j k = 0) ∧
    (∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ n → tabX X n H (H - δ) x = f x) := by
  exact ⟨S.toSigned.overlap_old hw i0 i1 j0 j1 k0 k1 sum,
    fun _ x0 x1 => S.pulse_completion grid x0 x1⟩

/-- The fresh anchor defect is the old defect plus the genuine leading-carrier slope. -/
theorem short_anchor_defect (S : Cycle X Y n e H δ d t p L f F)
    (T : Sites X n H p Q) (θ : K) (w0 : 0 < w) (wp : w < p) :
    tabX (substXY (shift θ w) X) n H w (H + Q) -
        tabX (substXY (shift θ w) X) n H w H =
      (tabX X n H w (H + Q) - tabX X n H w H) +
        θ * ((Q : K) * X (n - H - Q) Q) := by
  have Qbig := T.big
  have Hp := S.H_p
  have src : ∀ q, p ∣ q → q + w ≤ n - H → X (n - H - q - w) (q + w) = 0 := by
    intro q pq _
    by_contra c
    rw [Nat.sub_sub] at c
    have h := (Nat.dvd_add_right pq).1 (S.col_supp _ c)
    have := Nat.le_of_dvd w0 h
    omega
  have value : ∀ (q : ℕ), p ∣ q → q + w ≤ n - H →
      tabX (substXY (shift θ w) X) n H w (H + q) =
        tabX X n H w (H + q) + θ * ((q : K) * X (n - H - q) q) := by
    intro q pq hq
    have h := current_B S.band θ w0 (i := H + q) (by omega) (by omega)
    have eq1 : n - (H + q) - w = n - H - q - w := by omega
    have eq2 : H + q + w - H = q + w := by omega
    have eq3 : H + q - H = q := by omega
    have eq4 : n - (H + q) = n - H - q := by omega
    rw [eq1, eq2, eq3, eq4, src q pq hq, mul_zero, zero_add] at h
    simpa only [Nat.cast_add] using h
  have v0 := value 0 (dvd_zero p) (by omega)
  simp only [Nat.cast_zero, add_zero, zero_mul, mul_zero] at v0
  rw [value Q T.p_Q (by omega), v0]
  ring

/-- The anchored gauge is zero exactly when the pre-change anchor already holds. -/
theorem short_anchor_gauge_iff [CharZero K]
    (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (θ : K) (w0 : 0 < w) (wp : w < p)
    (anchored : tabX (substXY (shift θ w) X) n H w (H + Q) =
      tabX (substXY (shift θ w) X) n H w H) :
    θ = 0 ↔ tabX X n H w (H + Q) = tabX X n H w H := by
  have slope : (Q : K) * X (n - H - Q) Q ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 T.Q_pos.ne') T.lead
  have eq := short_anchor_defect S T θ w0 wp
  rw [anchored, sub_self] at eq
  constructor
  · intro h
    rw [h, zero_mul, add_zero] at eq
    exact sub_eq_zero.mp eq.symm
  · intro h
    rw [h, sub_self, zero_add] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_right slope

/-- The unique anchor-setting coefficient, expressed through the actual pre-change defect. -/
theorem short_anchor_parameter [CharZero K]
    (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (θ : K) (w0 : 0 < w) (wp : w < p)
    (anchored : tabX (substXY (shift θ w) X) n H w (H + Q) =
      tabX (substXY (shift θ w) X) n H w H) :
    θ = -(tabX X n H w (H + Q) - tabX X n H w H) /
      ((Q : K) * X (n - H - Q) Q) := by
  have slope : (Q : K) * X (n - H - Q) Q ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 T.Q_pos.ne') T.lead
  have eq := short_anchor_defect S T θ w0 wp
  rw [anchored, sub_self] at eq
  apply (eq_div_iff slope).2
  linear_combination -eq

/-- At the first affected total the physical coefficient on row `t+w` acquires both leading
sources.  This is an identity, not a claim that the post row survives. -/
theorem short_fresh_row (θ : K) (low : ∀ a b, a + b < n → Y a b = 0)
    (w0 : 0 < w) (fit : t + w ≤ n) :
    substXY (shift θ w) Y (t + w) (n - t) =
      Y (t + w) (n - t) + θ * ((t : K) * Y t (n - t) +
        ((n - t - w : ℕ) : K) * Y (t + w) (n - t - w)) := by
  rw [substXY_shift_total θ w0 low (by omega), ite_eq_left (show t + w + (n - t) = n + w by omega),
    ite_eq_left (show w ≤ t + w by omega), ite_eq_left (show w ≤ n - t by omega),
    show t + w - w = t by omega]

/-- The gridded actual leading layer kills the other source, since `0 < w < d`. -/
theorem short_leading_source_zero (band0 : BandAt Y n d t 0) (dn : d ∣ n) (dt : d ∣ t)
    (w0 : 0 < w) (wd : w < d) (fit : t + w ≤ n) :
    Y (t + w) (n - t - w) = 0 := by
  by_contra nz
  have tab : tabC Y n 0 (n - t - w : ℕ) ≠ 0 := by
    have eq : tabC Y n 0 (n - t - w : ℕ) = Y (t + w) (n - t - w) := by
      unfold tabC zent
      rw [ite_eq_left (by omega)]
      congr 1 <;> omega
    rw [eq]
    exact nz
  have div := (band0.1 (by omega) _ tab).1
  have dn' : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 dn
  have diff := dn'.sub div
  have dw : (d : ℤ) ∣ t + w := by
    convert diff using 1 <;> omega
  have ww := dw.sub (Int.natCast_dvd_natCast.2 dt)
  have : (d : ℤ) ∣ w := by convert ww using 1 <;> omega
  have := Int.le_of_dvd (by omega : (0 : ℤ) < w) this
  omega

/-- If the second leading source vanishes, the exact post-row condition is cancellation of the
fresh gauge term by the original physical coefficient. -/
theorem short_row_condition (θ : K) (low : ∀ a b, a + b < n → Y a b = 0)
    (w0 : 0 < w) (fit : t + w ≤ n) (source : Y (t + w) (n - t - w) = 0) :
    substXY (shift θ w) Y (t + w) (n - t) = 0 ↔
      Y (t + w) (n - t) = -(θ * ((t : K) * Y t (n - t))) := by
  rw [short_fresh_row θ low w0 fit, source, mul_zero, add_zero, add_eq_zero_iff_eq_neg]

/-- The real short-row branch: anchoring preserves this row exactly when the old physical
coefficient cancels the fresh leading pulse. -/
theorem short_row_condition_gridded (θ : K) (low : ∀ a b, a + b < n → Y a b = 0)
    (band0 : BandAt Y n d t 0) (dn : d ∣ n) (dt : d ∣ t)
    (w0 : 0 < w) (wd : w < d) (fit : t + w ≤ n) :
    substXY (shift θ w) Y (t + w) (n - t) = 0 ↔
      Y (t + w) (n - t) = -(θ * ((t : K) * Y t (n - t))) :=
  short_row_condition θ low w0 fit (short_leading_source_zero band0 dn dt w0 wd fit)

/-- An initially zero physical row is destroyed by every nontrivial short gauge when its
actual leading coefficient is nonzero. -/
theorem short_row_destroyed [CharZero K] (θ : K) (low : ∀ a b, a + b < n → Y a b = 0)
    (band0 : BandAt Y n d t 0) (dn : d ∣ n) (dt : d ∣ t) (t0 : 0 < t)
    (w0 : 0 < w) (wd : w < d) (fit : t + w ≤ n)
    (row : Y (t + w) (n - t) = 0) (leading : Y t (n - t) ≠ 0) (θ0 : θ ≠ 0) :
    substXY (shift θ w) Y (t + w) (n - t) ≠ 0 := by
  intro h
  have h' := (short_row_condition_gridded θ low band0 dn dt w0 wd fit).1 h
  rw [row, eq_comm, neg_eq_zero] at h'
  have t0' : (t : K) ≠ 0 := Nat.cast_ne_zero.2 t0.ne'
  exact θ0 ((mul_eq_zero.mp h').resolve_right (mul_ne_zero t0' leading))

/-- A nonzero pre-change anchor defect forces a nonzero value at the physical post row,
provided that entry was zero before the anchor change. -/
theorem short_anchor_breaks_row [CharZero K]
    (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q) (θ : K)
    (band0 : BandAt Y n d t 0) (w0 : 0 < w) (wd : w < d)
    (anchored : tabX (substXY (shift θ w) X) n H w (H + Q) =
      tabX (substXY (shift θ w) X) n H w H)
    (defect : tabX X n H w (H + Q) ≠ tabX X n H w H)
    (row : Y (t + w) (n - t) = 0) :
    substXY (shift θ w) Y (t + w) (n - t) ≠ 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have dle : d ≤ t := Nat.le_of_dvd (by omega) dt
  have fit : t + w ≤ n := by omega
  have lead : Y t (n - t) ≠ 0 := by
    intro h
    apply S.pivot
    have eq : tabC Y n 0 t = Y (n - t) t := by
      unfold tabC zent
      rw [ite_eq_left (by omega)]
      congr 1 <;> omega
    rw [eq, S.band.Y_skew, h, neg_zero]
  have θ0 : θ ≠ 0 := fun h =>
    defect ((short_anchor_gauge_iff S T θ w0 (by omega) anchored).1 h)
  exact short_row_destroyed θ S.band.Y_low band0 S.band.d_n dt (by omega) w0 wd fit row lead θ0

end SkewExistenceAyb.TermWindows
