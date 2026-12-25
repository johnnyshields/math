/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Support
import SkewExistenceAyb.OriginalStop.Independent
import SkewExistenceAyb.LagMarker.Subst

/-!
# The rows left by the lag, from the marker tests

On the turned heading of a coequal pair, the grid of the changed table through the cost `r - 1`
gives the empty visible rows, the far borders and both tests of `lem:lag-marker`, and with them the
vanishing of the rows `K + j`, `K - d + j < r - e`.  All conditions are on the changed table: its
lag `K` and its pivot `(K, K + J₀)` in the normalized indices.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb PowerSeries

/-- The diagonal entries of the matrix of a change of variable with unit linear term. -/
theorem powC_diag {ψ : PowerSeries HField} (ψ0 : constantCoeff ψ = 0) (ψ1 : coeff 1 ψ = 1)
    (i : ℕ) : powC ψ i i = 1 := by
  obtain ⟨u, rfl⟩ := PowerSeries.X_dvd_iff.mpr ψ0
  have u0 : constantCoeff u = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at ψ1
    exact ψ1
  rw [powC, mul_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow, u0, one_pow]

/-- Below the lag of the changed table the unchanged table vanishes, and so does the changed table
of a row on which the unchanged one vanishes. -/
theorem raw_row_of_subst {M : ℕ → ℕ → HField} {ψ : PowerSeries HField}
    (ψ0 : constantCoeff ψ = 0) (ψ1 : coeff 1 ψ = 1) {k : ℕ} (low : ∀ p < k, ∀ q, M p q = 0)
    (q : ℕ) : substXY ψ M k q = ∑ b ∈ range (q + 1), powC ψ q b * M k b := by
  unfold substXY
  rw [sum_eq_single k]
  · exact sum_congr rfl fun b _ => by rw [powC_diag ψ0 ψ1, one_mul]
  · intro p hp pk
    have := mem_range.1 hp
    exact sum_eq_zero fun b _ => by rw [low p (by omega), mul_zero]
  · exact fun h => absurd (mem_range.2 (by omega)) h

/-- **The lag of the unchanged tables.**  If the changed table vanishes below the row `lag` and not
on it, then the input units of the two sides agree below `lag` and differ at `lag`. -/
theorem units_of_lag {F G : Diagram} {N lag : ℕ} (h : Coequal F G N) {ψ : PowerSeries HField}
    (ψ0 : constantCoeff ψ = 0) (ψ1 : coeff 1 ψ = 1) (lag0 : 0 < lag) (lagN : lag ≤ N)
    (below : ∀ u < lag, ∀ v, substXY ψ (ent h.xM) u v = 0)
    {v : ℕ} (input : substXY ψ (ent h.xM) lag v ≠ 0) :
    (∀ i < lag, uA h.left i = uA h.right i) ∧ uA h.left lag ≠ uA h.right lag := by
  -- the unchanged rows below the lag vanish
  have raw : ∀ u < lag, ∀ q, ent h.xM u q = 0 := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu q
      induction q using Nat.strong_induction_on with
      | _ q ihq =>
        have e := below u hu q
        rw [raw_row_of_subst ψ0 ψ1 (fun p hp => ih p hp (by omega)), sum_eq_single q] at e
        · rwa [powC_diag ψ0 ψ1, one_mul] at e
        · intro b hb bq
          have := mem_range.1 hb
          rw [ihq b (by omega), mul_zero]
        · exact fun c => absurd (mem_range.2 (by omega)) c
  have rawlag : ¬∀ a ≤ N, ent h.xM lag a = 0 := by
    intro c
    apply input
    rw [raw_row_of_subst ψ0 ψ1 raw]
    refine sum_eq_zero fun b _ => ?_
    have : ent h.xM lag b = 0 := by
      by_cases hb : b ≤ N
      · exact c b hb
      · unfold ent
        split_ifs
        · omega
        · rfl
    rw [this, mul_zero]
  have logs : ∀ i, 0 < i → i < lag → coeff i (zlog h.right) = coeff i (zlog h.left) :=
    fun i i0 il => (h.row_eq_zero_iff (by omega) i0).1 fun a _ => raw i il a
  have nlog : coeff lag (zlog h.right) ≠ coeff lag (zlog h.left) := fun c =>
    rawlag ((h.row_eq_zero_iff lagN lag0).2 c)
  -- the logarithmic derivative determines the units
  have recur : ∀ {A : Diagram} (hA : IsConnectedSkew A) (k : ℕ), 0 < k →
      (k : HField) * uA hA k = coeff k (zlog hA)
        + ∑ j ∈ Ico 1 k, coeff j (zlog hA) * uA hA (k - j) := by
    intro A hA k k0
    have u0 : constantCoeff (uS hA) ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, uS, coeff_mk, uA_zero]
      exact one_ne_zero
    have e : zlog hA * uS hA = X * PowerSeries.derivative (uS hA) := by
      rw [zlog, mul_assoc, PowerSeries.inv_mul_cancel _ u0, mul_one]
    have z0 : coeff 0 (zlog hA) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, zlog, map_mul, map_mul, constantCoeff_X, zero_mul,
        zero_mul]
    have c := congrArg (coeff k) e
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, Nat.sub_self,
      range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), z0, zero_mul, zero_add] at c
    simp only [uS, coeff_mk, uA_zero, mul_one] at c ⊢
    push_cast
    rw [mul_comm, ← c, add_comm]
  have agree : ∀ i < lag, uA h.left i = uA h.right i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro il
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · rw [uA_zero, uA_zero]
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 i0.ne' : (i : HField) ≠ 0) ?_
      rw [recur h.left i i0, recur h.right i i0, logs i i0 il]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have := mem_Ico.1 hj
      rw [logs j (by omega) (by omega), ih (i - j) (by omega) (by omega)]
  refine ⟨agree, fun c => nlog ?_⟩
  have l := recur h.left lag lag0
  have r := recur h.right lag lag0
  rw [c] at l
  have : ∑ j ∈ Ico 1 lag, coeff j (zlog h.left) * uA h.left (lag - j)
      = ∑ j ∈ Ico 1 lag, coeff j (zlog h.right) * uA h.right (lag - j) :=
    sum_congr rfl fun j hj => by
      have := mem_Ico.1 hj
      rw [logs j (by omega) (by omega), agree (lag - j) (by omega)]
  rw [this] at l
  linear_combination l - r

/-- **The rows `K + x` from `lem:lag-marker`.**  `lag` is the least first exponent of the changed
table of the turned heading, `(lag, lag + J₀)` its pivot in the normalized indices, and `e - J₀`
the last visible cost on the `d`-grid.  The bound `r + J₀ < e + lag` is `r < U₀ + K` of the paper;
on a left-over row `K + x` it gives `J₀ < d - x`. -/
theorem rows_of_marker {F G : Diagram} {n e d r lag J₀ : ℕ} (co : Coequal F G (n + e))
    {ψ : PowerSeries HField} (ψ0 : constantCoeff ψ = 0) (ψ1 : coeff 1 ψ = 1)
    (grid : ∀ u v, substXY ψ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + (r - 1) → d ∣ u ∧ d ∣ v)
    (dn : d ∣ n) (dlag : d ∣ lag) (lag0 : 0 < lag) (lagn : lag + d ≤ n) (rM : r + J₀ < e + lag)
    (er : e < r) (J₀e : J₀ ≤ e) (dU : d ∣ e - J₀)
    (below : ∀ u < lag, ∀ v, substXY ψ (ent co.turn.xM) u v = 0)
    (input : substXY ψ (ent co.turn.xM) lag (n + e - (lag + J₀)) ≠ 0)
    (last : ∀ z < n + e - (lag + J₀), substXY ψ (ent co.turn.xM) lag z = 0) :
    ∀ x, 0 < x → lag + x < r - e + d → ∀ v ≤ n + e,
      substXY ψ (ent co.turn.xM) (lag + x) v = 0 := by
  intro x x0 bad v hv
  have dle : d ≤ lag := Nat.le_of_dvd lag0 dlag
  set s := r - e + d - lag - 1 with hs
  have sd : s < d := by omega
  -- the paper's bound on the pivot column, in the case where a row is left over
  have J₀x : J₀ + x < d := by omega
  have J₀s : J₀ + s < d := by omega
  have offj : ∀ j, 0 < j → j < d → ¬d ∣ j := fun j j0 jd c => by
    have := Nat.le_of_dvd j0 c
    omega
  -- an entry on a row off `d` below the cost `r` vanishes
  have off : ∀ j b, 0 < j → j < d → lag + j + b ≤ n + (r - 1) →
      substXY ψ (ent co.turn.xM) (lag + j) b = 0 := by
    intro j b j0 jd le
    by_contra c
    exact offj j j0 jd ((Nat.dvd_add_right dlag).1 (grid _ _ c le).1)
  have dV : d ∣ n + e - (lag + J₀) := by
    rw [show n + e - (lag + J₀) = n + (e - J₀) - lag by omega]
    exact Nat.dvd_sub (dvd_add dn dU) dlag
  have visible : ∀ i c, lag < i → i ≤ lag + max J₀ s → i ≤ c → c ≤ n + e →
      substXY ψ (ent co.turn.xM) i (n + e - c) = 0 := by
    intro i c li il ic cN
    obtain ⟨j, rfl⟩ : ∃ j, i = lag + j := ⟨i - lag, by omega⟩
    exact off j _ (by omega) (by omega) (by omega)
  have far : ∀ y, lag + J₀ < y → y ≤ lag + s → y + (lag + J₀) ≤ n + e →
      substXY ψ (ent co.turn.xM) (y + lag) (n + e - (y + (lag + J₀))) = 0 := by
    intro y y1 y2 y3
    by_contra c
    have h1 := (grid _ _ c (by omega)).1
    obtain ⟨j, rfl⟩ : ∃ j, y = lag + j := ⟨y - lag, by omega⟩
    refine offj j (by omega) (by omega) ?_
    rw [show lag + j + lag = (lag + lag) + j by omega] at h1
    exact (Nat.dvd_add_right (dvd_add dlag dlag)).1 h1
  have vertical : ∀ j, 0 < j → j ≤ s →
      substXY ψ (ent co.turn.xM) (lag + j) (n + e - (lag + J₀)) = 0 := fun j j0 js =>
    off j _ j0 (by omega) (by omega)
  have transverse : ∀ j, 0 < j → j ≤ s →
      substXY ψ (ent co.turn.xM) lag (n + e - (lag + J₀) + j) = 0 := by
    intro j j0 js
    by_contra c
    have h1 := (grid _ _ c (by omega)).2
    exact offj j j0 (by omega) ((Nat.dvd_add_right dV).1 h1)
  obtain ⟨low, ne⟩ := units_of_lag co.turn ψ0 ψ1 lag0 (by omega) below input
  have marker := LagMarker.lag_marker_tests_subst co.turn (D := lag) (J₀ := J₀) (s := s) lag0
    (by omega) (by omega) low ne ψ0 ψ1 visible input last far vertical transverse
  exact (marker.2 x x0 (by omega)).2.2 v hv

/-- **The grid at the next cost, from actual words.**  `grid_step` for the changed tables of a
coequal pair, with every zero of the support step supplied by the lag of the turned heading and by
`lem:lag-marker`. -/
theorem grid_step_marker {F G : Diagram} {n e a H Q r d ℓ N h j0 lag J₀ : ℕ}
    {c : ZMod ℓ → HField} [NeZero ℓ] [NeZero N] [NeZero d] (co : Coequal F G (n + e))
    {ψ : PowerSeries HField} (ψ0 : PowerSeries.constantCoeff ψ = 0) (ψ1 : PowerSeries.coeff 1 ψ = 1)
    (D : StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (r - 1) d ℓ N h
      j0 c)
    (er : e < r) (rL : r < d * ℓ) (rH : r < H + a)
    (P : ZMod d → HField) (odd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (least : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n → (¬(d : ℤ) ∣ s ∨ ¬(d : ℤ) ∣ s + a) →
      tabZ (substXY ψ (ent co.xM)) n a 0 s = P s)
    (col_supp : ∀ u, substXY ψ (ent co.xM) (n - H - u) u ≠ 0 → d * (ℓ * N) ∣ u)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / (d * (ℓ * N))) | ∃ i, i < (n - H) / (d * (ℓ * N)) ∧
        substXY ψ (ent co.xM) (n - H - i * (d * (ℓ * N))) (i * (d * (ℓ * N))) ≠ 0 ∧
        (i : ZMod ((n - H) / (d * (ℓ * N)))) = z} = ⊤)
    (col_lead : substXY ψ (ent co.xM) (n - H - Q) Q ≠ 0)
    (offr : ¬d * (ℓ * N) ∣ H + r)
    (dlag : d ∣ lag) (lag0 : 0 < lag) (lagn : lag + d ≤ n) (rM : r + J₀ < e + lag)
    (J₀e : J₀ ≤ e) (dU : d ∣ e - J₀)
    (below : ∀ u < lag, ∀ v, substXY ψ (ent co.turn.xM) u v = 0)
    (input : substXY ψ (ent co.turn.xM) lag (n + e - (lag + J₀)) ≠ 0)
    (last : ∀ z < n + e - (lag + J₀), substXY ψ (ent co.turn.xM) lag z = 0) :
    ∀ u v, substXY ψ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r → d ∣ u ∧ d ∣ v := by
  have dle : d ≤ lag := Nat.le_of_dvd lag0 dlag
  have periodC := D.period_above (w := r) col_supp col_gen col_lead er rL rH offr
  exact D.grid_step_lag er rL rH P odd least profile periodC dlag lag0 (by omega) lagn
    (fun u v hu => below u hu v)
    (fun x x0 _ bad v hv => rows_of_marker co ψ0 ψ1 D.grid D.q_n dlag lag0 lagn rM er J₀e dU
      below input last x x0 bad v hv)

end SkewExistenceAyb.OriginalStop
