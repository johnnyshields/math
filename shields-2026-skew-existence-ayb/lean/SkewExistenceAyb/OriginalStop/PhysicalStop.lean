/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.EndingDivisor
import SkewExistenceAyb.OriginalStop.PhysicalLag

/-!
# The first attaining date and `eq:first-lower-size`

The divisor `K` visible through the span, its first attaining cost `U₀`, the divisibility
`K ∣ U₀` by the two exponents of a pair at that cost, and the size bounds of `M = U₀ + K`; then
`eq:original-stop` with the stop and the lag read on the actual tables.

The one input of `eq:first-lower-size` is a nonzero leading entry `Y'_{t, n-t}` with `t + e < L`.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewGluing SkewExistenceAyb PowerSeries

/-- **`eq:first-lower-size`.** `K` is the divisor counted through the span and `U₀` its first
attaining cost; `t` is a nonzero leading site with `t + e < L`. -/
theorem first_stop_sizes {K' : Type*} [Field K'] {Y : ℕ → ℕ → K'} {n e a H B d L t : ℕ}
    (skew : ∀ i j, Y i j = -Y j i) (axis : ∀ i, Y i 0 = 0)
    (H_pos : 0 < H) (dB : d ∣ B) (BH : B ∣ H) (BL : B ∣ L) (Bn : B ∣ n)
    (e_lt : e < a + d)
    (leadGrid : ∀ u v, Y u v ≠ 0 → u + v = n → B ∣ u ∧ B ∣ v)
    (visible : ∀ u v, Y u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v)
    (pivot : Y t (n - t) ≠ 0) (te : t + e < L) (tn : t ≤ n) :
    ∃ K U₀ : ℕ, countedDivisor Y n e B (e + 1) = K ∧ countedDivisor Y n e B (U₀ + 1) = K ∧
      (∀ u < U₀, countedDivisor Y n e B (u + 1) ≠ K) ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
      U₀ + K + t ≤ L ∧ U₀ + K ≤ H + a ∧ U₀ + K ≤ e + K ∧ 0 < t := by
  obtain ⟨K, counted⟩ : ∃ K, countedDivisor Y n e B (e + 1) = K := ⟨_, rfl⟩
  have ex : ∃ u, countedDivisor Y n e B (u + 1) = K := ⟨e, counted⟩
  classical
  set U := Nat.find ex with hU
  have reached : countedDivisor Y n e B (U + 1) = K := Nat.find_spec ex
  have first : ∀ u < U, countedDivisor Y n e B (u + 1) ≠ K := fun u hu => Nat.find_min ex hu
  have Ue : U ≤ e := Nat.find_min' ex counted
  have KB : K ∣ B := counted ▸ stopDivisor_dvd ..
  have dK : d ∣ K := counted ▸ dvd_countedDivisor_of_grid dB (fun r hr u v ne fit =>
    visible u v ne (by omega))
  have K0 : 0 < K := Nat.pos_of_dvd_of_pos (KB.trans BH) H_pos
  have dK' : d ≤ K := Nat.le_of_dvd K0 dK
  have t0 : 0 < t := Nat.pos_of_ne_zero fun t0 => pivot (by
    rw [t0, skew, axis, neg_zero])
  have Bt : B ∣ t := (leadGrid _ _ pivot (by omega)).1
  have KU : K ∣ U := by
    rcases Nat.eq_zero_or_pos U with U0 | U0
    · rw [U0]
      exact dvd_zero _
    have before : countedDivisor Y n e B U ≠ K := by
      have := first (U - 1) (by omega)
      rwa [Nat.sub_add_cancel U0] at this
    have some : (costExponents Y n e U).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro none
      refine before (Eq.trans ?_ reached)
      unfold countedDivisor stopDivisor
      rw [show Ioo 0 (U + 1) = insert U (Ioo 0 U) by
        ext x
        simp only [mem_Ioo, mem_insert]
        omega, biUnion_insert, none, empty_union]
    obtain ⟨j, hj⟩ := some
    obtain ⟨i, hi, hj', total, ne⟩ := mem_costExponents.1 hj
    have count : ∀ x ∈ costExponents Y n e U, K ∣ x := fun x hx =>
      counted ▸ stopDivisor_dvd_exponent U0 (by omega : U < e + 1) hx
    have Ki : K ∣ i := count i (mem_costExponents.2
      ⟨j, hj', hi, by omega, by rw [skew]; exact neg_ne_zero.2 ne⟩)
    have h1 := dvd_add Ki (count j hj)
    rw [total] at h1
    exact (Nat.dvd_add_right (KB.trans Bn)).1 h1
  have ML : U + K + t ≤ L := by
    have dv : K ∣ L - t - U :=
      Nat.dvd_sub (Nat.dvd_sub (KB.trans BL) (KB.trans Bt)) KU
    have := Nat.le_of_dvd (by omega) dv
    omega
  have MR : U + K ≤ H + a := by
    have KH : K ≤ H := Nat.le_of_dvd H_pos (KB.trans BH)
    rcases Nat.eq_zero_or_pos U with U0 | U0
    · omega
    have KneB : K ≠ B := fun eq => by
      refine first 0 U0 (Eq.trans ?_ eq.symm)
      unfold countedDivisor stopDivisor
      rw [show Ioo 0 (0 + 1) = ∅ from rfl, biUnion_empty, gcd_empty, Nat.gcd_zero_right]
    have two : 2 * K ≤ B := by
      obtain ⟨m, hm⟩ := KB
      have B0 : 0 < B := Nat.pos_of_dvd_of_pos BH H_pos
      have m0 : m ≠ 0 := fun z => by simp [hm, z] at B0
      have m1 : m ≠ 1 := fun z => KneB (by rw [hm, z, mul_one])
      calc 2 * K = K * 2 := Nat.mul_comm _ _
        _ ≤ K * m := Nat.mul_le_mul_left K (by omega)
        _ = B := hm.symm
    have := Nat.le_of_dvd H_pos BH
    omega
  exact ⟨K, U, counted, reached, first, Ue, KU, ML, MR, by omega, t0⟩

/-- **`eq:original-stop` on the actual tables.** The stop, the lag and the probe `j₀` are read
from the pair and from a nonzero leading entry `Y'_{t, n-t}` with `t + e < L`. -/
theorem original_stop_of_coequal_with_dates {F G : Diagram} {n e a H Q B d ℓ N h t : ℕ}
    {c : ZMod ℓ → HField} [NeZero ℓ] [NeZero N] [NeZero d] (pair : IsNonrotationPair F G)
    (co : Coequal F G (n + e))
    {φ : PowerSeries HField} (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (rawX : ∀ i j, i + j < n - H → ent co.xM i j = 0)
    (rawY : ∀ i j, i + j < n → ent co.turn.xM i j = 0)
    -- the sizes of `eq:first-lower-data`
    (H_pos : 0 < H) (H_le : H ≤ n) (H_eq : H = d * h)
    (p_m : d * (ℓ * N) ∣ n - H) (p_Q : d * (ℓ * N) ∣ Q) (Q_pos : 0 < Q)
    (m_big : 2 * Q + d * (ℓ * N) ≤ n - H)
    (a_le : a ≤ e) (e_lt : e < a + d) (e_lt_L : e < d * ℓ) (a_lt : a < d * ℓ)
    -- the first column
    (col_low : ∀ u < Q, substXY φ (ent co.xM) (n - H - u) u = 0)
    (col_lead : substXY φ (ent co.xM) (n - H - Q) Q ≠ 0)
    (col_supp : ∀ u, substXY φ (ent co.xM) (n - H - u) u ≠ 0 → d * (ℓ * N) ∣ u)
    (col_period : ∀ y, 0 < y → y < H + a → substXY φ (ent co.xM) (n - H - Q) (Q + y) ≠ 0 →
      d * (ℓ * N) ∣ y)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / (d * (ℓ * N))) | ∃ i, i < (n - H) / (d * (ℓ * N)) ∧
        substXY φ (ent co.xM) (n - H - i * (d * (ℓ * N))) (i * (d * (ℓ * N))) ≠ 0 ∧
        (i : ZMod ((n - H) / (d * (ℓ * N)))) = z} = ⊤)
    -- the earlier support and the leading list
    (old_on_L : ∀ u v, substXY φ (ent co.xM) u v ≠ 0 → u + v < n + a → d * ℓ ∣ u ∧ d * ℓ ∣ v)
    (leading : ∀ s : ℤ, -(e : ℤ) ≤ s → s < n → s ≠ 0 → (d : ℤ) ∣ s →
      (¬((d * ℓ : ℕ) : ℤ) ∣ s - H ∨ (h : ZMod ℓ) ≠ 0) →
      tabC (substXY φ (ent co.turn.xM)) n 0 s = c ((s / d : ℤ) : ZMod ℓ))
    (odd : ∀ x, c ((h : ZMod ℓ) - x) = -c x)
    (least : ∀ s : ZMod ℓ, (∀ x, c (x + s) = c x) → s = 0)
    -- the proper `U^a`-profile, excepting only the simultaneous `L`-pairs at `L ∣ H + a`
    (P : ZMod d → HField) (Podd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (Pleast : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n →
      ¬(((d * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - s ∧ ((d * ℓ : ℕ) : ℤ) ∣ s + a) →
      tabZ (substXY φ (ent co.xM)) n a 0 s = P s)
    -- the leading divisor
    (dB : d ∣ B) (BH : B ∣ H) (BL : B ∣ d * ℓ)
    (leadGrid : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v = n → B ∣ u ∧ B ∣ v)
    (leadGen : AddSubgroup.closure
      (leadingShifts (substXY φ (ent co.turn.xM)) n (d * ℓ) (d * (ℓ * N))) =
        AddSubgroup.zmultiples (B : ℤ))
    (visible : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v)
    -- the leading site
    (pivot : ent co.turn.xM t (n - t) ≠ 0) (te : t + e < d * ℓ) :
    ∃ K U₀ j₀ J E ℓ' h' : ℕ, ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      ExactStopDates (substXY φ (ent co.turn.xM)) n e B K U₀ J ∧
      countedDivisor (substXY φ (ent co.turn.xM)) n e B (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e B J ∧
      d ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = d * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ u v, u + v ≤ n + a → substXY ψ (ent co.xM) u v = substXY φ (ent co.xM) u v) ∧
      (∀ u v, u + v ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' N h'
        j₀ c' ∧
      (∀ r < J, ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r → E ∣ u ∧ E ∣ v) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) = tabZ (substXY ψ (ent co.xM)) n a v y) := by
  have d_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have Lp : d * ℓ ∣ d * (ℓ * N) := mul_dvd_mul_left d (dvd_mul_right ℓ N)
  have Lp' : d * ℓ ≤ d * (ℓ * N) :=
    Nat.le_of_dvd (Nat.mul_pos d_pos (Nat.mul_pos (NeZero.pos ℓ) (NeZero.pos N))) Lp
  have pQ : d * (ℓ * N) ≤ Q := Nat.le_of_dvd Q_pos p_Q
  have tn : t < n := by omega
  have diag : substXY φ (ent co.turn.xM) t (n - t) = ent co.turn.xM t (n - t) :=
    substXY_diag φ0 φ1 rawY (by omega)
  have pivot' : substXY φ (ent co.turn.xM) t (n - t) ≠ 0 := by rwa [diag]
  have Bn : B ∣ n := by
    have h1 := dvd_add (BL.trans (Lp.trans p_m)) BH
    rwa [Nat.sub_add_cancel H_le] at h1
  obtain ⟨K, U₀, counted, reached, first, Ue, KU, ML, MR, -, t0⟩ :=
    first_stop_sizes (Y := substXY φ (ent co.turn.xM)) (L := d * ℓ) (a := a)
      (substXY_skew φ co.turn.ent_skew) (substXY_axis φ fun i => (ent_axis co i).2) H_pos dB BH BL
      Bn e_lt leadGrid visible pivot' te tn.le
  obtain ⟨lag, J₀, Klag, -, lag0, lagn, J₀e, below, input, last⟩ :=
    physical_lag pair co φ0 φ1 rawY H_le p_Q Q_pos m_big e_lt_L leadGrid visible counted
  -- the probe: the literal zero when it is active, else the leading site
  obtain ⟨j₀, d_j0, c_j0, j0_zero, j0t⟩ : ∃ j₀, d ∣ j₀ ∧ c ((j₀ / d : ℕ) : ZMod ℓ) ≠ 0 ∧
      (c 0 ≠ 0 → j₀ = 0) ∧ j₀ ≤ t := by
    by_cases c0 : c 0 ≠ 0
    · exact ⟨0, dvd_zero _, by simpa using c0, fun _ => rfl, Nat.zero_le _⟩
    have dt : d ∣ t := dB.trans (leadGrid _ _ pivot' (by omega)).1
    refine ⟨t, dt, ?_, fun x => absurd x c0, le_rfl⟩
    have safe : ¬((d * ℓ : ℕ) : ℤ) ∣ (t : ℤ) - H ∨ (h : ZMod ℓ) ≠ 0 := by
      by_cases h0 : (h : ZMod ℓ) = 0
      swap
      · exact Or.inr h0
      refine Or.inl fun bad => ?_
      have LH : d * ℓ ∣ H := by
        rw [H_eq]
        exact mul_dvd_mul_left d ((ZMod.natCast_eq_zero_iff _ _).1 h0)
      have := dvd_add bad (Int.natCast_dvd_natCast.2 LH)
      rw [sub_add_cancel, Int.natCast_dvd_natCast] at this
      exact (not_le_of_gt (show t < d * ℓ by omega)) (Nat.le_of_dvd t0 this)
    have val := leading t (by omega) (by omega) (by omega) (Int.natCast_dvd_natCast.2 dt) safe
    rw [← Int.natCast_ediv, Int.cast_natCast] at val
    rw [← val]
    unfold tabC zent
    rw [ite_eq_left (by omega), show ((n : ℤ) - t).toNat = n - t by omega,
      show ((t : ℤ) + ((0 : ℕ) : ℤ)).toNat = t by omega, substXY_skew φ co.turn.ent_skew]
    exact neg_ne_zero.2 pivot'
  obtain ⟨J, E, ℓ', h', c', ψ, rest⟩ :=
    ending_divisor_of_coequal_with_dates (B := B) (K := K) (U₀ := U₀) (j₀ := j₀) (lag := lag) (J₀ := J₀) co
      φ0 φ1 rawX rawY H_pos H_le H_eq p_m p_Q Q_pos m_big a_le e_lt e_lt_L a_lt col_low col_lead
      col_supp col_period col_gen old_on_L leading odd least d_j0 c_j0 j0_zero P Podd Pleast
      profile dB BH BL leadGrid leadGen Ue KU (by omega) MR (by omega) counted reached first
      visible Klag lag0 lagn J₀e below input last
  exact ⟨K, U₀, j₀, J, E, ℓ', h', c', ψ, rest.1, counted, Ue, KU, rest.2⟩

/-- The coequal stop, projecting its exact-date certificate. -/
theorem original_stop_of_coequal {F G : Diagram} {n e a H Q B d ℓ N h t : ℕ}
    {c : ZMod ℓ → HField} [NeZero ℓ] [NeZero N] [NeZero d] (pair : IsNonrotationPair F G)
    (co : Coequal F G (n + e))
    {φ : PowerSeries HField} (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (rawX : ∀ i j, i + j < n - H → ent co.xM i j = 0)
    (rawY : ∀ i j, i + j < n → ent co.turn.xM i j = 0)
    (H_pos : 0 < H) (H_le : H ≤ n) (H_eq : H = d * h)
    (p_m : d * (ℓ * N) ∣ n - H) (p_Q : d * (ℓ * N) ∣ Q) (Q_pos : 0 < Q)
    (m_big : 2 * Q + d * (ℓ * N) ≤ n - H)
    (a_le : a ≤ e) (e_lt : e < a + d) (e_lt_L : e < d * ℓ) (a_lt : a < d * ℓ)
    (col_low : ∀ u < Q, substXY φ (ent co.xM) (n - H - u) u = 0)
    (col_lead : substXY φ (ent co.xM) (n - H - Q) Q ≠ 0)
    (col_supp : ∀ u, substXY φ (ent co.xM) (n - H - u) u ≠ 0 → d * (ℓ * N) ∣ u)
    (col_period : ∀ y, 0 < y → y < H + a → substXY φ (ent co.xM) (n - H - Q) (Q + y) ≠ 0 →
      d * (ℓ * N) ∣ y)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / (d * (ℓ * N))) | ∃ i, i < (n - H) / (d * (ℓ * N)) ∧
        substXY φ (ent co.xM) (n - H - i * (d * (ℓ * N))) (i * (d * (ℓ * N))) ≠ 0 ∧
        (i : ZMod ((n - H) / (d * (ℓ * N)))) = z} = ⊤)
    (old_on_L : ∀ u v, substXY φ (ent co.xM) u v ≠ 0 → u + v < n + a → d * ℓ ∣ u ∧ d * ℓ ∣ v)
    (leading : ∀ s : ℤ, -(e : ℤ) ≤ s → s < n → s ≠ 0 → (d : ℤ) ∣ s →
      (¬((d * ℓ : ℕ) : ℤ) ∣ s - H ∨ (h : ZMod ℓ) ≠ 0) →
      tabC (substXY φ (ent co.turn.xM)) n 0 s = c ((s / d : ℤ) : ZMod ℓ))
    (odd : ∀ x, c ((h : ZMod ℓ) - x) = -c x)
    (least : ∀ s : ZMod ℓ, (∀ x, c (x + s) = c x) → s = 0)
    (P : ZMod d → HField) (Podd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (Pleast : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n →
      ¬(((d * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - s ∧ ((d * ℓ : ℕ) : ℤ) ∣ s + a) →
      tabZ (substXY φ (ent co.xM)) n a 0 s = P s)
    (dB : d ∣ B) (BH : B ∣ H) (BL : B ∣ d * ℓ)
    (leadGrid : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v = n → B ∣ u ∧ B ∣ v)
    (leadGen : AddSubgroup.closure
      (leadingShifts (substXY φ (ent co.turn.xM)) n (d * ℓ) (d * (ℓ * N))) =
        AddSubgroup.zmultiples (B : ℤ))
    (visible : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v)
    (pivot : ent co.turn.xM t (n - t) ≠ 0) (te : t + e < d * ℓ) :
    ∃ K U₀ j₀ J E ℓ' h' : ℕ, ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      countedDivisor (substXY φ (ent co.turn.xM)) n e B (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e B J ∧
      d ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = d * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ u v, u + v ≤ n + a → substXY ψ (ent co.xM) u v = substXY φ (ent co.xM) u v) ∧
      (∀ u v, u + v ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' N h'
        j₀ c' ∧
      (∀ r < J, ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r → E ∣ u ∧ E ∣ v) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) = tabZ (substXY ψ (ent co.xM)) n a v y) := by
  obtain ⟨K, U₀, j₀, J, E, ℓ', h', c', ψ, _, tail⟩ :=
    original_stop_of_coequal_with_dates pair co φ0 φ1 rawX rawY H_pos H_le H_eq p_m p_Q Q_pos
      m_big a_le e_lt e_lt_L a_lt col_low col_lead col_supp col_period col_gen old_on_L leading
      odd least P Podd Pleast profile dB BH BL leadGrid leadGen visible pivot te
  exact ⟨K, U₀, j₀, J, E, ℓ', h', c', ψ, tail⟩

end SkewExistenceAyb.OriginalStop
