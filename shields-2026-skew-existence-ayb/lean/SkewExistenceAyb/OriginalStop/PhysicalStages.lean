/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.GridInduction
import SkewExistenceAyb.OriginalStop.Words

/-!
# The stages of `lem:original-stop` on one normalized table

`grid_before_original_stop` asks for the data of `eq:first-lower-data` at every grade below the
stop, on tables already normalized by `eq:fixed-first-anchor`.  Here a single change of variable
supplies all of them.  The hypotheses are stated on the tables `substXY φ` before that
normalization, and so is the grid conclusion: the normalization does not move the layers below
`n + H + a`.

No period of the lists `C^w` is assumed: `Words.lean` produces them.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewGluing SkewExistenceAyb PowerSeries

/-- The counted divisor before `J` reads only the totals below `n + J`. -/
theorem countedDivisor_congr {K : Type*} [Field K] {Y Y' : ℕ → ℕ → K} {n e B J : ℕ}
    (h : ∀ i j, i + j < n + J → Y' i j = Y i j) :
    countedDivisor Y' n e B J = countedDivisor Y n e B J := by
  have key : ∀ z ∈ Ioo 0 J, costExponents Y' n e z = costExponents Y n e z := by
    intro z hz
    have := (mem_Ioo.1 hz).2
    ext j
    rw [mem_costExponents, mem_costExponents]
    refine exists_congr fun i => and_congr_right' (and_congr_right' (and_congr_right fun total => ?_))
    rw [h i j (by omega)]
  unfold countedDivisor stopDivisor
  rw [biUnion_congr rfl key]

/-- **The grid of `lem:original-stop` from a coequal pair**, on the trial divisor `d`.  One
variable `ψ` normalizes all grades below the stop `J`; it gives back the data of the last grade,
the grid of `Y'` below `J` and the divisibility `d ∣ E` of `eq:original-stop`. -/
theorem grid_of_coequal {F G : Diagram} {n e a H Q J B K U₀ d ℓ N h j₀ lag J₀ : ℕ}
    {c : ZMod ℓ → HField} [NeZero ℓ] [NeZero N] [NeZero d] (co : Coequal F G (n + e))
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
    (j0_lt : j₀ + J ≤ d * ℓ) (d_j0 : d ∣ j₀) (c_j0 : c ((j₀ / d : ℕ) : ZMod ℓ) ≠ 0)
    (j0_zero : c 0 ≠ 0 → j₀ = 0)
    -- the proper `U^a`-profile
    (P : ZMod d → HField) (Podd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (Pleast : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n → (¬(d : ℤ) ∣ s ∨ ¬(d : ℤ) ∣ s + a) →
      tabZ (substXY φ (ent co.xM)) n a 0 s = P s)
    -- the stop, its counted divisor and the lag
    (J_pos : 0 < J) (Jbound : J ≤ U₀ + K) (Jℓ : J ≤ d * ℓ) (JR : J ≤ H + a)
    (Ue : U₀ ≤ e) (KU : K ∣ U₀) (BH : B ∣ H) (Bp : B ∣ d * (ℓ * N))
    (dB : d ∣ B) (Klag : K ∣ lag)
    (counted : countedDivisor (substXY φ (ent co.turn.xM)) n e B (e + 1) = K)
    (first : ∀ u < U₀, countedDivisor (substXY φ (ent co.turn.xM)) n e B (u + 1) ≠ K)
    (leadGrid : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v = n → B ∣ u ∧ B ∣ v)
    (visible : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v)
    (lag0 : 0 < lag) (lagn : lag + d ≤ n) (J₀e : J₀ ≤ e)
    (below : ∀ u < lag, ∀ v, ent co.turn.xM u v = 0)
    (input : substXY φ (ent co.turn.xM) lag (n + e - (lag + J₀)) ≠ 0)
    (last : ∀ z < n + e - (lag + J₀), substXY φ (ent co.turn.xM) lag z = 0) :
    ∃ ψ : PowerSeries HField, constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ u v, u + v ≤ n + a → substXY ψ (ent co.xM) u v = substXY φ (ent co.xM) u v) ∧
      (∀ u v, u + v ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) d ℓ N h
        j₀ c ∧
      (∀ r < J, ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r → d ∣ u ∧ d ∣ v) ∧
      d ∣ countedDivisor (substXY φ (ent co.turn.xM)) n e B J := by
  have d_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have dH : d ∣ H := H_eq ▸ dvd_mul_right d h
  have dQ : d ∣ Q := (dvd_mul_right d (ℓ * N)).trans p_Q
  have dHle : d ≤ H := Nat.le_of_dvd H_pos dH
  have pQ : d * (ℓ * N) ≤ Q := Nat.le_of_dvd Q_pos p_Q
  have p_pos : 0 < d * (ℓ * N) :=
    Nat.mul_pos d_pos (Nat.mul_pos (NeZero.pos ℓ) (NeZero.pos N))
  have KB : K ∣ B := counted ▸ stopDivisor_dvd ..
  obtain ⟨ψ, ψ0, ψ1, agree, eqX, -, stages⟩ :=
    stopData_of_coequal (R := J - 1) (q := d) (P := N) co φ0 φ1 rawX rawY d_pos H_pos H_le H_eq
      p_m p_Q Q_pos m_big col_low col_lead col_supp col_period a_le e_lt e_lt_L a_lt (by omega)
      (by omega) old_on_L leading col_gen
      (fun off => leading_anchor_of_profile dH dQ (by omega) (by omega) profile off)
      odd least (by omega) d_j0 c_j0 j0_zero
  have eqY : ∀ u v, u + v ≤ n + (H + a) →
      substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v :=
    fun u v fit => substXY_congr ψ0 φ0 (k := H + a) agree rawY fit
  -- the first column is below the layer `n + a`, and vanishes past the axis
  have column : ∀ u, substXY ψ (ent co.xM) (n - H - u) u =
      substXY φ (ent co.xM) (n - H - u) u := by
    intro u
    by_cases um : u ≤ n - H
    · exact eqX _ _ (by omega)
    have axis : ∀ θ, substXY θ (ent co.xM) 0 u = 0 := fun θ => by
      rw [substXY_skew θ co.ent_skew, substXY_axis θ fun i => (ent_axis co i).1, neg_zero]
    rw [show n - H - u = 0 by omega, axis, axis]
  have colSupp : ∀ u, substXY ψ (ent co.xM) (n - H - u) u ≠ 0 → d * (ℓ * N) ∣ u :=
    fun u hu => col_supp u (by rwa [column] at hu)
  have colGen : AddSubgroup.closure
      {z : ZMod ((n - H) / (d * (ℓ * N))) | ∃ i, i < (n - H) / (d * (ℓ * N)) ∧
        substXY ψ (ent co.xM) (n - H - i * (d * (ℓ * N))) (i * (d * (ℓ * N))) ≠ 0 ∧
        (i : ZMod ((n - H) / (d * (ℓ * N)))) = z} = ⊤ := by
    simpa only [column] using col_gen
  have counts : ∀ t ≤ H + a + 1,
      countedDivisor (substXY ψ (ent co.turn.xM)) n e B t =
        countedDivisor (substXY φ (ent co.turn.xM)) n e B t :=
    fun t ht => countedDivisor_congr fun i j fit => eqY i j (by omega)
  have grid : ∀ r < J, ∀ u v, substXY ψ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r →
      d ∣ u ∧ d ∣ v := by
    refine grid_before_original_stop (B := B) (K := K) (U₀ := U₀) (lag := lag) (J₀ := J₀) co ψ0 ψ1
      Jbound Jℓ JR Ue KU (KB.trans BH) (KB.trans Bp) dB Klag ?_ ?_ ?_ ?_
      (fun r rJ hg => stages r (by omega) hg) P Podd Pleast ?_ colSupp colGen
      (by rw [column]; exact col_lead) lag0 lagn J₀e ?_ ?_ ?_
    · rw [counts _ (by omega)]
      exact counted
    · intro u uU
      rw [counts _ (by omega)]
      exact first u uU
    · intro u v ne total
      exact leadGrid u v (by rwa [eqY _ _ (by omega)] at ne) total
    · intro u v ne fit
      exact visible u v (by rwa [eqY _ _ (by omega)] at ne) fit
    · intro s s0 s1 hs
      rw [← profile s s0 s1 hs]
      unfold tabZ zent
      split_ifs with fit
      · exact eqX _ _ (by omega)
      · rfl
    · intro u hu v
      exact sum_eq_zero fun p hp => sum_eq_zero fun _ _ => by
        rw [below p (by have := mem_range.1 hp; omega), mul_zero]
    · rw [eqY _ _ (by omega)]
      exact input
    · intro z hz
      rw [eqY _ _ (by omega)]
      exact last z hz
  have gridφ : ∀ r < J, ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r →
      d ∣ u ∧ d ∣ v :=
    fun r rJ u v ne fit => grid r rJ u v (by rwa [eqY _ _ (by omega)]) fit
  exact ⟨ψ, ψ0, ψ1, eqX, eqY, stages (J - 1) le_rfl (grid (J - 1) (by omega)), gridφ,
    dvd_countedDivisor_of_grid dB gridφ⟩

end SkewExistenceAyb.OriginalStop
