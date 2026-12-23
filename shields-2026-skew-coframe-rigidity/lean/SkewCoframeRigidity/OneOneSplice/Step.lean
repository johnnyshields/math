/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.Prefix
import SkewCoframeRigidity.FixedCap.CapDescent

/-!
# One step of the descent for two literal `11`-caps

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-two-cap`; displays `sc:11-zero-range`, `sc:11-derivative`, `sc:11-normalized-cofactor`).
Given the two observations `[z^{m_i}] H W_{K_i} (G_B - G_{B'}) = 0` and a common prefix of `q`
proper rows and columns cut off from the rest, either the two right coframes agree or the common
prefix extends by one strict block (`step`).

The first observation gives the zero range of `G_B - G_{B'}` above the next row `t`
(`zeroRange_gen`); the derivative of the second observation in `h_t` is the quantity `β̃` read
through the combined cap, which takes the same value on both sides (`derivative_obs`,
`coeff_W_dCoframe`); the next strict block is then identified by unique factorization and the
fixed-cap theorem `sc:fixed-cap` applied to the blocks and their numerators (`step_blocks`).
Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Polynomial Matrix

variable {a k1 k2 n : ℕ}

/-- **The derivative of the second observation** (`sc:11-derivative`).  If the difference of the
two right coframes vanishes through degree `m_1 - t - 1`, the second observation differentiated
in the letter `h_t` (above every letter of `W_{K_2}`) says
`[z^{m_2}] H W_{K_2} (∂_t G_B - ∂_t G_{B'}) = 0`.

**Differs from the paper's route.**  The paper differentiates only the right-hand side of the
proper system (`U_{B,t}`, the response of the entry `(t, 0)`), after arguing that the crossing
entries cancel; here the whole derivative `∂_t G_B` of the coframe series is used, and the
crossing contributions are removed afterwards by `coeff_W_dCoframe`. -/
theorem derivative_obs (K2 : RightCap a k2) {B B' : BetaDiagram (n + 1)} (t m1 : ℕ)
    (hm1 : K2.terminal.toNat < m1) (ht : (K2.terminal - a + 1).toNat ≤ t)
    (hz : ∀ j, j + (t + 1) ≤ m1 → (coframe B - coframe B').coeff j = 0)
    (hO2 : PowerSeries.coeff K2.terminal.toNat (letterSeries *
      ((K2.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0) :
    PowerSeries.coeff K2.terminal.toNat (letterSeries * (K2.W : PowerSeries CohField) *
      (dCoframe t B - dCoframe t B')) = 0 := by
  set Q : CohField[X] := coframe B - coframe B' with hQ
  have hdW : dSeries t (K2.W : PowerSeries CohField) = 0 := by
    ext s
    rw [coeff_dSeries, Polynomial.coeff_coe, map_zero]
    exact letterDeriv_eq_zero_of_mem (letterField_mono ht (K2.W_coeff_mem s))
  have hdQ : dSeries t (Q : PowerSeries CohField) = dCoframe t B - dCoframe t B' := by
    rw [hQ, Polynomial.coe_sub, dSeries_sub]
    rfl
  have h := congrArg (letterDeriv t) hO2
  rw [map_zero, letterDeriv_coeff_mul, dSeries_letterSeries, Polynomial.coe_mul, dSeries_mul,
    hdW, zero_mul, zero_add, hdQ, PowerSeries.coeff_X_pow_mul'] at h
  have hdir : (if t ≤ K2.terminal.toNat then PowerSeries.coeff (K2.terminal.toNat - t)
      ((K2.W : PowerSeries CohField) * (Q : PowerSeries CohField)) else 0) = 0 := by
    split_ifs with hle
    · rw [← Polynomial.coe_mul, Polynomial.coeff_coe, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hQ, hz p.2 (by omega), mul_zero]
    · rfl
  rw [hdir, zero_add] at h
  rw [← mul_assoc] at h
  exact h

/-- **The zero range in the single-ceiling form** (`sc:11-zero-range`): if every proper row of `B`
and `B'` is at most `D`, where `D` is at least the largest letter `e - a` of `W_{K}`, then the
observation at the terminal `m = e` gives `Q_j = 0` for `j < m - D`, where `Q = G_B - G_{B'}`.
It is `zeroRange_gen` at the empty prefix and `L = D + 1`. -/
theorem zero_range_ceiling (K : RightCap a k1) {B B' : BetaDiagram (n + 1)}
    (hB : B.row 0 = a) (hBn : IsNorm B) (hBc : B.Connected) (hB'c : B'.Connected)
    (D : ℕ) (hD : K.terminal.toNat - a ≤ D)
    (hceil : ∀ i : Fin n, rowPos B i ≤ D ∧ rowPos B' i ≤ D)
    (hO : PowerSeries.coeff K.terminal.toNat (letterSeries *
      ((K.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0) :
    ∀ j, j + D < K.terminal.toNat → (coframe B - coframe B').coeff j = 0 := by
  have hK := K.terminal_gt
  have hspan : span B = a := by
    rw [span_eq_of_norm B hBn, hB]; rfl
  intro j hj
  exact zeroRange_gen hBc hB'c (cutAt_zero B) (cutAt_zero B')
    (fun i hi => by omega) (fun j hj => by omega) D (fun i _ => hceil i) K.W K.W_coeff_zero
    (K.terminal - a + 1).toNat K.W_coeff_mem K.terminal.toNat (by omega) hO (D + 1)
    (by omega) (by omega) j (by omega)

section Step

variable (K1 : RightCap a k1) (K2 : RightCap a k2) (hK : K2.terminal < K1.terminal)
  {B B' : BetaDiagram (n + 1)} (hB : B.row 0 = a) (hB' : B'.row 0 = a) (hBn : IsNorm B)
  (hB'n : IsNorm B') (hBc : B.Connected) (hB'c : B'.Connected)

include hK hB hB' hBn hB'n hBc hB'c

/-- **One step of the descent, when the next row of `B'` does not exceed that of `B`.**

The derivative in every `h_L` with `L > t` sees the common prefix through the zero range
(`dCoframe_eq`).  At `h_t`, the response is read through the combined cap of the numerator
flags, whose block quantity is the cofactor identity `betaOf_block` of the `00`-splice. -/
theorem step_aux
    (hO1 : PowerSeries.coeff K1.terminal.toNat (letterSeries *
      ((K1.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0)
    (hO2 : PowerSeries.coeff K2.terminal.toNat (letterSeries *
      ((K2.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0)
    {q : ℕ} (hqn : q < n) (hcut : CutAt B q) (hcut' : CutAt B' q) (hpre : PrefEq B B' q)
    (hle : B'.row ⟨q + 1, by omega⟩ ≤ B.row ⟨q + 1, by omega⟩) :
    coframe B = coframe B' ∨ ∃ r, q < r ∧ r ≤ n ∧ ExtendsTo B B' r := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, B.row ⟨q + 1, by omega⟩ = t :=
    ⟨(B.row ⟨q + 1, by omega⟩).toNat, (Int.toNat_of_nonneg (row_nonneg_of_norm B hBn _)).symm⟩
  have hle' : B'.row ⟨q + 1, by omega⟩ ≤ t := ht ▸ hle
  have hlow : ∀ i : Fin n, q ≤ i.val → rowPos B i ≤ t ∧ rowPos B' i ≤ t := by
    intro i hi
    have h1 : B.row i.succ ≤ B.row ⟨q + 1, by omega⟩ :=
      B.row_strictAnti.antitone (by rw [Fin.le_def]; simp; omega)
    have h1' : B'.row i.succ ≤ B'.row ⟨q + 1, by omega⟩ :=
      B'.row_strictAnti.antitone (by rw [Fin.le_def]; simp; omega)
    have h2 := rowPos_cast B i
    have h3 := rowPos_cast B' i
    have h0 : B.col (Fin.last n) = 0 := hBn
    have h0' : B'.col (Fin.last n) = 0 := hB'n
    constructor <;> omega
  have hrowPos : ∀ i : Fin n, i.val < q → rowPos B i = rowPos B' i :=
    fun i hi => hpre.rowPos hBn hB'n i hi
  have hcolPos : ∀ j : Fin n, j.val < q → colPos B j = colPos B' j :=
    fun j hj => hpre.colPos hBn hB'n j hj
  have hspanB : span B = a := by
    rw [span_eq_of_norm B hBn, hB]; rfl
  have hspanB' : span B' = a := by
    rw [span_eq_of_norm B' hB'n, hB']; rfl
  have h1a := K1.terminal_gt
  have h2a := K2.terminal_gt
  by_cases hta : t < (K1.terminal - a + 1).toNat
  · left
    have hz := zeroRange_gen hBc hB'c hcut hcut' hrowPos hcolPos t hlow K1.W K1.W_coeff_zero
      (K1.terminal - a + 1).toNat (K1.W_coeff_mem) K1.terminal.toNat (by omega) hO1
      (K1.terminal - a + 1).toNat hta le_rfl
    refine Polynomial.ext fun j => ?_
    by_cases hj : j < span B
    · have := hz j (by omega)
      rwa [Polynomial.coeff_sub, sub_eq_zero] at this
    · rw [coframe_coeff_eq_zero B hBn (by omega), coframe_coeff_eq_zero B' hB'n (by omega)]
  · right
    have hz := zeroRange_gen hBc hB'c hcut hcut' hrowPos hcolPos t hlow K1.W K1.W_coeff_zero
      (K1.terminal - a + 1).toNat (K1.W_coeff_mem) K1.terminal.toNat (by omega) hO1
      (t + 1) (by omega) (by omega)
    have hder := derivative_obs K2 t K1.terminal.toNat (by omega) (by omega)
      (fun j hj => hz j hj) hO2
    -- the combined cap and the block quantity on both sides
    have hKn := prefixCap_isNorm hB (K := K2) hqn hcut ht
    have hKc := prefixCap_connected hB (K := K2) hqn hcut ht hBc
    have hm := prefixCap_matches hB (K := K2) hqn hcut ht
    have hm' := prefixCap_matches' hB hB' hqn hcut ht hpre (K := K2)
    set Kt := prefixCap hB (K := K2) hqn hcut ht with hKt
    have hD1 := coeff_W_dCoframe (K := K2) hB hBn hBc hqn.le hKc hm
    have hD2 := coeff_W_dCoframe (K := K2) hB' hB'n hB'c hqn.le hKc hm'
    have hsum : ∑ i : Fin q, leftVecOf cohLetters Kt ⟨k2 + i.val, by omega⟩ *
          (if t ≤ rowPos B ⟨i.val, by omega⟩ then
            (coframe B).coeff (rowPos B ⟨i.val, by omega⟩ - t) else 0) =
        ∑ i : Fin q, leftVecOf cohLetters Kt ⟨k2 + i.val, by omega⟩ *
          (if t ≤ rowPos B' ⟨i.val, by omega⟩ then
            (coframe B').coeff (rowPos B' ⟨i.val, by omega⟩ - t) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hrowPos ⟨i.val, by omega⟩ i.2]
      by_cases hti : t ≤ rowPos B ⟨i.val, by omega⟩
      · rw [if_pos hti, if_pos hti]
        have h1 := rowPos_lt_span B ⟨i.val, by omega⟩
        have := hz (rowPos B ⟨i.val, by omega⟩ - t) (by omega)
        rw [Polynomial.coeff_sub, sub_eq_zero] at this
        rw [this]
      · rw [if_neg hti, if_neg hti]
    have hβ : betaCap (leftCoframe Kt) K2.terminal.toNat t q B =
        betaCap (leftCoframe Kt) K2.terminal.toNat t q B' := by
      have h3 : PowerSeries.coeff K2.terminal.toNat (letterSeries *
          (K2.W : PowerSeries CohField) * dCoframe t B) =
          PowerSeries.coeff K2.terminal.toNat (letterSeries *
          (K2.W : PowerSeries CohField) * dCoframe t B') := by
        rw [mul_sub, map_sub, sub_eq_zero] at hder
        exact hder
      rw [hD1, hD2, hsum] at h3
      exact add_right_cancel h3
    have hβ' : betaOf Kt (splice K2 B hB) t = betaOf Kt (splice K2 B' hB') t := by
      unfold betaOf
      rw [mid_splice K2 hB hBn hBc, mid_splice K2 hB' hB'n hB'c, span_splice K2 hB hBn,
        span_splice K2 hB' hB'n]
      exact hβ
    obtain ⟨r', hr1, hr2, hext⟩ := step_blocks (fun c' _ => capRigidAt c')
      (splice_norm K2 hB hBn) (splice_norm K2 hB' hB'n) (splice_connected K2 hB hBc)
      (splice_connected K2 hB' hB'c) rfl (q := k2 + q) (t := t) (by omega)
      ((cutAt_splice_iff hB q).2 hcut) ((cutAt_splice_iff hB' q).2 hcut')
      ((prefEq_splice_iff (K := K2) hB hB' q).2 hpre)
      (by rw [splice_row_next K2 hB q hqn]; exact ht)
      (by rw [splice_row_next K2 hB' q hqn]; exact hle') hKn hKc hm hm' hβ'
    obtain ⟨r, rfl⟩ : ∃ r, r' = k2 + r := ⟨r' - k2, by omega⟩
    refine ⟨r, by omega, by omega, ?_⟩
    obtain ⟨c1, c2, c3⟩ := hext
    exact ⟨(cutAt_splice_iff hB r).1 c1, (cutAt_splice_iff hB' r).1 c2,
      (prefEq_splice_iff (K := K2) hB hB' r).1 c3⟩

/-- **One step of the descent.**  Either the two right coframes agree, or the common prefix of
proper rows and columns extends to the next common cut.  See `step_aux`. -/
theorem step
    (hO1 : PowerSeries.coeff K1.terminal.toNat (letterSeries *
      ((K1.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0)
    (hO2 : PowerSeries.coeff K2.terminal.toNat (letterSeries *
      ((K2.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0)
    {q : ℕ} (hqn : q < n) (hcut : CutAt B q) (hcut' : CutAt B' q) (hpre : PrefEq B B' q) :
    coframe B = coframe B' ∨ ∃ r, q < r ∧ r ≤ n ∧ ExtendsTo B B' r := by
  rcases le_total (B'.row ⟨q + 1, by omega⟩) (B.row ⟨q + 1, by omega⟩) with hle | hle
  · exact step_aux K1 K2 hK hB hB' hBn hB'n hBc hB'c hO1 hO2 hqn hcut hcut' hpre hle
  · have hO1' : PowerSeries.coeff K1.terminal.toNat (letterSeries *
        ((K1.W * (coframe B' - coframe B) : CohField[X]) : PowerSeries CohField)) = 0 := by
      have e : (K1.W * (coframe B' - coframe B) : CohField[X]) =
          -(K1.W * (coframe B - coframe B')) := by ring
      rw [e, Polynomial.coe_neg, mul_neg, map_neg, hO1, neg_zero]
    have hO2' : PowerSeries.coeff K2.terminal.toNat (letterSeries *
        ((K2.W * (coframe B' - coframe B) : CohField[X]) : PowerSeries CohField)) = 0 := by
      have e : (K2.W * (coframe B' - coframe B) : CohField[X]) =
          -(K2.W * (coframe B - coframe B')) := by ring
      rw [e, Polynomial.coe_neg, mul_neg, map_neg, hO2, neg_zero]
    rcases step_aux K1 K2 hK hB' hB hB'n hBn hB'c hBc hO1' hO2' hqn hcut' hcut hpre.symm hle
      with h | ⟨r, h1, h2, h3⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨r, h1, h2, h3.symm⟩

end Step

end SkewCoframeRigidity.OneOneSplice
