/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.Step
import SkewCoframeRigidity.OneOneSplice.Cofactor

/-!
# The derivative display of two-cap rigidity

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-derivative`), in the proof of `sc:11-two-cap`.  With `Q = G_B - G_{B'}` vanishing through
degree `m_1 - t - 1` and the second observation differentiated in `h_t`, the responses `U_{B,t}`
and `U_{B',t}` of the two coframes to the right-hand side at the row `t` (the response is zero
where `t` is not a row) satisfy
`[z^{m_2}] H W_2 U_{B,t} = [z^{m_2}] H W_2 U_{B',t}` (`derivative_display`).  Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Polynomial Matrix

variable {a k1 k2 n : ℕ}

/-- **No block quantity without a row at `t`**: if every proper row of `B` beyond the cut `q` lies
below `t`, the part of `∂_t G_B` beyond the prefix vanishes. -/
theorem betaCap_none {B : BetaDiagram (n + 1)} (hBc : B.Connected) {q t : ℕ} (hcut : CutAt B q)
    (hlow : ∀ i : Fin n, q ≤ i.val → rowPos B i < t) (C : CohField[X]) (N : ℕ) :
    betaCap C N t q B = 0 := by
  have hW0 : ∀ j : Fin n, q ≤ j.val → PowerSeries.coeff (colPos B j) (dCoframe t B) = 0 := by
    refine trail_zero_coords hBc hcut (suppCols_dCoframe t B) fun i hi => ?_
    rw [coeff_rowPos_dCoframe hBc, if_neg (not_le.2 (hlow i hi)), neg_zero]
  have hMid := suppCols_sub_mask (D := B) q q (suppCols_dCoframe t B) hW0
  have h0 : dCoframe t B - maskCols B (fun j => j.val < q) (dCoframe t B) = 0 := by
    ext s
    rw [hMid s (fun j hj _ => by omega)]
    simp
  unfold betaCap
  rw [h0]
  simp

/-- The response of the coframe of `B'` to the right-hand side at the row `t`, taken as zero when
`t` is not the row at the index `i₀ + 1`. -/
noncomputable def rhsResponseAt (B' : BetaDiagram (n + 1)) (i₀ : Fin n) (t : ℤ) :
    PowerSeries CohField :=
  open Classical in if B'.row i₀.succ = t then rhsResponse B' i₀ else 0

section Display

variable (K1 : RightCap a k1) (K2 : RightCap a k2) (hK : K2.terminal < K1.terminal)
  {B B' : BetaDiagram (n + 1)} (hB : B.row 0 = a) (hB' : B'.row 0 = a) (hBn : IsNorm B)
  (hB'n : IsNorm B') (hBc : B.Connected) (hB'c : B'.Connected)

include hK hB hB' hBn hB'n hBc hB'c

/-- **The derivative display** (`sc:11-derivative`).  Under the two observations, a common prefix
of `q` proper rows and columns, and the next row `t` of `B` (not below the next row of `B'`)
above the letters of `W_{K_1}`,
`[z^{m_2}] H W_{K_2} U_{B,t} = [z^{m_2}] H W_{K_2} U_{B',t}`,
where `U_{D,t}` is the response of the coframe of `D` to the right-hand side at the row `t` and
`U_{B',t} = 0` if `t` is not a row of `B'` at that index.  The statement is the hypotheses of
`step_aux` in its second case.

**Differs from the paper's route.**  The paper reads the display off the differentiated
observation by arguing that crossing entries cancel; here the whole derivative is differentiated
(`derivative_obs`), the prefix is removed through the combined cap (`coeff_W_dCoframe`), and the
responses are identified with the block quantity `β̃` (`coeff_W_rhsResponse_of_matches`),
which is zero when the row `t` is absent (`betaCap_none`). -/
theorem derivative_display
    (hO1 : PowerSeries.coeff K1.terminal.toNat (letterSeries *
      ((K1.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0)
    (hO2 : PowerSeries.coeff K2.terminal.toNat (letterSeries *
      ((K2.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0)
    {q : ℕ} (hqn : q < n) (hcut : CutAt B q) (hcut' : CutAt B' q) (hpre : PrefEq B B' q)
    {t : ℕ} (ht : B.row ⟨q + 1, by omega⟩ = t)
    (hle : B'.row ⟨q + 1, by omega⟩ ≤ B.row ⟨q + 1, by omega⟩)
    (htl : (K1.terminal - a + 1).toNat ≤ t) :
    PowerSeries.coeff K2.terminal.toNat (letterSeries * (K2.W : PowerSeries CohField) *
        rhsResponse B ⟨q, hqn⟩) =
      PowerSeries.coeff K2.terminal.toNat (letterSeries * (K2.W : PowerSeries CohField) *
        rhsResponseAt B' ⟨q, hqn⟩ (t : ℤ)) := by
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
  have h1a := K1.terminal_gt
  have h2a := K2.terminal_gt
  have hz := zeroRange_gen hBc hB'c hcut hcut' hrowPos hcolPos t hlow K1.W K1.W_coeff_zero
    (K1.terminal - a + 1).toNat (K1.W_coeff_mem) K1.terminal.toNat (by omega) hO1
    (t + 1) (by omega) (by omega)
  have hder := derivative_obs K2 t K1.terminal.toNat (by omega) (by omega)
    (fun j hj => hz j hj) hO2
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
  rw [coeff_W_rhsResponse_of_matches hB hBn hqn hBc hcut ht hKc hm]
  unfold rhsResponseAt
  by_cases hrow : B'.row (Fin.succ (⟨q, hqn⟩ : Fin n)) = (t : ℤ)
  · rw [if_pos hrow, coeff_W_rhsResponse_of_matches hB' hB'n hqn hB'c hcut' hrow hKc hm']
    exact hβ
  · rw [if_neg hrow, mul_zero, map_zero, hβ]
    refine betaCap_none hB'c hcut' (fun i hi => ?_) _ _
    have h1 : B'.row i.succ ≤ B'.row ⟨q + 1, by omega⟩ :=
      B'.row_strictAnti.antitone (by rw [Fin.le_def]; simp; omega)
    have hlt : B'.row ⟨q + 1, by omega⟩ < t := lt_of_le_of_ne hle' hrow
    have h2 := rowPos_cast B' i
    have h0' : B'.col (Fin.last n) = 0 := hB'n
    omega

end Display

end SkewCoframeRigidity.OneOneSplice
