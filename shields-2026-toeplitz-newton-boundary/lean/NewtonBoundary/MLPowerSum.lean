/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MLSpectrum
import NewtonBoundary.EdgeInequality

/-!
# The second power sum, and the first zero at `m = 3`

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, `thm:ML-spectrum` at `m = 3`.

`EdgeInequality` puts every zero of `Φ_m` beyond the first Rouché disc for `m ≥ 4`, using only
the *first* symmetric function of `eq:Phi-sums`: `∑ w_j^{-1} = Γ(m)/Γ(2m)`, so `w_1 ≥ Γ(2m)/Γ(m)`.
At `m = 3` that is short — `60` against an edge of `61.3` — and the second symmetric function is
what closes it.

The second **power** sum is what the argument wants, `p_2 = ∑ w_j^{-2} = e_1^2 - 2e_2`, since a
single term cannot exceed it: `w_1 ≥ p_2^{-1/2}`.  At `m = 3` that is `√5600 = 74.8`, against the
same edge of `61.3`, so the margin becomes comfortable.

Newton's identity is proved here at the truncations, where it is the ordinary expansion of a
square, and carried to the limit by `tendsto_recEsymm`.  `Finset.powersetCard_succ_insert` is the
Pascal step that drives the induction.

Sorry-free.
-/

open Finset Filter Topology

namespace NewtonBoundary

variable {w : ℕ → ℝ}

/-! ### Pascal's recursion for the truncated symmetric functions -/

@[simp] theorem recEsymm_zero (w : ℕ → ℝ) (N : ℕ) : recEsymm w 0 N = 1 := by
  rw [recEsymm, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]

/-- **Pascal.**  A `(j+1)`-subset of `\{0,…,N\}` either misses `N` or contains it. -/
theorem recEsymm_succ (w : ℕ → ℝ) (j N : ℕ) :
    recEsymm w (j + 1) (N + 1) = recEsymm w (j + 1) N + (w N)⁻¹ * recEsymm w j N := by
  classical
  have hnot : N ∉ Finset.range N := by simp
  have hdisj : Disjoint ((Finset.range N).powersetCard (j + 1))
      (((Finset.range N).powersetCard j).image (insert N)) := by
    refine Finset.disjoint_left.mpr fun t ht htimg => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp htimg
    exact hnot ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self N u))
  have hinj : ∀ x ∈ (Finset.range N).powersetCard j, ∀ y ∈ (Finset.range N).powersetCard j,
      insert N x = insert N y → x = y := by
    intro x hx y hy hxy
    have hxn : N ∉ x := fun hmem => hnot ((Finset.mem_powersetCard.mp hx).1 hmem)
    have hyn : N ∉ y := fun hmem => hnot ((Finset.mem_powersetCard.mp hy).1 hmem)
    have := congrArg (fun A => Finset.erase A N) hxy
    simpa [Finset.erase_insert hxn, Finset.erase_insert hyn] using this
  have himg : ∑ x ∈ ((Finset.range N).powersetCard j).image (insert N), ∏ i ∈ x, (w i)⁻¹
      = (w N)⁻¹ * recEsymm w j N := by
    rw [Finset.sum_image hinj, recEsymm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htn : N ∉ t := fun hmem => hnot ((Finset.mem_powersetCard.mp ht).1 hmem)
    rw [Finset.prod_insert htn]
  rw [recEsymm, Finset.range_add_one, Finset.powersetCard_succ_insert hnot,
    Finset.sum_union hdisj, himg, ← recEsymm]

/-- The first truncated symmetric function is the plain partial sum. -/
theorem recEsymm_one (w : ℕ → ℝ) (N : ℕ) :
    recEsymm w 1 N = ∑ i ∈ Finset.range N, (w i)⁻¹ := by
  induction N with
  | zero => rw [recEsymm_eq_zero_of_lt (by norm_num), Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [show (1 : ℕ) = 0 + 1 from rfl, recEsymm_succ]
    rw [show (0 : ℕ) + 1 = 1 from rfl] at *
    rw [ih, recEsymm_zero, mul_one, Finset.sum_range_succ, add_comm]

/-- **Newton at the truncations.**  Squaring the partial sum splits into the squares and twice the
two-element symmetric function. -/
theorem sq_recEsymm_one (w : ℕ → ℝ) (N : ℕ) :
    (recEsymm w 1 N) ^ 2
      = (∑ i ∈ Finset.range N, ((w i)⁻¹) ^ 2) + 2 * recEsymm w 2 N := by
  induction N with
  | zero =>
    rw [recEsymm_eq_zero_of_lt (by norm_num), recEsymm_eq_zero_of_lt (by norm_num),
      Finset.range_zero, Finset.sum_empty]
    norm_num
  | succ k ih =>
    have h1 : recEsymm w 1 (k + 1) = recEsymm w 1 k + (w k)⁻¹ := by
      rw [recEsymm_one, recEsymm_one, Finset.sum_range_succ]
    have h2 : recEsymm w 2 (k + 1) = recEsymm w 2 k + (w k)⁻¹ * recEsymm w 1 k := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, recEsymm_succ]
    rw [h1, h2, Finset.sum_range_succ]
    nlinarith [ih]

/-! ### The second power sum, and the bound it gives on every zero -/

namespace MLSpectrumData

variable {m : ℕ} (D : MLSpectrumData m)

/-- **`w_j^{-2} ≤ e_1^2 - 2e_2` for every `j`.**  A single square is one term of the second power
sum, and Newton's identity computes that sum from `eq:Phi-sums`.  Sharper than the first
symmetric function alone, which is what `m = 3` needs. -/
theorem sq_inv_w_le (j : ℕ) :
    ((D.w j)⁻¹) ^ 2 ≤ (D.esymm 1) ^ 2 - 2 * D.esymm 2 := by
  have hlim : Tendsto (fun N => (recEsymm D.w 1 N) ^ 2 - 2 * recEsymm D.w 2 N) atTop
      (𝓝 ((D.esymm 1) ^ 2 - 2 * D.esymm 2)) :=
    ((D.tendsto_recEsymm 1).pow 2).sub ((D.tendsto_recEsymm 2).const_mul 2)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with N hN
  rw [sq_recEsymm_one]
  have hmem : j ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have := Finset.single_le_sum
    (f := fun i => ((D.w i)⁻¹) ^ 2) (fun i _ => sq_nonneg _) hmem
  linarith

/-- The bound read on the `m`-th root, as the two-term zeros want it. -/
theorem lt_rpow_w {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hlt : x ^ m < D.w j) :
    x < D.w j ^ ((m : ℝ))⁻¹ := by
  have hm : m ≠ 0 := by have := D.two_le; omega
  have hroot : (x ^ m) ^ ((m : ℝ))⁻¹ < (D.w j) ^ ((m : ℝ))⁻¹ := by
    refine Real.rpow_lt_rpow (by positivity) hlt ?_
    have : (0 : ℝ) < m := by positivity
    positivity
  rwa [Real.pow_rpow_inv_natCast hx hm] at hroot

end MLSpectrumData

/-! ### `m = 3` -/

/-- At `m = 3` the edge is `(7π/3 - 1/2)/√3 = 3.9435…`, since `\sin(π/3) = √3/2`.  The bound `4`
is loose on purpose: `4^3 = 64` against `√5600 = 74.8` leaves ample room. -/
theorem firstEdge_three_le : firstEdge 3 ≤ 4 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3 : (1.7320508 : ℝ) < Real.sqrt 3 := by
    rw [show (1.7320508 : ℝ) = Real.sqrt (1.7320508 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpu : Real.pi < 3.141593 := Real.pi_lt_d6
  have hppos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsin : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := by
    norm_num [Real.sin_pi_div_three]
  rw [firstEdge]
  norm_num [hsin]
  have hid : Real.pi / (Real.sqrt 3 / 2) * (7 / 6 - Real.pi⁻¹ * (1 / 4))
      = (7 * Real.pi / 3 - 1 / 2) / Real.sqrt 3 := by
    field_simp
    ring
  rw [hid, div_le_iff₀ h3]
  nlinarith [hs3, hpu, hppos, h3]

/-- **The inequality at `m = 3`**, where the first symmetric function is short — `60` against an
edge of `61.3` — and the second closes it: `p_2 = (1/60)^2 - 2/20160 = 1/5600`, so every zero is
at least `√5600 = 74.8`. -/
theorem MLSpectrumData.firstEdge_lt_rpow_w_three (D : MLSpectrumData 3) (j : ℕ) :
    firstEdge 3 < D.w j ^ ((3 : ℝ))⁻¹ := by
  have he1 : D.esymm 1 = 1 / 60 := by
    rw [D.Phi_sums 1]; norm_num
  have he2 : D.esymm 2 = 1 / 20160 := by
    rw [D.Phi_sums 2]; norm_num
  have hwpos : 0 < D.w j := D.pos j
  have hp2 : ((D.w j)⁻¹) ^ 2 ≤ 1 / 5600 := by
    have h := D.sq_inv_w_le j
    rw [he1, he2] at h
    linarith
  have hsq : (5600 : ℝ) ≤ (D.w j) ^ 2 := by
    have hinv : ((D.w j)⁻¹) ^ 2 = 1 / (D.w j) ^ 2 := by rw [inv_pow, one_div]
    rw [hinv, div_le_div_iff₀ (by positivity) (by norm_num)] at hp2
    linarith
  have hw64 : (64 : ℝ) < D.w j := by
    by_contra hcon
    push Not at hcon
    nlinarith [hsq, hwpos, hcon]
  have hlt : (firstEdge 3) ^ 3 < D.w j := by
    have hEnn : 0 ≤ firstEdge 3 := firstEdge_nonneg (by norm_num)
    have hcube : (firstEdge 3) ^ 3 ≤ (4 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hEnn firstEdge_three_le 3
    norm_num at hcube
    linarith
  exact D.lt_rpow_w (firstEdge_nonneg (by norm_num)) hlt

/-- **No zero of `Φ_m` reaches the first Rouché disc, for every `m ≥ 3`.**  The paper's "the index
`j = 0` is carried by the two-term function alone ... no zero transfers", proved rather than
cited, over the whole range where the two-term function has a subdominant remainder at all.

`m ≥ 4` runs on the first symmetric function of `eq:Phi-sums` and Stirling
(`EdgeInequality.firstEdge_pow_lt`); `m = 3` needs the second, the first being short there by `60`
against an edge of `61.3`.  At `m = 2` nothing is cited at all — `MLZeroTwo` has the zeros
outright. -/
theorem MLSpectrumData.firstEdge_lt_rpow_w_ge_three {m : ℕ} (D : MLSpectrumData m) (hm : 3 ≤ m)
    (j : ℕ) : firstEdge m < D.w j ^ ((m : ℝ))⁻¹ := by
  rcases eq_or_lt_of_le hm with h | h
  · subst h
    exact D.firstEdge_lt_rpow_w_three j
  · exact D.firstEdge_lt_rpow_w (by omega) j

end NewtonBoundary
