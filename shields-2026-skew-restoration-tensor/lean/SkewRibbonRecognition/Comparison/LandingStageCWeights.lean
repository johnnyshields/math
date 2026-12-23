-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageCWeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageCWeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageCWeights.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWave2Const
import SkewRibbonRecognition.Comparison.LandingWholeFirst

/-!
# The cutoff equation grouped by the order of the response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`: the cutoff equation
`∑_{j,k} A(j,k)([k<a] - [j>M-a]) F_{j-k+a} + ∂ S_a = 0` is regrouped by the order `n = j - k + a`
as `∑_{n=2}^{M} C_{a,n-a} F_n + ∂ S_a = 0`, with the weights
`C_{a,D} = ∑_{j-k=D} A(j,k)([k<a] - [j>M-a])`.

* `cutoffWeight`: the weight `C_{a,n-a}` of the order `n`.
* `cutoffWeight_const`: the weights are outside constant.
* `cutoffPotential`: `S_a = ∑_{m ≤ a} J_{a+τ+1-m} T_m`; `partialField_cutoffPotential` moves the
  variation onto the records.
* `cutoffEq_iff_grouped`: `CutoffEq` is the grouped equation; the terms of order below two or
  above `M` carry weight zero (`cutoffTerm_eq_zero`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Finset

variable {L : LandingData}

/-- The weight `C_{a,n-a}` of the order `n` in the cutoff-`a` equation. -/
noncomputable def cutoffWeight (L : LandingData) (s a n : ℕ) : CoordField (LandingCoords L) :=
  ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
    if (j : ℤ) + a - k = n then
      landingArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)))
    else 0

/-- **The weights of the cutoff equation are outside constant.** -/
theorem cutoffWeight_const (s a n : ℕ) (o : OutIn L) :
    partialField (inCoord L o) (cutoffWeight L s a n) = 0 := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  unfold cutoffWeight
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : (j : ℤ) + a - k = n
  · rw [if_pos h]
    have hc : partialField (inCoord L o)
        (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0) :
          CoordField (LandingCoords L))) = 0 := by
      split_ifs <;> simp
    rw [Derivation.leibniz, partialField_landingArray, hc]
    simp
  · rw [if_neg h]; exact map_zero _

/-- The potential `S_a = ∑_{m ≤ a} J_{a+τ+1-m} T_m` of the cutoff equation. -/
noncomputable def cutoffPotential (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (β τ a : ℕ) : CoordField (LandingCoords L) :=
  ∑ m ∈ Finset.range (a + 1),
    jacobiForm (landingArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0)
        L.M (a - m + 1 + τ) * landingRecord L s t r B₀ C₀ β m

/-- The variation of the potential is the Jacobi-weighted variation of the records. -/
theorem partialField_cutoffPotential (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (β τ a : ℕ)
    (o : OutIn L) :
    partialField (inCoord L o) (cutoffPotential L s t r B₀ C₀ β τ a)
      = ∑ m ∈ Finset.range (a + 1),
        partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β m) *
          jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  unfold cutoffPotential
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, partialField_landingJacobi, smul_zero, add_zero, smul_eq_mul]
  ring

/-- A term of the cutoff equation whose order is not in `[2, M]` has weight zero. -/
theorem cutoffTerm_eq_zero (M a j k : ℕ) (hj : j ∈ Finset.Icc 1 M) (hk : k ∈ Finset.range M)
    (hn : ¬ (2 ≤ (j : ℤ) + a - k ∧ (j : ℤ) + a - k ≤ M)) {K : Type*} [CommRing K] :
    ((if k < a then 1 else 0) - (if M < j + a then 1 else 0) : K) = 0 := by
  rw [Finset.mem_Icc] at hj
  rw [Finset.mem_range] at hk
  split_ifs <;> first | (exfalso; omega) | simp

/-- **Grouping by the order.**  A sum over the array with a coefficient depending only on the
order `j - k + a` is the weighted sum over the orders `2 ≤ n ≤ M`. -/
theorem sum_group_orders (s a : ℕ) {K : Type*} [CommRing K] (f : ℤ → K)
    (e : CoordField (LandingCoords L) →+* K) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      e (landingArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)))) *
        f ((j : ℤ) + a - k)
      = ∑ n ∈ Finset.Icc 2 L.M, e (cutoffWeight L s a n) * f (n : ℤ) := by
  classical
  unfold cutoffWeight
  simp only [map_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases hn : 2 ≤ (j : ℤ) + a - k ∧ (j : ℤ) + a - k ≤ L.M
  · rw [Finset.sum_eq_single ((j + a - k : ℤ).toNat)]
    · have : (((j : ℤ) + a - k).toNat : ℤ) = (j : ℤ) + a - k := by omega
      rw [apply_ite e, if_pos this.symm, this]
    · intro n _ hne
      rw [apply_ite e, if_neg, map_zero, zero_mul]
      intro h
      apply hne
      omega
    · intro h
      exfalso
      apply h
      rw [Finset.mem_Icc]
      omega
  · have h0 := cutoffTerm_eq_zero L.M a j k hj hk hn (K := CoordField (LandingCoords L))
    rw [h0, mul_zero, map_zero, zero_mul]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [apply_ite e]
    split_ifs
    · rw [map_zero, zero_mul]
    · rw [map_zero, zero_mul]

/-- **The cutoff equation, grouped by the order of the response.**  For `1 ≤ a`, the equation
`CutoffEq` is `∑_{n=2}^{M} C_{a,n-a} F_n + ∂ S_a = 0`. -/
theorem cutoffEq_iff_grouped (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (β τ a : ℕ)
    (o : OutIn L) :
    CutoffEq L s t r B₀ C₀ β τ a o ↔
      ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s a n * outResp L s t r B₀ C₀ o (n : ℤ)
        + partialField (inCoord L o) (cutoffPotential L s t r B₀ C₀ β τ a) = 0 := by
  have hsum := sum_group_orders (L := L) s a (outResp L s t r B₀ C₀ o) (RingHom.id _)
  simp only [RingHom.id_apply] at hsum
  unfold CutoffEq
  rw [partialField_cutoffPotential]
  have : ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      landingArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
        outResp L s t r B₀ C₀ o ((j : ℤ) + a - k))
      = ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s a n * outResp L s t r B₀ C₀ o (n : ℤ) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this]

/-- **The response of the wave-free chart is the whole response at the same order.**  With the
period `r = L.μ.period.toNat`, `outResp` at the order `n` is `wholeResp`. -/
theorem outResp_eq_wholeResp (s t r : ℕ) (hr : r = L.μ.period.toNat) {k' : ℕ}
    (B₀ C₀ : Fin k' → ℕ) (o : OutIn L) (n : ℕ) :
    outResp L s t r B₀ C₀ o (n : ℤ)
      = wholeResp L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) n o := by
  subst hr
  rcases o with p | g <;> rfl

/-- The coefficient `R_m` of the substituted clock, `1 ≤ m ≤ M`. -/
theorem coeff_clockSeries_pos (s m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ L.M) :
    PowerSeries.coeff m (clockSeries L s) = landingR L m := by
  classical
  unfold clockSeries wholeCoord
  rw [if_pos rfl, map_add, PowerSeries.coeff_C, if_neg (by omega), zero_add]
  unfold returnedTail
  rw [map_sum, Finset.sum_eq_single m]
  · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
  · intro ℓ _ hne
    rw [PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨hm1, hmM⟩) h

/-- **The Jacobi current as a weighted sum over the orders**: `J_a = ∑_n C_{a,n-a} R_{n-1}`. -/
theorem jacobiForm_eq_sum (s a : ℕ) :
    jacobiForm (landingArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a
      = ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s a n *
          (if 1 ≤ (n : ℤ) - 1 then landingR L ((n : ℤ) - 1).toNat else 0) := by
  have h := sum_group_orders (L := L) s a
    (fun z : ℤ => if 1 ≤ z - 1 then landingR L (z - 1).toNat else 0) (RingHom.id _)
  simp only [RingHom.id_apply] at h
  rw [← h]
  unfold jacobiForm
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have e : (j : ℤ) - k + a - 1 = (j : ℤ) + a - k - 1 := by ring
  rw [e]
  have hc : ((L.M : ℤ) - a < j) ↔ L.M < j + a := by omega
  simp only [hc]
  ring

/-- The current of the clock series: `∑_n C_{a,n-a} [u^{n-1}] R(u) = J_a`. -/
theorem sum_weight_clock (s a : ℕ) :
    ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s a n * PowerSeries.coeff (n - 1) (clockSeries L s)
      = jacobiForm (landingArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a := by
  rw [jacobiForm_eq_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  rw [coeff_clockSeries_pos s (n - 1) (by omega) (by omega), if_pos (by omega)]
  congr 2
  omega

/-- **The landing gradient equation from one cutoff equation.**  The cutoff equation `CutoffEq`
of a single cutoff `a`, at every outside input, together with the whole-response data `d` of the
native lists of the landing and the nonvanishing of `H_a` and `J_a`, gives `LandingGradientEq`. -/
theorem landingGradientEq_of_cutoffEq {s t : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (β τ a : ℕ) (hcut : ∀ o, CutoffEq L s t L.μ.period.toNat B₀ C₀ β τ a o)
    (hH : ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s a n *
        PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0)
    (hJ : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a ≠ 0) :
    LandingGradientEq L s t σ := by
  have hBf : (fun b => (B₀ b : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext hB
  have hCf : (fun c => (C₀ c : ℤ)) = listOf (landingColsOrd L t) (landingRows L).card :=
    funext hC
  refine landingGradientEq_of_cutoff hw σ d (Finset.Icc 2 L.M)
    (fun n hn => by simpa [Finset.mem_Icc] using hn) (fun n => cutoffWeight L s a n)
    (fun j n => cutoffWeight_const s a n j) (cutoffPotential L s t L.μ.period.toNat B₀ C₀ β τ a)
    (fun o => ?_) hH (by rwa [sum_weight_clock])
  have h := (cutoffEq_iff_grouped (L := L) s t L.μ.period.toNat B₀ C₀ β τ a o).mp (hcut o)
  rw [← hBf, ← hCf]
  simpa only [outResp_eq_wholeResp s t L.μ.period.toNat rfl B₀ C₀ o] using h

/-- **`ph:ordinary-gradient` at a landing from the baseline data.**  With the baseline data of
the landing and its half-turn, the wave transports, the whole-response data `d` of the native
lists, and the nonvanishing of `H_2` and `J_2`, the diagonal gradient equation holds at the
cutoff two (`LandingGradientEq`, the hypothesis `heq` of `first_response_of_gradient`). -/
theorem landingGradientEq_of_baselineJ {s t r v : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransports L s t r v B₀ C₀ Q β)
    (hH : ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s 2 n *
        PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0)
    (hJ : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0) :
    LandingGradientEq L s t σ := by
  subst hr
  have h3 : 3 ≤ L.M := L.span_ge
  exact landingGradientEq_of_cutoffEq hw σ d B₀ C₀ hB hC β τ 2
    (fun o => cutoffEquations_of_baselineJ L D hτ T 2 (by omega) (by omega) o) hH hJ

end SkewRibbonRecognition.Comparison
