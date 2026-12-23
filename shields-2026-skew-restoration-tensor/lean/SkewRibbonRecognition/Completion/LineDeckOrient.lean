-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckOrient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckOrient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckOrient.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckWholeK
import SkewRibbonRecognition.Completion.LineDeckAllJ
import SkewRibbonRecognition.Comparison.LandingWave2Range
import SkewRibbonRecognition.Comparison.LandingWave2Const
import SkewRibbonRecognition.Comparison.LandingStageCWeights

/-!
# One coarse orientation of the wave equation, grouped by the order of the response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-gradient` in the unfurled form used when the two coarse boards need not be
half-turns of one another: one orientation of the wave equation
`∑_{j,k} ΔA(j,k) ([a ≤ k] F_{j-k+a} + ∑_ℓ R_ℓ T'_{...}) = 0` is
`∑_n W_n F_n + ∂S = 0` with the unfurled weights `W_n = ∑_{j-k+a=n, k≥a} ΔA(j,k)`, `0 ≤ n ≤ M`,
and the potential `S` the baseline form of the unprimed record.

* `unfW L s a n`: the weight `W_n`; `unfW_one`: `W_1 = -K_a`.
* `respPart_eq_sum`: the response part regrouped by the order.
* `orientationSum_der`: the outside derivative of the baseline form.
* `unfurled_whole_cutoff`: for every outside input the grouped equation with the whole response.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

section Group

variable {K : Type*} [CommRing K]

/-- The response part regrouped by the order `n = j + a - k`. -/
theorem respPart_eq_sum (A : ℕ → ℕ → K) (F : ℤ → K) (hF : ∀ n < 0, F n = 0) (M a : ℕ) :
    respPart A F M a = ∑ n ∈ Finset.range (M + 1),
      (∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
        if a ≤ k ∧ (j : ℤ) + a - k = (n : ℤ) then A j k else 0) * F (n : ℤ) := by
  unfold respPart
  simp only [Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_range.mp hk
  by_cases hak : a ≤ k
  · by_cases hn : 0 ≤ (j : ℤ) + a - k
    · rw [if_pos hak, Finset.sum_eq_single (((j : ℤ) + a - k).toNat)]
      · rw [if_pos ⟨hak, by omega⟩]
        congr 2; omega
      · intro n _ hne
        rw [if_neg (by omega)]; simp
      · intro h; exfalso; apply h
        rw [Finset.mem_range]; omega
    · rw [if_pos hak, hF _ (by omega), mul_zero]
      exact Finset.sum_eq_zero fun n _ => by rw [if_neg (by omega)]; simp
  · rw [if_neg hak, mul_zero]
    exact Finset.sum_eq_zero fun n _ => by rw [if_neg (by omega)]; simp

end Group

section Landing

variable {L : LandingData}

/-- The unfurled weight `W_n = ∑_{j-k+a=n, k≥a} ΔA(j,k)`. -/
noncomputable def unfW (L : LandingData) (s a n : ℕ) : CoordField (LandingCoords L) :=
  ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
    if a ≤ k ∧ (j : ℤ) + a - k = (n : ℤ) then landingArray L s j k else 0

theorem unfW_const (s a n : ℕ) (o : OutIn L) :
    partialField (inCoord L o) (unfW L s a n) = 0 := by
  classical
  unfold unfW
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs
  · exact partialField_landingArray s o j k
  · exact map_zero _

/-- `W_1 = -K_a`. -/
theorem unfW_one (s a : ℕ) : unfW L s a 1 = -LineTail.landingK L s a := by
  unfold unfW LineTail.landingK
  rw [neg_neg]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  by_cases h : (j : ℤ) - k = 1 - (a : ℤ)
  · rw [if_pos h, if_pos ⟨by omega, by push_cast; omega⟩]
  · rw [if_neg h, if_neg (fun h' => h (by push_cast at h'; omega))]

/-- The baseline form is a linear form in the record with outside-constant coefficients. -/
theorem orientationSum_der (s : ℕ) (o : OutIn L) (T : ℕ → CoordField (LandingCoords L))
    (M τ : ℕ) :
    partialField (inCoord L o) (orientationSum (landingArray L s) (landingR L) T M τ false) =
      orientationSum (landingArray L s) (landingR L)
        (fun n => partialField (inCoord L o) (T n)) M τ false := by
  classical
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have h1 : ∀ x y : CoordField (LandingCoords L), partialField (inCoord L o) x = 0 →
      partialField (inCoord L o) (x * y) = x * partialField (inCoord L o) y := by
    intro x y hx
    rw [Derivation.leibniz, hx]; simp [smul_eq_mul]
  unfold orientationSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1 _ _ (partialField_landingArray s o j k), map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h1 _ _ (partialField_landingR o ℓ)]
  congr 1
  split_ifs <;> simp

/-- The record of the row `β` shifted by `u^{M-a}`: `T_n = L_{n-(M-a)}` for `n ≥ M - a`. -/
noncomputable def shiftedRecord (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (β a : ℕ) (n : ℕ) : CoordField (LandingCoords L) :=
  if L.M - a ≤ n then landingRecord L s t r B₀ C₀ β (n - (L.M - a)) else 0

theorem waveRecord_eq (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (β a : ℕ)
    (p : OutsideP L.μ.E L.μ.width) (n : ℕ) :
    waveRecord L s t r B₀ C₀ β p a n =
      partialField (inCoord L (.inl p)) (shiftedRecord L s t r B₀ C₀ β a n) := by
  unfold waveRecord shiftedRecord
  split_ifs
  · rfl
  · exact (map_zero _).symm

theorem waveRecordG_eq (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (β a : ℕ)
    (g : OutsideG L.μ.E L.μ.width) (n : ℕ) :
    waveRecordG L s t r B₀ C₀ β g a n =
      partialField (inCoord L (.inr g)) (shiftedRecord L s t r B₀ C₀ β a n) := by
  unfold waveRecordG shiftedRecord
  split_ifs
  · rfl
  · exact (map_zero _).symm

/-- **One coarse orientation of the wave equation, grouped by the order of the whole response.**
For every outside input `o` of either kind,
`∑_{n=0}^{M} W_n F_{n,o} + ∂_o S = 0`, with `W_n = ∑_{j-k+a=n, k≥a} ΔA(j,k)` and `S` the
baseline form of the shifted record. -/
theorem unfurled_whole_cutoff {s t r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ}
    (H : BaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat) (a : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ L.M) (hden : ∀ g, DenWaveCurrent L s t r v B₀ C₀ Q g a) (o : OutIn L) :
    ∑ n ∈ Finset.range (L.M + 1), unfW L s a n *
        wholeResp L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) n o
      + partialField (inCoord L o) (orientationSum (landingArray L s) (landingR L)
          (shiftedRecord L s t r B₀ C₀ β a) L.M τ false) = 0 := by
  rw [orientationSum_der]
  rcases o with p | g
  · have E := landing_wave_numerator_range L H p a ha haM
    rw [respPart_eq_sum _ _ (fun n hn => by simp [landingResp, coeffZ, hn])] at E
    have hrec : (fun n => partialField (inCoord L (.inl p)) (shiftedRecord L s t r B₀ C₀ β a n))
        = waveRecord L s t r B₀ C₀ β p a := funext fun n => (waveRecord_eq s t r B₀ C₀ β a p n).symm
    rw [hrec]
    convert E using 2
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold unfW
    have := outResp_eq_wholeResp (L := L) s t r hr B₀ C₀ (.inl p) n
    rw [← this]; rfl
  · have E := landing_wave_denominator_range L H g a haM (hden g)
    rw [respPart_eq_sum _ _ (fun n hn => by simp [landingRespG, coeffZ, hn])] at E
    have hrec : (fun n => partialField (inCoord L (.inr g)) (shiftedRecord L s t r B₀ C₀ β a n))
        = waveRecordG L s t r B₀ C₀ β g a := funext fun n => (waveRecordG_eq s t r B₀ C₀ β a g n).symm
    rw [hrec]
    convert E using 2
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold unfW
    have := outResp_eq_wholeResp (L := L) s t r hr B₀ C₀ (.inr g) n
    rw [← this]; rfl

/-- **The unfurled current as a sum over the orders.** -/
theorem unfJ_eq_sum (s a : ℕ) :
    unfJ (landingArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a
      = -∑ n ∈ Finset.range (L.M + 1), unfW L s a n *
          (fun m : ℤ => if 1 ≤ m - 1 then landingR L (m - 1).toNat else 0) (n : ℤ) := by
  have h := respPart_eq_sum (landingArray L s)
    (fun m : ℤ => if 1 ≤ m - 1 then landingR L (m - 1).toNat else 0)
    (fun n hn => by simp; omega) L.M a
  have e : unfJ (landingArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a
      = -respPart (landingArray L s)
          (fun m : ℤ => if 1 ≤ m - 1 then landingR L (m - 1).toNat else 0) L.M a := by
    unfold unfJ respPart
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hak : a ≤ k
    · simp only [hak, if_true]
      have : (j : ℤ) - k + a - 1 = (j : ℤ) + a - k - 1 := by ring
      rw [this]
    · simp [hak]
  rw [e, h]
  rfl

/-- **The `J`-sum of the grouped equation is `J_a` of `ph:all-J`** at the returned coordinates:
`∑_{n ≥ 1} (-W_n) R_{n-1} = unfJ + K_a R_0`. -/
theorem J_sum_eq (s a : ℕ) :
    ∑ n ∈ (Finset.range (L.M + 1)).filter (1 ≤ ·),
        (-unfW L s a n) * PowerSeries.coeff (n - 1) (clockSeries L s)
      = unfJ (landingArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a
        + LineTail.landingK L s a * LineTail.landingR0 L s := by
  rw [unfJ_eq_sum, Finset.sum_filter,
    sum_split_range (Finset.range (L.M + 1)) (fun n => if 1 ≤ n then
      (-unfW L s a n) * PowerSeries.coeff (n - 1) (clockSeries L s) else 0),
    sum_split_range (Finset.range (L.M + 1)) (fun n => unfW L s a n *
      (fun m : ℤ => if 1 ≤ m - 1 then landingR L (m - 1).toNat else 0) (n : ℤ))]
  have hM : 1 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  have h1 : (1 : ℕ) ∈ Finset.range (L.M + 1) := Finset.mem_range.mpr (by omega)
  have h0 : (0 : ℕ) ∈ Finset.range (L.M + 1) := Finset.mem_range.mpr (by omega)
  rw [if_pos h1, if_pos h0, if_pos h1, if_pos h0]
  have e2 : ∑ n ∈ (Finset.range (L.M + 1)).filter (2 ≤ ·), (if 1 ≤ n then
      (-unfW L s a n) * PowerSeries.coeff (n - 1) (clockSeries L s) else 0)
      = -∑ n ∈ (Finset.range (L.M + 1)).filter (2 ≤ ·), unfW L s a n *
        (fun m : ℤ => if 1 ≤ m - 1 then landingR L (m - 1).toNat else 0) (n : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [if_pos (by omega), coeff_clockSeries_pos s (n - 1) (by omega) (by omega)]
    simp only
    rw [if_pos (by omega), neg_mul]
    congr 3; omega
  rw [e2, unfW_one]
  simp [LineTail.landingR0, coeff_zero_clockSeries]

/-- **The blocks of the first matrix from one coarse orientation of the wave equation.**  With the
baseline data, the denominator wave currents and the whole data of the native lists, the
unfurled cutoff equation at the cutoff `a` gives
`J_a A_GG = 0` (with `J_a` of `ph:all-J`), `K_a A_PG = 0`, and `H_a A_PP = 0` for the numerator
weight `H_a = R_0 ∑_{n ≥ 1} (-W_n) U_{n-1}`. -/
theorem unfurled_blocks {s t r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ}
    (Hb : BaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat) (a : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ L.M) (hden : ∀ g, DenWaveCurrent L s t r v B₀ C₀ Q g a)
    (d : WholeData L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) L.M)
    (hk : FineKilling L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))) :
    (∀ g g' : OutsideG L.μ.E L.μ.width,
      LineTail.genMap L s (allJ (cellProfile L.V).2 (cellProfile L.V').2 (a : ℤ)) *
        partialField (inCoord L (.inr g')) (wholeResp L s t L.δ (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) 1 (.inr g)) = 0) ∧
    (∀ (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width),
      LineTail.landingK L s a * partialField (inCoord L (.inr g))
        (wholeResp L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 (.inl p)) = 0) ∧
    (∀ p p' : OutsideP L.μ.E L.μ.width,
      (clockElt L s * ∑ n ∈ (Finset.range (L.M + 1)).filter (1 ≤ ·),
        (-unfW L s a n) * PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹) *
        partialField (inCoord L (.inl p')) (wholeResp L s t L.δ (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) 1 (.inl p)) = 0) := by
  obtain ⟨H, J, Km, Φ, hHe, hJe, hKe, hHc, hJc, hKc, hΦc, heq⟩ :=
    gradientEqK_of_cutoff d (Finset.range (L.M + 1)) (fun n hn => by
      rw [Finset.mem_range] at hn; omega) (fun n => -unfW L s a n)
      (fun j n => by rw [map_neg, unfW_const, neg_zero])
      (-orientationSum (landingArray L s) (landingR L) (shiftedRecord L s t r B₀ C₀ β a) L.M τ
        false)
      (fun o => by
        have := unfurled_whole_cutoff Hb hr a ha haM hden o
        rw [map_neg]
        simp only [neg_mul]
        rw [Finset.sum_neg_distrib]
        linear_combination (-1 : CoordField (LandingCoords L)) * this)
  obtain ⟨hPP, hGG, hPG⟩ := blocks_of_gradientEqK hk d H J Km Φ _ hHc hJc hKc hΦc heq
  have hcl := clockElt_ne_zero (L := L) s
  have hJ : J = (clockElt L s)⁻¹ * LineTail.genMap L s
      (allJ (cellProfile L.V).2 (cellProfile L.V').2 (a : ℤ)) := by
    rw [hJe, LineTail.genMap_allJ, ← J_sum_eq]
  have hM : 1 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  refine ⟨fun g g' => ?_, fun p g => ?_, fun p p' => ?_⟩
  · have := hGG g g'
    rw [hJ, mul_assoc] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hcl)
  · have := hPG p g
    rw [hKe, if_pos (Finset.mem_range.mpr (by omega)), neg_mul] at this
    rw [unfW_one] at this
    simpa using this
  · have := hPP p p'
    rw [hHe] at this
    exact this

end Landing

end SkewRibbonRecognition.Comparison
