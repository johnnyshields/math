-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedFirstExclusion.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedFirstExclusion.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedFirstExclusion.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedFirstNeutral
import SkewRibbonRecognition.Children.MixedFirstPotential
import SkewRibbonRecognition.Children.HeqAssemble
import SkewRibbonRecognition.Children.MixedMovingTheta
import SkewRibbonRecognition.Children.FirstChainRule

/-!
# Exclusion of the positive clock power

Formalizes `ph:intercept-exclusion`: the cutoffs force the first potential derivative,
and at the neutral top the clipped identity excludes a positive-power clock derivative.
The integration constant is not fixed.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe

variable {L : LandingData}
local notation "K" => CoordField (BigCoords L)

/-- Integrating the monomial computes every positive coefficient of the response.
The integration constant, which can depend on outside coordinates, is not set to zero. -/
theorem mixed_clock_primitive {L : LandingData} (s : ℕ) (f : CoordField (FineCoords L))
    (c : ℚ) (m : ℕ)
    (hd : partialField (clockG L s) f = (c : CoordField (FineCoords L)) *
      coordElt (clockG L s)^m) :
    ∀ n : ℕ, 0 < n → PowerSeries.coeff n (bigTwist L s f) =
      ((c / (m+1 : ℕ) : ℚ) : CoordField (BigCoords L)) *
        PowerSeries.coeff n ((bigCoord L s (clockG L s))^(m+1)) := by
  classical
  let _ : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  let θ := (coordElt (clockG L s) : CoordField (FineCoords L))
  let α : ℚ := c / (m+1 : ℕ)
  let g := f - (α : CoordField (FineCoords L))*θ^(m+1)
  have hθ : partialField (clockG L s) θ = 1 := by simp [θ, partialField_coordElt]
  have hα : partialField (clockG L s) (α : CoordField (FineCoords L)) = 0 := by
    simpa only [eq_ratCast] using (partialField (clockG L s)).map_algebraMap α
  have hconst : partialField (clockG L s) g = 0 := by
    have hmul : (α : CoordField (FineCoords L)) * (m+1) = c := by
      dsimp [α]; push_cast; field_simp
    rw [show g = f - (α : CoordField (FineCoords L))*θ^(m+1) from rfl, map_sub,
      Derivation.leibniz, hα, Derivation.leibniz_pow, hθ, hd]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
    change (c : CoordField (FineCoords L))*θ^m - _ = 0
    linear_combination -(θ^m)*hmul
  have hser := bigTwist_deriv_clock L s g
  rw [hconst, map_zero, zero_mul] at hser
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hd0 := congrArg (PowerSeries.coeff d) hser
  rw [PowerSeries.coeff_derivative, map_zero] at hd0
  have h0 : PowerSeries.coeff (d+1) (bigTwist L s g) = 0 := by
    have hne : (d+1 : CoordField (BigCoords L)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    rcases mul_eq_zero.mp hd0 with h | h <;>
      first | exact h | exact (hne (by exact_mod_cast h)).elim
  have hqmap : bigTwist L s (α : CoordField (FineCoords L)) =
      PowerSeries.C (α : CoordField (BigCoords L)) := by
    exact congrArg (fun h : ℚ →+* PowerSeries (CoordField (BigCoords L)) => h α)
      (RingHom.ext_rat ((bigTwist L s).comp (Rat.castHom (CoordField (FineCoords L))))
        (PowerSeries.C.comp (Rat.castHom (CoordField (BigCoords L)))))
  rw [show g = f - (α : CoordField (FineCoords L))*θ^(m+1) from rfl, map_sub, map_mul,
    map_pow, hqmap, show bigTwist L s θ = _ from bigTwist_coordElt L s _,
    map_sub, PowerSeries.coeff_C_mul, sub_eq_zero] at h0
  exact h0

private theorem first_prefix_congr (M a : ℕ) (ha : 1 ≤ a)
    (κ : K) (g c : ℕ → K) (hg : g M = 0) (hc : c M = 0) (f f' : PowerSeries K)
    (hf : ∀ d, 0 < d → d < M → PowerSeries.coeff d f = PowerSeries.coeff d f') :
    jPrefix (adjDiff κ M g c) M (fun d => PowerSeries.coeff d f) a =
      jPrefix (adjDiff κ M g c) M (fun d => PowerSeries.coeff d f') a := by
  unfold jPrefix
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hi : (M : ℤ) < D + a
  · rw [keyedPrefix_eq_zero_of_gt _ _ _ _ (by omega) hi, zero_mul, zero_mul]
  by_cases h0 : D + a - 1 = 0
  · have hd : D = 1 - (a : ℤ) := by omega
    rw [hd, keyedPrefix_clock_eq_zero _ _ _ (by omega)
      (adjDiff_big κ M g c) (adjDiff_colM κ M g c hg hc)
      (adjDiff_neg κ M g c) (adjDiff_anti κ M g c), zero_mul, zero_mul]
  by_cases hp : 0 ≤ D + a - 1
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact congrArg (_ * ·) (hf (D + a - 1).toNat (by omega) (by omega))
  · rw [ite_eq_right hp, ite_eq_right hp]

private theorem coeff_mapped_clock_pow (s n k : ℕ) (hk : k < 2 * L.M + 1) :
    PowerSeries.coeff k (bigCoord L s (clockG L s) ^ n) =
      (-1 : K)^n * PowerSeries.coeff k
        ((PowerSeries.map (letterAlg L s : CohField →+* K) letterSeries) ^ n) := by
  have h := bigMoving_theta L s (2 * L.M + 1) le_rfl
  have hpt : (⟨(letterAlg L s) (cohLetters 0), theta_mem L s⟩ :
      neutralField (fineBigMap L)) = neutralPoint L (-coordElt (clockG L s)) :=
    Subtype.ext (letterAlg_theta L s)
  rw [hpt, bigMoving_neutralPoint, map_neg, bigTwist_coordElt] at h
  have he := congrArg (fun z => (-z) ^ n) h
  simp only [neg_neg, ← map_neg, ← map_pow] at he
  rw [← sub_eq_zero, ← map_sub, truncMk_eq_zero_iff] at he
  have hc := he k hk
  rw [map_sub, sub_eq_zero] at hc
  have hC : (-1 : PowerSeries K) = PowerSeries.C (-1 : K) := by simp
  rw [hc, map_pow, map_neg, neg_eq_neg_one_mul, mul_pow, hC, ← map_pow,
    PowerSeries.coeff_C_mul]

private theorem bigTwist_rat (s : ℕ) (c : ℚ) :
    bigTwist L s (c : CoordField (FineCoords L)) = PowerSeries.C (c : K) := by
  exact congrArg (fun h : ℚ →+* PowerSeries K => h c)
    (RingHom.ext_rat ((bigTwist L s).comp (Rat.castHom (CoordField (FineCoords L))))
      (PowerSeries.C.comp (Rat.castHom K)))

set_option maxHeartbeats 2500000 in
/-- Once the active first-response pieces and the terminal piece vanish, the
monomial clock derivative is excluded through degree `2*M-1`. -/
theorem mixed_clock_zero_of_first_cutoffs (s τ : ℕ) (hτ : τ ≤ 1) (hHT : HalfTurnPair L)
    (Ff dT : ℕ → CoordField (FineCoords L))
    (hcut : ∀ a, 1 ≤ a → a < L.M → secondCutoffPiece L s a τ Ff dT (1 + τ) = 0)
    (ht : secondCutoffPiece L s L.M τ (fun _ => 0) dT (1 + τ) = 0)
    (q : ℚ) (m : ℕ) (hm : 0 < m)
    (hd : partialField (clockG L s) (Ff 1) = (q : CoordField (FineCoords L)) *
      coordElt (clockG L s) ^ m) : partialField (clockG L s) (Ff 1) = 0 := by
  have hM : 3 ≤ L.M := L.span_ge
  have hpin := mixed_first_potential_of_cutoff_two s τ hτ hHT Ff dT (hcut 2 (by omega) (by omega))
  by_cases hq : q = 0
  · simp [hd, hq]
  exfalso
  let P := (cellProfile L.V).2
  let A := betaDiagramOf P
  let A' := betaDiagramOf P.rotate
  obtain ⟨t, hdet⟩ := exists_hN L s P
  have hspan : span A = L.M := by rw [span_betaDiagramOf, span_profile_xi, Int.toNat_natCast]
  rw [show span (betaDiagramOf P) = L.M from hspan] at hdet
  let h := Function.update (hL L s) L.M t
  let G := coframeOf h A
  let C := coframeOf h A'
  let κ := cornerOf h A
  have hT : IsUnit (properMatrixOf h A).det := by
    have hh := properDet_unit_update L s (Endpoints.betaDiagramOf_connected P) t
    rw [show span (betaDiagramOf P) = L.M from hspan] at hh
    exact hh
  have hκ : κ ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hT.ne_zero
  have hMx : P.xi 0 = L.M := span_profile_xi L
  have hMr : P.rotate.xi 0 = L.M := by
    rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last]
    omega
  have hG : ∀ k, L.M ≤ k → G.coeff k = 0 :=
    fun k hk => coframeOf_coeff_ge P h (by omega)
  have hC : ∀ k, L.M ≤ k → C.coeff k = 0 :=
    fun k hk => coframeOf_coeff_ge P.rotate h (by omega)
  have hD0 := hD0_neutral P h hT hdet L.M (span_profile_xi L)
  let H := PowerSeries.map (letterAlg L s : CohField →+* K) letterSeries
  let α : K := (q / (m + 1 : ℕ) : ℚ) * (-1)^(m+1)
  let f := PowerSeries.C α * H^(m+1)
  let r := PowerSeries.C (-(α * (m+1 : ℕ))) * H^m
  have hα : α ≠ 0 := by
    unfold α
    exact mul_ne_zero (by exact_mod_cast div_ne_zero hq (by positivity : ((m+1 : ℕ) : ℚ) ≠ 0))
      (pow_ne_zero _ (by simp))
  have hf (d : ℕ) (hd0 : d > 0) (hdM : d < L.M) :
      PowerSeries.coeff d (PowerSeries.mk fun i => nuMap s t (repPoly L s (Ff 1) i)) =
        PowerSeries.coeff d f := by
    rw [PowerSeries.coeff_mk, nuMap_repPoly s t _ d hdM, mixed_clock_primitive (L := L) s _ q m hd d hd0]
    change _ = PowerSeries.coeff d (PowerSeries.C α * H^(m+1))
    dsimp only [α]
    rw [PowerSeries.coeff_C_mul, mul_assoc, coeff_mapped_clock_pow s _ d (by omega)]
  have hr (d : ℕ) (hdM : d < L.M) :
      PowerSeries.coeff d (PowerSeries.mk fun i => nuMap s t (repPoly L s (dT (1+τ)) i)) =
        -PowerSeries.coeff d r := by
    rw [PowerSeries.coeff_mk, nuMap_repPoly s t _ d hdM, hpin, hd, map_neg, map_mul, map_pow,
      bigTwist_rat, bigTwist_coordElt, map_neg, PowerSeries.coeff_C_mul]
    change _ = -PowerSeries.coeff d (PowerSeries.C (-(α * (m+1 : ℕ))) * H^m)
    rw [PowerSeries.coeff_C_mul, coeff_mapped_clock_pow s _ d (by omega)]
    simp only [neg_mul, neg_neg]
    have ha : (q / (m + 1 : ℕ) : ℚ) * (m+1 : ℕ) = q := by field_simp
    have ha' : ((q / (m + 1 : ℕ) : ℚ) : K) * (m+1 : ℕ) = q := by exact_mod_cast ha
    dsimp only [α]
    rw [pow_succ]
    change _ = _ * PowerSeries.coeff d (H^m)
    linear_combination ((-1 : K)^m * PowerSeries.coeff d (H^m)) * ha'
  have hcut' (a : ℕ) (ha : 1 ≤ a) (haM : a < L.M) :
      jPrefix (adjDiff κ L.M G.coeff C.coeff) L.M (fun i => PowerSeries.coeff i f) a +
        ∑ b ∈ Icc 2 a, jPrefix (adjDiff κ L.M G.coeff C.coeff) L.M
          (fun i => PowerSeries.coeff i (seriesOf h)) b * PowerSeries.coeff (a-b) r = 0 := by
    have e := piece_one_neutral s hHT (by omega) t hdet a τ hτ ha haM.le Ff dT (hcut a ha haM)
      h rfl P rfl κ G.coeff C.coeff rfl rfl rfl
    change -jPrefix (adjDiff κ L.M G.coeff C.coeff) L.M
      (fun i => PowerSeries.coeff i (PowerSeries.mk fun d => nuMap s t (repPoly L s (Ff 1) d))) a + _ = 0 at e
    rw [first_prefix_congr L.M a ha κ G.coeff C.coeff (hG _ le_rfl) (hC _ le_rfl) _ _ hf] at e
    rw [Finset.sum_congr rfl (fun b hb => by
      have hh := Finset.mem_Icc.mp hb
      rw [hr _ (by omega), mul_neg]), Finset.sum_neg_distrib] at e
    linear_combination -e
  have ht' : ∑ b ∈ Icc 2 L.M, jPrefix (adjDiff κ L.M G.coeff C.coeff) L.M
      (fun i => PowerSeries.coeff i (seriesOf h)) b * PowerSeries.coeff (L.M-b) r = 0 := by
    have e := first_terminal_neutral s hHT (by omega) t hdet τ hτ dT ht h rfl P rfl κ
      G.coeff C.coeff rfl rfl rfl
    rw [Finset.sum_congr rfl (fun b hb => by
      have hh := Finset.mem_Icc.mp hb
      rw [hr _ (by omega), mul_neg]), Finset.sum_neg_distrib, neg_eq_zero] at e
    exact e
  have hk := first_defect_of_cutoffs L.M (by omega) G C hG hC κ hκ (seriesOf h) f r hD0 hcut' ht'
  refine first_power_excluded_at_landing s hHT (m+1) (by omega) ?_
  intro Aa Bb k hk0
  have e := hk k hk0
  have he1 : (clippedOp L.M G C (H^(m+1))).coeff k =
      letterAlg L s ((clippedOp L.M (coframe A) (coframe A') (letterSeries ^ (m+1))).coeff k) := by
    change _ = (letterAlg L s : CohField →+* K)
      ((clippedOp L.M (coframe A) (coframe A') (letterSeries ^ (m+1))).coeff k)
    rw [← Polynomial.coeff_map, ← SkewCoframeRigidity.UnitCase.clippedOp_map,
      map_coframe_neutral s P L.M hMx t, map_coframe_neutral s P.rotate L.M hMr t, map_pow]
  have he2 := map_defect_neutral s P L.M (span_profile_xi L) t
  change _ = clippedOp L.M G C (seriesOf h) at he2
  change (clippedOp L.M G C (PowerSeries.C α * H^(m+1))).coeff k +
    PowerSeries.coeff k (((clippedOp L.M G C (seriesOf h)) : PowerSeries K) *
      (PowerSeries.C (-(α * (m+1 : ℕ))) * H^m)) = 0 at e
  rw [SkewCoframeRigidity.UnitCase.clippedOp_C_mul, Polynomial.coeff_C_mul, he1, ← he2] at e
  rw [mul_left_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul] at e
  have he3 : (↑(Polynomial.map (letterAlg L s : CohField →+* K) (defect A A')) :
      PowerSeries K) * H^m =
      PowerSeries.map (letterAlg L s : CohField →+* K)
        (letterSeries ^ m * (defect A A' : PowerSeries CohField)) := by
    rw [map_mul, map_pow, Polynomial.polynomial_map_coe, mul_comm]
  rw [he3, PowerSeries.coeff_map] at e
  rw [map_mul, map_natCast, Nat.add_sub_cancel]
  apply (mul_left_cancel₀ hα)
  change α * (letterAlg L s : CohField →+* K)
    ((clippedOp L.M (coframe A) (coframe A') (letterSeries ^ (m+1))).coeff k) =
    α * (((m + 1 : ℕ) : K) * (letterAlg L s : CohField →+* K)
      (PowerSeries.coeff k (letterSeries ^ m * (defect A A' : PowerSeries CohField))))
  change α * (letterAlg L s : CohField →+* K)
    ((clippedOp L.M (coframe A) (coframe A') (letterSeries ^ (m+1))).coeff k) +
    -(α * ((m + 1 : ℕ) : K)) * (letterAlg L s : CohField →+* K)
      (PowerSeries.coeff k (letterSeries ^ m * (defect A A' : PowerSeries CohField))) = 0 at e
  linear_combination e

end SkewRibbonRecognition
