-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedFirstPotential.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedFirstPotential.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedFirstPotential.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedReturnJet
import SkewRibbonRecognition.Comparison.LandingStageC5Half
import SkewRibbonRecognition.Cofaces.MixedBaselineJ
import SkewRibbonRecognition.Comparison.LandingStageCWeights

/-!
# The first mixed potential at cutoff two

Formalizes `ph:intercept-exclusion`: the first surviving return grade forces the neutral
potential derivative to be the negative clock derivative of the first response.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset SkewGluing MvPolynomial SkewRibbonRecognition.Endpoints

private theorem regroup_two {K : Type*} [CommRing K] (M : ℕ)
    (A : ℕ → ℕ → K) (f : ℤ → K) :
    ∑ j ∈ Icc 1 M, ∑ k ∈ range M,
      A j k * ((if k < 2 then 1 else 0) - (if M < j + 2 then 1 else 0)) * f ((j : ℤ) + 2 - k) =
    ∑ n ∈ Icc 2 M, wsum M n A * f n := by
  classical
  unfold wsum
  simp only [Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  let z : ℤ := (j : ℤ) + 2 - k
  by_cases hz : 2 ≤ z ∧ z ≤ M
  · have he : (z.toNat : ℤ) = z := by omega
    rw [Finset.sum_eq_single_of_mem z.toNat (Finset.mem_Icc.mpr (by omega))]
    · change (if z = (z.toNat : ℤ) then _ else _) * f z.toNat = _
      rw [ite_eq_left he.symm, he, zsmul_eq_mul]
      split_ifs <;> simp_all [z]
    · intro n _ hn
      have hne : z ≠ n := fun h => hn (by omega)
      change (if z = (n : ℤ) then _ else _) * _ = _
      rw [ite_eq_right hne, zero_mul]
  · have h0 := cutoffTerm_eq_zero M 2 j k hj hk hz (K := K)
    rw [h0, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hne : z ≠ n := fun h => hz (by have := Finset.mem_Icc.mp hn; omega)
    change (if z = (n : ℤ) then _ else _) * _ = _
    rw [ite_eq_right hne, zero_mul]

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition
open Comparison Finset Polynomial

/-- In the first surviving grade only the linear return contributes. -/
theorem first_splice_pin {K ι : Type*} [Field K] (I : Finset ι) (μ : ℕ)
    (A H B : ι → K[X]) (u v : K)
    (hA : ∀ i ∈ I, ∀ j < μ, (A i).coeff j = 0)
    (hH0 : ∀ i ∈ I, (H i).coeff 0 = 0) (hB0 : ∀ i ∈ I, (B i).coeff 0 = 0)
    (hB1 : ∀ i ∈ I, (B i).coeff 1 = v * (H i).coeff 1)
    (hfull : ∑ i ∈ I, A i * B i + Polynomial.C u * (∑ i ∈ I, A i * H i) = 0)
    (hne : (∑ i ∈ I, (A i).coeff μ * (H i).coeff 1) ≠ 0) : u = -v := by
  classical
  have h := congrArg (fun p : K[X] => p.coeff (μ+1)) hfull
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
  have h0 : (∑ i ∈ I, (A i * H i).coeff (μ+1)) = ∑ i ∈ I, (A i).coeff μ * (H i).coeff 1 := by
    exact Finset.sum_congr rfl fun i hi => coeff_mul_aux _ _ μ (hA i hi) (hH0 i hi)
  have h1 : (∑ i ∈ I, (A i * B i).coeff (μ+1)) = v * ∑ i ∈ I, (A i).coeff μ * (H i).coeff 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_mul_aux _ _ μ (hA i hi) (hB0 i hi), hB1 i hi]; ring
  rw [h0, h1, ← add_mul] at h
  have hsum := (mul_eq_zero.mp h).resolve_right hne
  linear_combination hsum

/-- At a half-turn the actual first splice, rather than a pointwise nonzero
value of the specialized Jacobi current, supplies the cancellable grade. -/
theorem first_splice_pin_landing {L : LandingData} (s : ℕ) (hHT : HalfTurnPair L)
    (B : ℕ → (CoordField (LandingCoords L))[X]) (U v : CoordField (FineCoords L))
    (hB0 : ∀ n ∈ Icc 2 L.M, (B n).coeff 0 = 0)
    (hB1 : ∀ n ∈ Icc 2 L.M, (B n).coeff 1 = fineMap L v *
      landingEvMix L s (plainLetter ((n : ℤ)-1)))
    (hcut :
      let A := fun n => (scaleEps (plainWeight L n)).map (landingEvMix L s)
      let H := fun n : ℕ => Polynomial.X * Polynomial.C (landingEvMix L s (plainLetter ((n : ℤ)-1)))
      ∑ n ∈ Icc 2 L.M, A n * B n + Polynomial.C (fineMap L U) *
        (∑ n ∈ Icc 2 L.M, A n * H n) = 0) : U = -v := by
  classical
  obtain ⟨μ, hlow, hne⟩ := landingFirstSplice_of_halfTurn L hHT
  let A := fun n => (scaleEps (plainWeight L n)).map (landingEvMix L s)
  let H := fun n : ℕ => Polynomial.X * Polynomial.C (landingEvMix L s (plainLetter ((n : ℤ)-1)))
  have h0 (n : ℕ) : (H n).coeff 0 = 0 := by simp [H]
  have h1 (n : ℕ) : (H n).coeff 1 = landingEvMix L s (plainLetter ((n : ℤ)-1)) := by
    simp [H]
  have hA (n i : ℕ) : (A n).coeff i = landingEvMix L s (gradeWeight L i n) := by
    rw [show (A n).coeff i = landingEvMix L s ((scaleEps (plainWeight L n)).coeff i) from
      Polynomial.coeff_map _ _, coeff_scaleEps_plainWeight]
  have hJ : ∑ n ∈ Icc 2 L.M, (A n).coeff μ * (H n).coeff 1 =
      landingEvMix L s (gradeSplice L μ) := by
    rw [gradeSplice, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_mul, h1, hA, mul_comm]
  apply (fineMap L).injective
  rw [map_neg]
  refine first_splice_pin (Icc 2 L.M) μ A H B _ _
    (fun n _ i hi => by rw [hA, gradeWeight_lt L hlow hi, map_zero])
    (fun n _ => h0 n) hB0 (fun n hn => by rw [h1, hB1 n hn]) hcut ?_
  rw [hJ]
  exact (map_ne_zero_iff _ (landingEvMix_injective L s)).mpr hne

end SkewRibbonRecognition

namespace SkewRibbonRecognition.Comparison
open Finset SkewGluing MvPolynomial SkewRibbonRecognition.Endpoints

variable {L : LandingData}

local notation "K" => CoordField (LandingCoords L)
local notation "Eps" => Polynomial (CoordField (LandingCoords L))

private theorem plainLetter_pos (s : ℕ) {n : ℤ} (hn : 1 ≤ n) :
    landingEvMix L s (plainLetter n) = landingR L n.toNat := by
  unfold plainLetter
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  exact landingEvMix_x L s ⟨n.toNat, by omega⟩

private theorem eps_liftMix (s : ℕ) (P : CoordRing) :
    epsLetters L (liftMix L s P) = (scaleEps P).map (landingEvMix L s) := by
  have h : (epsLetters L).comp (liftMix L s) = (Polynomial.mapRingHom (landingEvMix L s)).comp scaleEps := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · exact congrArg (fun f : ℚ →+* Eps => f r) (RingHom.ext_rat
        (((epsLetters L).comp (liftMix L s)).comp MvPolynomial.C)
        (((Polynomial.mapRingHom (landingEvMix L s)).comp scaleEps).comp MvPolynomial.C))
    · cases o with
      | none =>
        simp [epsLetters, liftMix, graftMix, scaleEps, landingEvMix_rho, fineMap_coordElt, fineEmb_clockG]
        rfl
      | some j =>
        simp [epsLetters, liftMix, graftMix, scaleEps, landingEvMix_x]
  exact congrArg (fun f : CoordRing →+* Eps => f P) h

private theorem arrPoly_eq_lift (s j k : ℕ) :
    arrPoly L s j k = liftMix L s (plainAdj (cellProfile L.V).2 j k -
      plainAdj (cellProfile L.V').2 j k) := by
  apply returnedLetters_independent (L := L)
  rw [arrPoly_eval, eval₂_liftMix]
  unfold mixedArray
  rw [absAdj_eq_scaleEps, absAdj_eq_scaleEps, ← map_sub, evalOne_scaleEps]

private theorem wsum_eps (s n : ℕ) :
    wsum L.M n (fun j k => epsLetters L (arrPoly L s j k)) =
      (scaleEps (plainWeight L n)).map (landingEvMix L s) := by
  let e : CoordRing →+* Eps := (Polynomial.mapRingHom (landingEvMix L s)).comp scaleEps
  change _ = e (plainWeight L n)
  rw [plainWeight, show e (wsum L.M n _) = e.toAddMonoidHom (wsum L.M n _) from rfl, wsum_map]
  refine congrArg (wsum L.M n) ?_
  funext j k
  rw [arrPoly_eq_lift, eps_liftMix]
  rfl

private theorem eps_letterPolyZ (z : ℤ) (hz : 1 ≤ z) :
    epsLetters L (letterPolyZ L z) = Polynomial.X * Polynomial.C (landingR L z.toNat) := by
  rw [letterPolyZ, dite_eq_left hz]
  exact MvPolynomial.eval₂_X _ _ _

private theorem eps_jac_two (s : ℕ) :
    epsLetters L (jacPoly L s 2) = ∑ n ∈ Icc 2 L.M,
      (scaleEps (plainWeight L n)).map (landingEvMix L s) *
        (Polynomial.X * Polynomial.C (landingEvMix L s (plainLetter ((n : ℤ) - 1)))) := by
  unfold jacPoly
  rw [jacobiForm_map]
  have e : jacobiForm (fun j k => epsLetters L (arrPoly L s j k))
      (fun z => epsLetters L (letterPolyZ L z)) L.M 2 =
      ∑ n ∈ Icc 2 L.M, wsum L.M n (fun j k => epsLetters L (arrPoly L s j k)) *
        epsLetters L (letterPolyZ L ((n : ℤ) - 1)) := by
    rw [← regroup_two L.M _ (fun z => epsLetters L (letterPolyZ L (z - 1)))]
    unfold jacobiForm
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have h : (L.M : ℤ) - 2 < j ↔ L.M < j + 2 := by omega
    simp only [Nat.cast_ofNat, h]
    rw [show (j : ℤ) - k + 2 - 1 = (j : ℤ) + 2 - k - 1 by ring]
    ring
  rw [e]
  exact Finset.sum_congr rfl fun n hn => by
    have hp : 1 ≤ (n : ℤ) - 1 := by have := Finset.mem_Icc.mp hn; omega
    rw [wsum_eps, eps_letterPolyZ _ hp, plainLetter_pos s hp]

private theorem eps_rep_zero (s : ℕ) (x : CoordField (FineCoords L)) :
    epsLetters L (repPoly L s x 0) = Polynomial.C (fineMap L x) := by
  obtain ⟨hw, he⟩ := repPoly_spec (L := L) s x 0
  have hC : repPoly L s x 0 = MvPolynomial.C x := by
    apply returnedLetters_independent (L := L)
    rw [he, MvPolynomial.eval₂_C, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_mixedTwistMap]
  rw [hC]
  simp [epsLetters]

private theorem eps_rep_pos_constant (s : ℕ) (x : CoordField (FineCoords L)) (p : ℕ) (hp : 0 < p) :
    (epsLetters L (repPoly L s x p)).coeff 0 = 0 := by
  have h : (Polynomial.constantCoeff).comp (epsLetters L) = (fineMap L).comp MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [epsLetters]
    · simp [epsLetters]
  have e := congrArg (fun f => f (repPoly L s x p)) h
  change (epsLetters L (repPoly L s x p)).coeff 0 =
    fineMap L (MvPolynomial.constantCoeff (repPoly L s x p)) at e
  have hc := (repPoly_spec (L := L) s x p).1.coeff_eq_zero 0 (by simpa using hp.ne)
  simpa [MvPolynomial.constantCoeff_eq, hc] using e

private theorem mixed_jacobi_one (s : ℕ) :
    jacobiForm (mixedArray L s) (fun z : ℤ => if 1 ≤ z then landingR L z.toNat else 0) L.M 1 = 0 := by
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] at this
  obtain ⟨hcol, hrow⟩ := dup_relations_of_coequal (evalOne (landingEvMix L s)) (cellProfile L.V).2
    (cellProfile L.V').2 hs L.M (span_profile_xi L) (span_profile_xi' L) (landingR L)
    (evalOne_coherentLetter_mix L s)
  have hM : 3 ≤ L.M := L.span_ge
  exact jacobiForm_one _ _ L.M (by omega) (hcol 0 (by omega)) (hrow L.M (by simp; omega))

/-- The cutoff-two piece determines the neutral first potential derivative. -/
theorem mixed_first_potential_of_cutoff_two (s τ : ℕ) (hτ : τ ≤ 1) (hHT : HalfTurnPair L)
    (Ff dT : ℕ → CoordField (FineCoords L))
    (h0 : secondCutoffPiece L s 2 τ Ff dT (1 + τ) = 0) :
    dT (1 + τ) = -partialField (clockG L s) (Ff 1) := by
  classical
  let B := fun n : ℕ => -epsLetters L (repPoly L s (Ff 1) (n - 1))
  let U := dT (1 + τ)
  let v := partialField (clockG L s) (Ff 1)
  refine first_splice_pin_landing s hHT B U v ?_ ?_ ?_
  · intro n hn
    have hh := Finset.mem_Icc.mp hn
    simp [B, eps_rep_pos_constant s _ _ (by omega : 0 < n - 1)]
  · intro n hn
    have hh := Finset.mem_Icc.mp hn
    rw [show (B n).coeff 1 = -(epsLetters L (repPoly L s (Ff 1) (n - 1))).coeff 1 from
      Polynomial.coeff_neg _ _, epsLetters_repPoly_coeff_one L s _ (by omega) (by omega),
      neg_mul, neg_neg, plainLetter_pos s (by omega)]
    rw [show ((n : ℤ) - 1).toNat = n - 1 by omega]
  · have h := piece_specialize s 2 τ Ff dT (1 + τ) h0 (epsLetters L)
    have hT : (∑ m ∈ range (2 + 1), (if 1 + τ ≤ m then
        epsLetters L (repPoly L s (dT (1 + τ)) (m - (1 + τ))) else 0) *
        epsLetters L (jacPoly L s (2 - m + 1 + τ))) =
        Polynomial.C (fineMap L U) * epsLetters L (jacPoly L s 2) := by
      have hj : jacPoly L s 1 = 0 := by
        apply returnedLetters_independent (L := L)
        rw [MvPolynomial.eval₂_zero, eval₂_jacPoly, mixed_jacobi_one]
      dsimp only [U]
      interval_cases τ <;> simp [Finset.sum_range_succ, eps_rep_zero, hj]
    let f : ℤ → Eps := fun z => -(if (1 : ℤ) ≤ z then
      epsLetters L (repPoly L s (Ff 1) (z - 1).toNat) else 0)
    have hF : ∀ n ∈ Icc 2 L.M, f n = B n := by
      intro n hn
      have hh := Finset.mem_Icc.mp hn
      have h1 : (1 : ℤ) ≤ n := by omega
      simp [f, B, h1]
    unfold pieceG at h
    rw [ite_eq_left (by omega : τ ≤ 1 + τ), show 1 + τ - τ = 1 by omega, hT] at h
    change (∑ j ∈ Icc 1 L.M, ∑ k ∈ range L.M, epsLetters L (arrPoly L s j k) *
      (((if k < 2 then 1 else 0) - (if L.M < j + 2 then 1 else 0)) * f ((j : ℤ) + 2 - k))) + _ = 0 at h
    simp only [← mul_assoc] at h
    rw [regroup_two, eps_jac_two] at h
    simp only [wsum_eps] at h
    convert h using 2
    exact Finset.sum_congr rfl fun n hn => by rw [hF n hn]

end SkewRibbonRecognition.Comparison
