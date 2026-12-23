/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralOriginalLaurent

/-!
# Lifting the regular central trace to original low coefficients

Reduction at infinity is injective on the field omitting the selected
raw. Thus the proof does not need an ordering on an abstract residue field:
its resulting low square identity is returned to the original field.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationClock

open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

/-- Restrict the actual omitted-raw field into the infinity valuation ring. -/
def centralOmittedRegular (S : ℕ) :
    centralOtherRaws S →+* (centralInfinity S).valuationSubring :=
  Subring.inclusion (show (centralOtherRaws S).toSubring ≤
    (centralInfinity S).valuationSubring.toSubring from fun _ hx => central_infinity_other hx)

/-- The genuine constant coefficient restricted to the omitted-raw field. -/
def centralOmittedResidue (S : ℕ) :
    centralOtherRaws S →+* IsLocalRing.ResidueField (centralInfinity S).valuationSubring :=
  (IsLocalRing.residue (centralInfinity S).valuationSubring).comp (centralOmittedRegular S)

/-- Low quantities lift uniquely from their regular coefficient. -/
theorem central_omitted_residue_injective (S : ℕ) : Function.Injective (centralOmittedResidue S) :=
  (centralOmittedResidue S).injective

/-- Interpret a matrix known to be low as a matrix over the actual omitted
coefficient field, without selecting a new coordinate. -/
def centralOmittedMatrix {I J : Type*} (S : ℕ) (A : Matrix I J CohField)
    (hA : ∀ i j, A i j ∈ centralOtherRaws S) : Matrix I J (centralOtherRaws S) :=
  Matrix.of fun i j => ⟨A i j, hA i j⟩

/-- The low-matrix map agrees with the actual constant term taken after the
physical derivative. This is the bridge between the two coefficient carriers. -/
theorem central_omitted_matrix_regular_map {I J : Type*}
    (S : ℕ) (A : Matrix I J CohField) (hA : ∀ i j, A i j ∈ centralOtherRaws S) :
    (centralOmittedMatrix S A hA).map (centralOmittedResidue S) =
      (regularMatrix (centralInfinity S) A (fun i j => central_infinity_other (hA i j))).map
        (IsLocalRing.residue (centralInfinity S).valuationSubring) := by
  apply Matrix.ext
  intro i j
  rfl

private theorem central_stride_toeplitz {d : ℕ} (q : ℕ) :
    ordinaryStrideShift CohField d q =
      Shields.toeplitzLower (fun k => if k = q then 1 else 0) d := by
  apply Matrix.ext
  intro i j
  simp only [ordinaryStrideShift, Matrix.of_apply, Shields.toeplitzLower_apply]
  by_cases hji : j.val ≤ i.val
  · have he : i.val = j.val + q ↔ i.val - j.val = q := by omega
    simp only [ite_eq_left hji, he]
  · have he : i.val ≠ j.val + q := by omega
    rw [ite_eq_right he, ite_eq_right hji]

private theorem central_toeplitz_pair_commutes {d : ℕ} (a b : ℕ → CohField) :
    Commute (Shields.toeplitzLower a d) (Shields.toeplitzLower b d) := by
  change Shields.toeplitzLower a d * Shields.toeplitzLower b d = _
  rw [Shields.toeplitzLower_mul, Shields.toeplitzLower_mul]
  congr 1
  funext k
  unfold Shields.convCoeff
  rw [← Finset.sum_range_reflect (fun j => b (k - j) * a j) (k + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range_succ_iff.mp hj
  rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, mul_comm]

/-- The actual regular connection commutes with the reduced physical shift.
Prove commutation in the original field, then restrict both factors to the
valuation ring; no commutation is inferred by setting the connection to zero. -/
theorem central_reduced_connection_commutes {d : ℕ} (S q : ℕ) (a : ℕ → CohField)
    (hT : ∀ i j, centralInfinity S (ordinaryStrideShift CohField d q i j) ≤ 1)
    (hW : ∀ i j, centralInfinity S (Shields.toeplitzLower a d i j) ≤ 1) :
    let v := centralInfinity S
    let ρ := IsLocalRing.residue v.valuationSubring
    Commute ((regularMatrix v (ordinaryStrideShift CohField d q) hT).map ρ)
      ((regularMatrix v (Shields.toeplitzLower a d) hW).map ρ) := by
  let v := centralInfinity S
  let e : v.valuationSubring →+* CohField := v.valuationSubring.toSubring.subtype
  let T := regularMatrix v (ordinaryStrideShift CohField d q) hT
  let W := regularMatrix v (Shields.toeplitzLower a d) hW
  have hc : T * W = W * T := by
    apply Matrix.map_injective (f := e) Subtype.val_injective
    change e.mapMatrix (T * W) = e.mapMatrix (W * T)
    rw [map_mul, map_mul]
    change ordinaryStrideShift CohField d q * Shields.toeplitzLower a d =
      Shields.toeplitzLower a d * ordinaryStrideShift CohField d q
    rw [central_stride_toeplitz]
    exact (central_toeplitz_pair_commutes _ _).eq
  let ρ := IsLocalRing.residue v.valuationSubring
  change ρ.mapMatrix T * ρ.mapMatrix W = ρ.mapMatrix W * ρ.mapMatrix T
  rw [← map_mul, ← map_mul, hc]

/-- The mixed trace pairing commutes with entrywise scalar transport. -/
theorem central_map_tracePair {R K : Type*} [CommRing R] [CommRing K]
    {d : ℕ} (f : R →+* K) (S T A B : Matrix (Fin d) (Fin d) R) :
    f (tracePair S T A B) = tracePair (f.mapMatrix S) (f.mapMatrix T) (f.mapMatrix A)
      (f.mapMatrix B) := by
  unfold tracePair
  rw [← map_mul, ← map_mul, ← map_mul]
  simp only [Matrix.trace, Matrix.diag, map_sum, RingHom.mapMatrix_apply, Matrix.map_apply]

private theorem central_zero_closed_connection {K : Type*} [CommRing K] {d : ℕ}
    (T W : Matrix (Fin d) (Fin d) K) (A : ℕ → Matrix (Fin d) (Fin d) K)
    (L : ℕ) (hEnd : A L = A 0) :
    (∑ i ∈ Finset.range L, Matrix.trace (T * (A (i + 1) - A i) * W)) = 0 := by
  let f (i : ℕ) := Matrix.trace (T * A i * W)
  have hf : f L = f 0 := congrArg (fun X => Matrix.trace (T * X * W)) hEnd
  have ht := Finset.sum_range_sub f L
  rw [hf, sub_self] at ht
  simpa only [f, mul_sub, sub_mul, Matrix.trace_sub] using ht

private theorem central_map_path_energy {R K : Type*} [CommRing R] [CommRing K] {d : ℕ}
    (ρ : R →+* K) (T : Matrix (Fin d) (Fin d) R) (A : ℕ → Matrix (Fin d) (Fin d) R) (L : ℕ) :
    ρ (∑ i ∈ Finset.range L, tracePair T T (A (i + 1) - A i) (A (i + 1) - A i)) =
      ∑ i ∈ Finset.range L, tracePair (ρ.mapMatrix T) (ρ.mapMatrix T)
        (ρ.mapMatrix (A (i + 1)) - ρ.mapMatrix (A i))
        (ρ.mapMatrix (A (i + 1)) - ρ.mapMatrix (A i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [central_map_tracePair, map_sub]

/-- When the two original ends match, the paired regular path comparison
returns the whole energy identity to the original omitted-raw coefficients.
The four moving connections are kept in the residue ring until the physical
endpoint term vanishes. This is the closed-end use of `PathEnergy`. -/
theorem central_closed_path_energy_lifts {d : ℕ} (S : ℕ)
    (T F₁ F₂ : Matrix (Fin d) (Fin d) (centralOtherRaws S))
    (A₁ A₂ : ℕ → Matrix (Fin d) (Fin d) (centralOtherRaws S)) (L : ℕ)
    (W₁ W₂ V₁ V₂ : Matrix (Fin d) (Fin d) (IsLocalRing.ResidueField (centralInfinity S).valuationSubring))
    (hEnd : A₁ L = A₁ 0)
    (hNode : ∀ i ≤ L, A₁ i + A₂ i = F₁ + F₂) :
    let ρ := centralOmittedResidue S
    let t := ρ.mapMatrix T
    let A₁' := fun i => ρ.mapMatrix (A₁ i)
    let A₂' := fun i => ρ.mapMatrix (A₂ i)
    let F₁' := fun _ : ℕ => ρ.mapMatrix F₁
    let F₂' := fun _ : ℕ => ρ.mapMatrix F₂
    Commute t W₁ → Commute t W₂ → Commute t V₁ → Commute t V₂ →
    pathEdgeTrace t W₁ A₁' L + pathEdgeTrace t W₂ A₂' L =
      pathEdgeTrace t V₁ F₁' L + pathEdgeTrace t V₂ F₂' L →
    pathSelfTrace t A₁' L + pathSelfTrace t A₂' L =
      pathSelfTrace t F₁' L + pathSelfTrace t F₂' L →
    (∑ i ∈ Finset.range L, tracePair T T (A₁ (i + 1) - A₁ i) (A₁ (i + 1) - A₁ i)) = 0 := by
  let ρ := centralOmittedResidue S
  let t := ρ.mapMatrix T
  let A₁' := fun i => ρ.mapMatrix (A₁ i)
  let A₂' := fun i => ρ.mapMatrix (A₂ i)
  let F₁' := ρ.mapMatrix F₁
  let F₂' := ρ.mapMatrix F₂
  dsimp only
  intro hW₁ hW₂ hV₁ hV₂ hEdge hSelf
  have hnode (i : ℕ) (hi : i ≤ L) : A₁' i + A₂' i = F₁' + F₂' := by
    have he := congrArg ρ.mapMatrix (hNode i hi)
    simpa only [A₁', A₂', F₁', F₂', map_add] using he
  have hTwo : (2 : IsLocalRing.ResidueField (centralInfinity S).valuationSubring) ≠ 0 := by
    intro h
    have hh : ρ 2 = ρ 0 := by simpa only [map_ofNat, map_zero] using h
    exact two_ne_zero (central_omitted_residue_injective S hh)
  have h := paired_path_polarization t W₁ W₂ V₁ V₂ F₁' F₂' A₁' A₂' L
    hW₁ hW₂ hV₁ hV₂ (mul_right_injective₀ hTwo) hnode hEdge hSelf
  have hEnd' : A₁' L = A₁' 0 := congrArg ρ.mapMatrix hEnd
  have hzero := central_zero_closed_connection t (W₁ - W₂) A₁' L hEnd'
  apply central_omitted_residue_injective S
  change ρ (∑ i ∈ Finset.range L, tracePair T T (A₁ (i + 1) - A₁ i)
    (A₁ (i + 1) - A₁ i)) = ρ 0
  rw [map_zero, central_map_path_energy]
  exact h.trans hzero

end

end SkewRestorationClock
