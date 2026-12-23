/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ResidueProbeMonic

/-!
# The monic response of an actual numerator at a selected prime

For an actual connected numerator `Z`, given as a profile `P` whose proper cofactor is regular at
the selected prime, the monic response `χ̄_Z` is the residue of the whole divided by the residue of
its top derivative.  It is the Schur complement of the complete proper matrix over the residue
field.  Above the selected span the generator derivative of this Schur complement is the
coefficient of the product of the two endpoint profiles of the proper solve.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial CornerGluing

variable {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)

/-- The complete proper rows of a numerator, excluding only its greatest row. -/
def numeratorRows {k : ℕ} (P : Profile k) : Fin k → ℤ := P.xi ∘ Fin.succ

/-- The complete proper columns of a numerator, excluding only its least column. -/
def numeratorCols {k : ℕ} (P : Profile k) : Fin k → ℤ := P.zeta ∘ Fin.castSucc

/-- The monic response `χ̄_Z` of a numerator at the selected prime. -/
noncomputable def numeratorMonicResponse {k : ℕ} (P : Profile k) : OtherField c.top :=
  c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur)

/-- Regularity of the proper cofactor at the selected prime makes the residue of the complete
proper matrix invertible. -/
theorem numerator_beta_isUnit {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) :
    IsUnit (vertexBetaMatrix c.residueMap (numeratorRows P) (numeratorCols P)) := by
  have hm : vertexBetaMatrix c.residueMap (numeratorRows P) (numeratorCols P) =
      (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map c.residueMap := rfl
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hm]
  intro hz
  apply hreg
  rw [P.pderiv_schur_top, map_mul, map_pow, map_neg, map_one]
  change (-1 : OtherField c.top) ^ k *
    c.residueMap (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det = 0
  rw [RingHom.map_det]
  rw [show (c.residueMap.mapMatrix
    (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc))).det = 0 from hz, mul_zero]

/-- The monic response is the Schur complement of the complete proper matrix in the residue
field: the top-row entry minus the proper-row couplings times the inverse and the column
couplings. -/
theorem numeratorMonicResponse_eq_schur {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0)
    [Invertible (vertexBetaMatrix c.residueMap (numeratorRows P) (numeratorCols P))] :
    c.residueMap (hh (P.xi 0 - 0)) -
        (vertexOutgoing c.residueMap (numeratorCols P) (P.xi 0) *
          ⅟(vertexBetaMatrix c.residueMap (numeratorRows P) (numeratorCols P)) *
          vertexIncoming c.residueMap (numeratorRows P) 0) () () =
      numeratorMonicResponse c P := by
  classical
  let β := vertexBetaMatrix c.residueMap (numeratorRows P) (numeratorCols P)
  let C : Fin k → OtherField c.top := fun i => c.residueMap (hh (numeratorRows P i - 0))
  let B : Fin k → OtherField c.top :=
    fun j => c.residueMap (hh (P.xi 0 - numeratorCols P j))
  let u : Fin k → OtherField c.top := ⅟β *ᵥ C
  let x : Fin (k + 1) → OtherField c.top := Fin.lastCases 1 (fun j => -u j)
  let d : OtherField c.top := c.residueMap (hh (P.xi 0 - 0)) - B ⬝ᵥ u
  have hbeta : β *ᵥ u = C := by
    change β *ᵥ (⅟β *ᵥ C) = C
    rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
  have hsolve : ((jtMatrix P.xi P.zeta).map c.residueMap) *ᵥ x = Pi.single 0 d := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, x, Fin.lastCases_last,
        Fin.lastCases_castSucc, Matrix.map_apply, jtMatrix, Matrix.of_apply, Pi.single_eq_same, d]
      have hz : (P.zeta (Fin.last k)) = 0 := P.zeta_last
      rw [hz]
      simp only [B, numeratorCols, Function.comp_apply, dotProduct]
      simp [sub_eq_add_neg, mul_neg, Finset.sum_neg_distrib, mul_comm, add_comm]
    · have h := congrFun hbeta i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, x, Fin.lastCases_last,
        Fin.lastCases_castSucc, Matrix.map_apply, jtMatrix, Matrix.of_apply,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
      have hz : (P.zeta (Fin.last k)) = 0 := P.zeta_last
      rw [hz]
      simp only [Matrix.mulVec, dotProduct, β, vertexBetaMatrix, Matrix.of_apply, numeratorRows,
        numeratorCols, Function.comp_apply, C] at h
      simp only [mul_neg, Finset.sum_neg_distrib, mul_one]
      exact neg_add_eq_zero.mpr h
  have hmonic := residue_profile_solved_top_is_monic c P x d (by simp [x]) hsolve hreg
  rw [numeratorMonicResponse, ← hmonic]
  have hq : (vertexOutgoing c.residueMap (numeratorCols P) (P.xi 0) * ⅟β *
      vertexIncoming c.residueMap (numeratorRows P) 0) () () = B ⬝ᵥ u := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, vertexOutgoing, vertexIncoming,
      Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, u, B, C, Finset.sum_mul,
      Finset.mul_sum, mul_assoc, Matrix.invOf_eq_nonsing_inv]
    exact Finset.sum_comm
  show c.residueMap (hh (P.xi 0 - 0)) - (vertexOutgoing c.residueMap (numeratorCols P) (P.xi 0) *
      ⅟β * vertexIncoming c.residueMap (numeratorRows P) 0) () () = d
  rw [hq]

/-- The forward coframe `R̄_Z` of the numerator at the selected prime: the profile of the
creation column of its proper solve. -/
noncomputable def numeratorForwardCoframe {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) : LaurentPolynomial (OtherField c.top) :=
  letI := (numerator_beta_isUnit c P hreg).invertible
  endpointProfile (fun i => P.xi 0 - numeratorRows P i)
    (fun i => (vertexOutgoing c.residueMap (numeratorCols P) (P.xi 0) *
      ⅟(vertexBetaMatrix c.residueMap (numeratorRows P) (numeratorCols P))) () i)

/-- The reflected coframe `L̄_Z` of the numerator at the selected prime. -/
noncomputable def numeratorReflectedCoframe {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) : LaurentPolynomial (OtherField c.top) :=
  letI := (numerator_beta_isUnit c P hreg).invertible
  endpointProfile (fun i => numeratorCols P i - 0)
    (fun i => (⅟(vertexBetaMatrix c.residueMap (numeratorRows P) (numeratorCols P)) *
      vertexIncoming c.residueMap (numeratorRows P) 0) i ())

/-- **The residue gradient of the monic response.**  At every surviving generator above the
selected span, the derivative of `χ̄_Z` is the coefficient of `z^{K - j}` in the product of the two
complete coframes of the numerator.  The inverse motion is included. -/
theorem numeratorMonicResponse_gradient {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) (j : ℕ+) (hj : c.top < j) :
    residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩ (numeratorMonicResponse c P) =
      (numeratorForwardCoframe c P hreg * numeratorReflectedCoframe c P hreg).coeff
        (P.xi 0 - 0 - (j : ℤ)) := by
  letI := (numerator_beta_isUnit c P hreg).invertible
  rw [← numeratorMonicResponse_eq_schur c P hreg]
  exact residue_interval_profile_gradient c (numeratorRows P) (numeratorCols P) (P.xi 0) 0 j hj

/-- The monic response has derivative one at the top letter of its numerator. -/
theorem numeratorMonicResponse_top_derivative {k : ℕ} (P : Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) (hj : c.top < P.topVar) :
    residueGeneratorDeriv c.top ⟨P.topVar, ne_of_gt hj⟩ (numeratorMonicResponse c P) = 1 := by
  rw [numeratorMonicResponse_gradient c P hreg P.topVar hj]
  letI := (numerator_beta_isUnit c P hreg).invertible
  unfold numeratorForwardCoframe numeratorReflectedCoframe
  rw [endpointProfile_mul_coeff]
  have htop : ((P.topVar : ℕ+) : ℤ) = P.xi 0 := P.topVar_coe
  have ha (i : Fin k) : 0 < P.xi 0 - numeratorRows P i := by
    have := P.xi_strictAnti (Fin.succ_pos i)
    simp only [numeratorRows, Function.comp_apply]
    omega
  have hb (i : Fin k) : 0 < numeratorCols P i - 0 := by
    have := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    rw [P.zeta_last] at this
    simp only [numeratorCols, Function.comp_apply]
    omega
  rw [htop, sub_zero, sub_self]
  simp only [if_true]
  have h1 : ∀ i : Fin k, ¬ (P.xi 0 - numeratorRows P i = 0) := fun i => (ha i).ne'
  have h2 : ∀ i : Fin k, ¬ (numeratorCols P i - 0 = 0) := fun i => (hb i).ne'
  have h3 : ∀ i j : Fin k, ¬ (P.xi 0 - numeratorRows P i + (numeratorCols P j - 0) = 0) :=
    fun i j => by have := ha i; have := hb j; omega
  have h2' : ∀ i : Fin k, ¬ (numeratorCols P i = 0) := fun i => by have := hb i; omega
  have h3' : ∀ i j : Fin k, ¬ (P.xi 0 - numeratorRows P i + numeratorCols P j = 0) :=
    fun i j => by have := ha i; have := hb j; omega
  simp [h1, h2', h3']

end SkewRestorationBash
