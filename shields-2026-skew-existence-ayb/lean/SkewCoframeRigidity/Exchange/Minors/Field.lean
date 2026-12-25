/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Minors/Field.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Minors.Kernel
import SkewCoframeRigidity.Exchange.Scaling
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The generic point of the hypersurface `det L_{X_A,Y_A} = 0`

Formalizes `shields-2026-skew-coframe-rigidity.tex`, `thm:finite-exchange`, the passage to the
fraction field of the quotient by the prime `f = det L_{X_A,Y_A}`: the quotient `Q`, its
localization `Λ` at the proper pivot times `L_{00}`, the fraction field `F`, and the Toeplitz
specialization `Λ → E` to the function field of the graph.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

section Construction

variable (S : Setting n)

/-- The set `Σ` of the generic point. -/
noncomputable abbrev genSigma : Finset ℕ := (genericPoint S).sigma

/-- The ring of the generic causal matrix. -/
abbrev CR : Type := CausalRing (genSigma S) S.M

/-- The minor `f = det L_{X_A, Y_A}`. -/
noncomputable def fA : CR S := minorOf (genericL (genSigma S) S.M) S.A

/-- The proper pivot of `L_{X_A,Y_A}`. -/
noncomputable def pm : CR S :=
  ((causalMat (genSigma S) S.M S.A).submatrix Fin.succ Fin.castSucc).det

/-- The entry `L_{00}`. -/
noncomputable def l0 : CR S := genericL (genSigma S) S.M 0 0

theorem fA_ne_zero : fA S ≠ 0 := (irreducible_minor _ _ S.A S.connected_A S.normalized_A le_rfl).ne_zero

theorem fA_prime : Prime (fA S) :=
  (irreducible_minor _ _ S.A S.connected_A S.normalized_A le_rfl).prime

/-- The quotient by `f`. -/
abbrev QR : Type := CR S ⧸ Ideal.span {fA S}

instance : (Ideal.span {fA S}).IsPrime := (Ideal.span_singleton_prime (fA_ne_zero S)).mpr (fA_prime S)

instance : IsDomain (QR S) := Ideal.Quotient.isDomain _

theorem toeplitzHom_fA : toeplitzHom (genSigma S) S.M (fA S) = cohSchur S.A :=
  toeplitzHom_minor (genSigma S) S.M S.A S.normalized_A (show span S.A ≤ S.M from le_rfl)

theorem toeplitzHom_pm : toeplitzHom (genSigma S) S.M (pm S) =
    (-1) ^ n * cohCorner S.A := by
  have h1 := RingHom.map_det (toeplitzHom (genSigma S) S.M : CR S →+* CohRing)
    ((causalMat (genSigma S) S.M S.A).submatrix Fin.succ Fin.castSucc)
  have h2 : (toeplitzHom (genSigma S) S.M : CR S →+* CohRing).mapMatrix
      ((causalMat (genSigma S) S.M S.A).submatrix Fin.succ Fin.castSucc) =
      properMatrixOf (MvPolynomial.X : ℕ → CohRing) S.A := by
    have := toeplitzHom_causalMat (genSigma S) S.M S.A S.normalized_A
      (show span S.A ≤ S.M from le_rfl)
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun this i.succ) j.castSucc
    simpa [properMatrixOf, fullMatrixOf] using this
  unfold pm cohCorner cornerOf
  change (toeplitzHom (genSigma S) S.M : CR S →+* CohRing) _ = _
  rw [h1, h2, ← mul_assoc, ← mul_pow]
  simp

theorem not_dvd_pm : ¬ fA S ∣ pm S := by
  intro h
  have := map_dvd (toeplitzHom (genSigma S) S.M) h
  rw [toeplitzHom_fA, toeplitzHom_pm] at this
  have h2 : cohSchur S.A ∣ cohCorner S.A := by
    have hu : IsUnit ((-1 : CohRing) ^ n) := (isUnit_one.neg).pow n
    exact (hu.dvd_mul_left).mp this
  exact ((cohSchur_irreducible S.A S.connected_A).isRelPrime_iff_not_dvd.mp
    (cohSchur_isRelPrime_cohCorner S.A S.connected_A)) h2

theorem toeplitzHom_l0 : toeplitzHom (genSigma S) S.M (l0 S) = MvPolynomial.X 0 := by
  have := toeplitzHom_genericL (genSigma S) S.M 0 0
  rw [ite_eq_left ⟨le_rfl, Nat.zero_le _⟩] at this
  simpa [l0] using this

theorem not_dvd_l0 : ¬ fA S ∣ l0 S := by
  rintro ⟨c, hc⟩
  have hl : (l0 S).IsHomogeneous 1 := isHomogeneous_genericL _ _ _ _
  have hl0 : l0 S ≠ 0 := by
    intro h0
    have := toeplitzHom_l0 S
    rw [h0, map_zero] at this
    exact MvPolynomial.X_ne_zero 0 this.symm
  have hfdeg : (fA S).totalDegree = n + 1 :=
    (isHomogeneous_minor (genSigma S) S.M S.A).totalDegree (fA_ne_zero S)
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hl0 hc
  have h1 := MvPolynomial.totalDegree_mul_of_isDomain (fA_ne_zero S) hc0
  rw [← hc, hl.totalDegree hl0, hfdeg] at h1
  have hn : n = 0 := by omega
  have hcd : c.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hcd
  have hcc : c.coeff 0 ≠ 0 := fun h => hc0 (by rw [hcd, h]; simp)
  have := congrArg (toeplitzHom (genSigma S) S.M) hc
  rw [toeplitzHom_l0, map_mul, toeplitzHom_fA, hcd, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, MvPolynomial.algebraMap_eq] at this
  apply not_theta_dvd_cohSchur S.A
  refine ⟨MvPolynomial.C (c.coeff 0)⁻¹, ?_⟩
  rw [this, mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hcc]
  simp

/-- The proper pivot times `L_{00}`, in the quotient. -/
noncomputable def dQ : QR S := Ideal.Quotient.mk _ (pm S * l0 S)

theorem dQ_ne_zero : dQ S ≠ 0 := by
  intro h
  rw [dQ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  rcases (fA_prime S).dvd_or_dvd h with h | h
  exacts [not_dvd_pm S h, not_dvd_l0 S h]

/-- The localization of the quotient at the proper pivot times `L_{00}`. -/
abbrev LR : Type := Localization.Away (dQ S)

instance : IsDomain (LR S) :=
  IsLocalization.isDomain_localization (M := Submonoid.powers (dQ S))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (dQ_ne_zero S))

/-- The fraction field of the localization. -/
abbrev FF : Type := FractionRing (LR S)

/-- The canonical map from the generic causal ring. -/
noncomputable def rho : CR S →+* LR S :=
  (algebraMap (QR S) (LR S)).comp (Ideal.Quotient.mk _)

theorem rho_fA : rho S (fA S) = 0 := by
  unfold rho
  simp only [RingHom.comp_apply]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]

theorem algebraMap_QR_injective : Function.Injective (algebraMap (QR S) (LR S)) :=
  IsLocalization.injective (LR S) (powers_le_nonZeroDivisors_of_noZeroDivisors (dQ_ne_zero S))

theorem fA_dvd_of_rho_eq_zero {g : CR S} (h : rho S g = 0) : fA S ∣ g := by
  have h1 : algebraMap (QR S) (LR S) (Ideal.Quotient.mk _ g) = 0 := h
  have h2 := (algebraMap_QR_injective S) (h1.trans (map_zero _).symm)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  exact h2

theorem isUnit_rho_d : IsUnit (rho S (pm S * l0 S)) :=
  IsLocalization.Away.algebraMap_isUnit (dQ S)

theorem isUnit_rho_pm : IsUnit (rho S (pm S)) := by
  have := isUnit_rho_d S
  rw [map_mul] at this
  exact isUnit_of_mul_isUnit_left this

theorem isUnit_rho_l0 : IsUnit (rho S (l0 S)) := by
  have := isUnit_rho_d S
  rw [map_mul] at this
  exact isUnit_of_mul_isUnit_right this

/-- The specialization of the generic causal ring to the generic point of the graph. -/
noncomputable def eps : CR S →+* GenField S :=
  ((evalLetters (genericPoint S).h : CohRing →ₐ[ℚ] GenField S) : CohRing →+* GenField S).comp
    (toeplitzHom (genSigma S) S.M : CR S →+* CohRing)

theorem eps_fA : eps S (fA S) = 0 := by
  unfold eps
  simp only [RingHom.comp_apply]
  change evalLetters (genericPoint S).h (toeplitzHom (genSigma S) S.M (fA S)) = 0
  rw [toeplitzHom_fA, ← schurOf_eq_eval]
  exact (genericPoint S).graph

noncomputable def tauQ : QR S →+* GenField S :=
  Ideal.Quotient.lift (Ideal.span {fA S}) (eps S) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, eps_fA, zero_mul])

theorem tauQ_mk (g : CR S) : tauQ S (Ideal.Quotient.mk _ g) = eps S g :=
  Ideal.Quotient.lift_mk _ _ _

theorem eps_pm : eps S (pm S) = (properMatrixOf (genericPoint S).h S.A).det := by
  unfold eps
  simp only [RingHom.comp_apply]
  change evalLetters (genericPoint S).h (toeplitzHom (genSigma S) S.M (pm S)) = _
  rw [toeplitzHom_pm, map_mul, ← cornerOf_eq_eval, map_pow, map_neg, map_one]
  unfold cornerOf
  rw [← mul_assoc, ← mul_pow]
  simp

theorem eps_pm_ne_zero : eps S (pm S) ≠ 0 := by
  rw [eps_pm]
  exact (genericPoint S).properDet_ne_zero (Or.inl rfl)

theorem eps_l0 : eps S (l0 S) = 1 := by
  unfold eps
  simp only [RingHom.comp_apply]
  change evalLetters (genericPoint S).h (toeplitzHom (genSigma S) S.M (l0 S)) = 1
  rw [toeplitzHom_l0]
  simpa [evalLetters] using (genericPoint S).h_zero

theorem isUnit_tauQ_dQ : IsUnit (tauQ S (dQ S)) := by
  rw [dQ, tauQ_mk, map_mul, eps_l0, mul_one]
  exact isUnit_iff_ne_zero.mpr (eps_pm_ne_zero S)

/-- The specialization `Λ → E`. -/
noncomputable def tau : LR S →+* GenField S :=
  IsLocalization.Away.lift (dQ S) (isUnit_tauQ_dQ S)

theorem tau_rho (g : CR S) : tau S (rho S g) = eps S g := by
  unfold rho tau
  simp only [RingHom.comp_apply]
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq, tauQ_mk]

end Construction

end SkewCoframeRigidity.Exchange
