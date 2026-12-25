/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Minors/Irreducible.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Minors.Spec
import SkewCoframeRigidity.Exchange.Minors.Homogeneous
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Irreducibility of the generic causal minor

Formalizes `shields-2026-skew-coframe-rigidity.tex`, `thm:finite-exchange`: the minor
`f = det L_{X_A,Y_A}` of the generic causal matrix is irreducible.  It is homogeneous of degree `r`
in the component variables; a factorization would be by homogeneous factors, which the Toeplitz
specialization sends to homogeneous factors of the irreducible coherent determinant (`sc:row-degree`),
and a homogeneous factor specializing to a unit is a constant.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

theorem isHomogeneous_det' {ι : Type*} {N : ℕ} (M : Matrix (Fin N) (Fin N) (MvPolynomial ι ℚ))
    (h : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous N := by
  rw [Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => M (σ i) i) (fun _ => 1)
    fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hp
  have e : ((↑(↑(Equiv.Perm.sign σ) : ℤ)) : MvPolynomial ι ℚ) =
      MvPolynomial.C (((Equiv.Perm.sign σ : ℤ) : ℚ)) := by simp
  rw [e]
  exact hp.C_mul _

section

variable (Sg : Finset ℕ) (M : ℕ)

theorem isHomogeneous_genericL (x y : ℕ) : (genericL Sg M x y).IsHomogeneous 1 := by
  unfold genericL
  split_ifs
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem isHomogeneous_minor (D : BetaDiagram (n + 1)) :
    (minorOf (genericL Sg M) D).IsHomogeneous (n + 1) :=
  isHomogeneous_det' _ fun _ _ => isHomogeneous_genericL Sg M _ _

theorem irreducible_minor (D : BetaDiagram (n + 1)) (hD : D.Connected)
    (hDn : D.col (Fin.last n) = 0) (hM : span D ≤ M) :
    Irreducible (minorOf (genericL Sg M) D) := by
  set f := minorOf (genericL Sg M) D with hf
  have hσ : toeplitzHom Sg M f = cohSchur D := toeplitzHom_minor Sg M D hDn hM
  have hirr : Irreducible (cohSchur D) := cohSchur_irreducible D hD
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hσ
    exact hirr.ne_zero hσ.symm
  have hfh := isHomogeneous_minor Sg M D
  refine ⟨?_, fun g h hgh => ?_⟩
  · intro hu
    exact hirr.not_isUnit (hσ ▸ hu.map (toeplitzHom Sg M))
  · obtain ⟨a, b, hg, hh, hab⟩ := isHomogeneous_factor hfh hf0 hgh
    have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; exact hf0 hgh
    have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; exact hf0 hgh
    have hprod : cohSchur D = toeplitzHom Sg M g * toeplitzHom Sg M h := by
      rw [← hσ, hgh, map_mul]
    have hgh' : ∀ φ : MvPolynomial (CompVar Sg M) ℚ, ∀ d, φ.IsHomogeneous d →
        (toeplitzHom Sg M φ).IsHomogeneous d := fun φ d hφ => by
      have := hφ.aeval (fun v : CompVar Sg M => (MvPolynomial.X v.1 : CohRing))
        (fun v => MvPolynomial.isHomogeneous_X _ _)
      simpa [toeplitzHom] using this
    have key : ∀ φ : MvPolynomial (CompVar Sg M) ℚ, ∀ d, φ ≠ 0 → φ.IsHomogeneous d →
        toeplitzHom Sg M φ ≠ 0 → IsUnit (toeplitzHom Sg M φ) → IsUnit φ := by
      intro φ d hφ0 hφd hσ0 hu
      have h1 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced).mp hu
      have h2 := (hgh' φ d hφd).totalDegree hσ0
      have h3 : d = 0 := by rw [← h2]; exact h1.2
      subst h3
      rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hφd
      have hc : φ.coeff 0 ≠ 0 := fun h => hφ0 (by rw [hφd, h]; simp)
      rw [hφd]
      exact (isUnit_iff_ne_zero.mpr hc).map (MvPolynomial.C : ℚ →+* MvPolynomial _ ℚ)
    have hσg : toeplitzHom Sg M g ≠ 0 := fun h0 => hirr.ne_zero (by rw [hprod, h0, zero_mul])
    have hσh : toeplitzHom Sg M h ≠ 0 := fun h0 => hirr.ne_zero (by rw [hprod, h0, mul_zero])
    rcases hirr.isUnit_or_isUnit hprod with hu | hu
    · exact Or.inl (key g a hg0 hg hσg hu)
    · exact Or.inr (key h b hh0 hh hσh hu)

end

end SkewCoframeRigidity.Exchange
