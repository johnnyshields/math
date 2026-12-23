/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedLogDerivResidue
import SkewRestorationBash.BiasEuler
import SkewRestorationBash.OrdinarySeatGeometry

/-!
# The residue of a cap log-gradient is the multiplicity difference

The log-gradient `biasLogGradient` of a ratio of two coherent determinants, evaluated in the
physical coframe field, is the cleared-by-the-monic image of a local element at a selected prime
whose residue is the difference of the multiplicities of the prime in the two determinants.

Sorry-free.
-/

open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The physical evaluation of an integral polynomial is the embedding of its rational image. -/
theorem physical_eval_eq_original (x : MvPolynomial ℕ+ ℤ) :
    positiveRawEmbedding (originalMap (MvPolynomial.map (Int.castRingHom ℚ) x)) =
      ordinaryPhysicalBiasEval x := by
  unfold positiveRawEmbedding originalMap ordinaryPhysicalBiasEval
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- Fixing the unit commutes with the derivative in a positive letter. -/
theorem fixUnit_pderiv {w : ℕ} (K : MvPolynomial (Fin (w + 1)) ℤ) (i : Fin (w + 1))
    (i' : ℕ+) (hi : i'.val = i.val) :
    biasFixUnit w (pderiv i K) = pderiv i' (biasFixUnit w K) := by
  have hfx : ∀ j : Fin (w + 1), biasFixUnit w (X j : MvPolynomial (Fin (w + 1)) ℤ) =
      if h : 0 < j.val then X (⟨j.val, h⟩ : ℕ+) else 1 := fun j => by
    simp only [biasFixUnit, eval₂Hom_X']
    split_ifs <;> rfl
  have hX : ∀ j : Fin (w + 1), biasFixUnit w (pderiv i (X j : MvPolynomial (Fin (w + 1)) ℤ)) =
      pderiv i' (biasFixUnit w (X j)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      have hi0 : 0 < j.val := by rw [← hi]; exact i'.pos
      have : (⟨j.val, hi0⟩ : ℕ+) = i' := PNat.eq hi.symm
      rw [pderiv_X_self, map_one, hfx]
      simp only [hi0, ↓reduceDIte]
      rw [this]
      exact (pderiv_X_self (R := ℤ) (σ := ℕ+) i').symm
    · rw [pderiv_X_of_ne hj, map_zero, hfx]
      by_cases hj0 : 0 < j.val
      · have hne : (⟨j.val, hj0⟩ : ℕ+) ≠ i' := fun h =>
          hj (Fin.ext (by rw [← hi]; exact congrArg PNat.val h))
        simp only [hj0, ↓reduceDIte]
        exact (pderiv_X_of_ne (R := ℤ) (σ := ℕ+) hne).symm
      · simp only [hj0, ↓reduceDIte]
        exact (pderiv_one (R := ℤ) (σ := ℕ+) (i := i')).symm
  induction K using MvPolynomial.induction_on with
  | C a => simp only [biasFixUnit, eval₂Hom_C, pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hp, hX, map_mul, pderiv_mul]

/-- The fixed-unit coherent polynomial as an element of the original raw ring. -/
noncomputable def capRational {w : ℕ} (K : MvPolynomial (Fin (w + 1)) ℤ) : Lambda :=
  MvPolynomial.map (Int.castRingHom ℚ) (biasFixUnit w K)

theorem capRational_ne_zero {w : ℕ} {K : MvPolynomial (Fin (w + 1)) ℤ}
    (hK : biasFixUnit w K ≠ 0) : capRational K ≠ 0 := by
  intro h
  exact hK (MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    (by rw [capRational] at h; rw [h, map_zero]))

/-- **The residue of a cap log-gradient is the difference of multiplicities.**  At the selected
prime of span `B` (the top raw is the letter `h_B`), the log-gradient of the ratio of two coherent
determinants, cleared by the monic of the prime, is the image of a local element whose residue is
the multiplicity of the prime in the first determinant minus its multiplicity in the second. -/
theorem cap_log_gradient_local {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {w : ℕ} (K L : MvPolynomial (Fin (w + 1)) ℤ)
    (hK : biasFixUnit w K ≠ 0) (hL : biasFixUnit w L ≠ 0) (i : Fin (w + 1))
    (hi : c.top.val = i.val) :
    ∃ (rK rL : ℕ) (K' L' : Lambda) (z : c.RegularRing),
      capRational K = CornerGluing.cellSchur D hD.1 ^ rK * K' ∧
        ¬ CornerGluing.cellSchur D hD.1 ∣ K' ∧
        capRational L = CornerGluing.cellSchur D hD.1 ^ rL * L' ∧
        ¬ CornerGluing.cellSchur D hD.1 ∣ L' ∧
        privatePhysicalLocal c z = privatePhysicalLocal c (selectedBirthMonic c) *
          biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w)) K L i ∧
        c.regularResidue z = (rK : OtherField c.top) - rL := by
  obtain ⟨rK, K', zK, hKe, hKn, hKz, hKr⟩ := local_logderiv_residue c (capRational K)
    (capRational_ne_zero hK)
  obtain ⟨rL, L', zL, hLe, hLn, hLz, hLr⟩ := local_logderiv_residue c (capRational L)
    (capRational_ne_zero hL)
  refine ⟨rK, rL, K', L', zK - zL, hKe, hKn, hLe, hLn, ?_, ?_⟩
  · have hev : ∀ P : MvPolynomial (Fin (w + 1)) ℤ,
        ordinaryPhysicalBiasEval (biasFixUnit w (pderiv i P)) =
          positiveRawEmbedding (originalMap (pderiv c.top (capRational P))) := by
      intro P
      rw [fixUnit_pderiv P i c.top hi, capRational, MvPolynomial.pderiv_map,
        physical_eval_eq_original]
    rw [map_sub, hKz, hLz, biasLogGradient, mul_sub]
    simp only [RingHom.comp_apply, hev]
    rw [capRational, capRational, physical_eval_eq_original, physical_eval_eq_original]
  · rw [map_sub, hKr, hLr]

end SkewRestorationBash
