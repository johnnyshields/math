-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinEntry5.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinEntry5.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinEntry5.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinEntry4
import SkewRibbonRecognition.Completion.JNeutralFromHR
import SkewRibbonRecognition.Completion.OrdPinReflectChart

/-!
# The top numerator coefficient of the rotation at the neutral alphabet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the numerator coefficient of
the rotation at the top row `N` is the column-`0` sum `∑_x cf_x h_x` of the left coframe of `J`,
which vanishes at the neutral alphabet.

* `cofacePK_top`, `hN0_neutral`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

section Top

variable {K : Type*} [Field K] (hk : ℤ → K) {n : ℕ}

theorem cofacePK_top (P : Profile n) :
    cofacePK hk P.rotate (P.xi 0) = ∑ i : Fin (n + 1), cfK hk P (P.xi i) * hk (P.xi i) := by
  rw [cofacePK_eq_sum, Fin.sum_univ_succ, cfK_xi_zero, one_mul, add_comm (hk (P.xi 0)) _]
  rw [add_comm]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, properCols, Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev]
  rw [← cfK_xi_succ]
  have : P.xi 0 - (P.xi 0 - P.xi j.succ) = P.xi j.succ := by ring
  rw [this, mul_comm]

variable {L : LandingData}

theorem hN0_neutral (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : DualDetInputs hW s t) :
    cofacePK (fun m => neutralPsi L s t (hh m)) (cellProfile (SkewGluing.rotate L.μ.E)).2
      (span L.μ.E : ℤ) = 0 := by
  haveI : CharZero (CoordField (LandingCoords L)) := charZero_coordField _
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  have hc : (alphaOf (landingNeutralP L) (landingBaseG L s t) 0) ≠ 0 := by
    rw [alphaOf_zero _ _ (coeff_zero_landingNeutralP_ne_zero L)
      (coeff_zero_landingBaseG_ne_zero s t)]
    exact mul_ne_zero (coeff_zero_landingNeutralP_ne_zero L)
      (inv_ne_zero (coeff_zero_landingBaseG_ne_zero s t))
  have hneg : ∀ m < 0, alphaOf (landingNeutralP L) (landingBaseG L s t) m = 0 :=
    fun m hm => by simp [alphaOf, hm]
  have e : (fun m => neutralPsi L s t (hh m)) =
      fun m => (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
        neutralAlphabet L s t m := by
    funext m; unfold neutralPsi; rw [alphaPsi_hh _ hneg hc, div_eq_inv_mul]; rfl
  have hrot := cellProfile_rotate hJ
  rw [hrot, show (span L.μ.E : ℤ) = (cellProfile L.μ.E).2.xi 0 from span_eq_xi_zero hJ, e,
    cofacePK_top]
  have hcol := neutral_column_zero hca hW hph (hRJ_of_dualInputs hca hW hph hin)
  have hbx : ∑ x ∈ betaX L.μ.E, cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 x *
      neutralAlphabet L s t (x - 0) = ∑ i : Fin ((cellProfile L.μ.E).1 + 1),
        cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((cellProfile L.μ.E).2.xi i) *
          neutralAlphabet L s t ((cellProfile L.μ.E).2.xi i) := by
    unfold betaX
    rw [Finset.sum_image (fun a _ b _ h => (cellProfile L.μ.E).2.xi_strictAnti.injective h)]
    simp
  rw [hbx] at hcol
  have hmul : ∀ i : Fin ((cellProfile L.μ.E).1 + 1),
      cfK (fun m => (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ * neutralAlphabet L s t m)
        (cellProfile L.μ.E).2 ((cellProfile L.μ.E).2.xi i) *
        ((alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
          neutralAlphabet L s t ((cellProfile L.μ.E).2.xi i)) =
      (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
        (cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((cellProfile L.μ.E).2.xi i) *
          neutralAlphabet L s t ((cellProfile L.μ.E).2.xi i)) := fun i => by
    rw [cfK_smul _ _ (inv_ne_zero hc)]; ring
  rw [Finset.sum_congr rfl (fun i _ => hmul i), ← Finset.mul_sum, hcol, mul_zero]

end Top

end SkewRibbonRecognition
