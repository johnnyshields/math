-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinEntry6.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinEntry6.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinEntry6.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinEntry5
import SkewRibbonRecognition.Completion.OrdPinEntry4
import SkewRibbonRecognition.Completion.OrdPinLamGen

/-!
# `φ` of the dual coframe sum is the left coframe of `J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:transpose`: step 2 of
the per-entry identity.  For `0 ≤ d ≤ N`,
`φ(∑_{x ∈ X†} cf†_x h†(x - d)) = h_0⁻¹ (-1)^{N-d} cf_d`, with `cf` the left coframe of `J` at the
neutral alphabet.

* `phi_dual_sum`.

Hypotheses: `DualDetInputs` (through `hR`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData}

theorem phi_dual_sum (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : DualDetInputs hW s t) (d : ℕ)
    (hd : d ≤ span L.μ.E) :
    phiAnti hW s t (∑ x ∈ betaX (antitranspose L.μ.E),
        dualCf hW s t x * dualAlphabet hW s t (x - d)) =
      (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ * ((-1) ^ (span L.μ.E - d) *
        cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (d : ℤ)) := by
  haveI : CharZero (CoordField (LandingCoords L)) := charZero_coordField _
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  have hc : (alphaOf (landingNeutralP L) (landingBaseG L s t) 0) ≠ 0 := by
    rw [alphaOf_zero _ _ (coeff_zero_landingNeutralP_ne_zero L)
      (coeff_zero_landingBaseG_ne_zero s t)]
    exact mul_ne_zero (coeff_zero_landingNeutralP_ne_zero L)
      (inv_ne_zero (coeff_zero_landingBaseG_ne_zero s t))
  have hneg : ∀ m < 0, alphaOf (landingNeutralP L) (landingBaseG L s t) m = 0 :=
    fun m hm => by simp [alphaOf, hm]
  have hpa : ∀ n : ℤ, phiAnti hW s t (dualAlphabet hW s t n) =
      (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
        neutralPsi L s t (schurInvolution (hh n)) := phi_dualAlphabet hW hca hph
  have hcf : ∀ x, phiAnti hW s t (dualCf hW s t x) =
      cfK (fun m => neutralPsi L s t (schurInvolution (hh m)))
        (cellProfile (antitranspose L.μ.E)).2 x := by
    intro x
    unfold dualCf
    rw [cfK_map]
    have e : (fun m => phiAnti hW s t (dualAlphabet hW s t m)) =
        fun m => (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
          neutralPsi L s t (schurInvolution (hh m)) := funext hpa
    rw [e, cfK_smul _ _ (inv_ne_zero hc)]
    rfl
  rw [map_sum]
  have e1 : ∀ x ∈ betaX (antitranspose L.μ.E),
      phiAnti hW s t (dualCf hW s t x * dualAlphabet hW s t (x - d)) =
      (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
        (cfK (fun m => neutralPsi L s t (schurInvolution (hh m)))
          (cellProfile (antitranspose L.μ.E)).2 x *
          neutralPsi L s t (schurInvolution (hh (x - d)))) := fun x _ => by
    rw [map_mul, hcf, hpa]; ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  congr 1
  rw [dual_sum_psi hJ (neutralPsi L s t) hin.hR (hN0_neutral hW hca hph hin) d hd]
  congr 1
  have hrot := cellProfile_rotate hJ
  rw [hrot]
  have hN := span_eq_xi_zero hJ
  have h1 := cfK_eq_gfullK_rotate_dual (fun m => neutralPsi L s t (hh m)) (cellProfile L.μ.E).2 (d : ℤ)
  rw [← hN] at h1
  have e2 : (fun m => neutralPsi L s t (hh m)) =
      fun m => (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ * neutralAlphabet L s t m := by
    funext m; unfold neutralPsi; rw [alphaPsi_hh _ hneg hc, div_eq_inv_mul]; rfl
  have h2 : cfK (fun m => neutralPsi L s t (hh m)) (cellProfile L.μ.E).2 (d : ℤ) =
      cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (d : ℤ) := by
    rw [e2, cfK_smul _ _ (inv_ne_zero hc)]
  have e3 : (((span L.μ.E - d : ℕ)) : ℤ) = (span L.μ.E : ℤ) - d := by omega
  rw [← h2, h1, e3]

/-- **`φ` of the neutral dual GG entry is a scalar multiple of the neutral `PP` entry.** -/
theorem phi_F1N_anti_inr (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : DualDetInputs hW s t)
    (hcf : cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0)
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows (L.anti hW)).card)
    (g : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width)
    (hd0 : 0 ≤ (g.val : ℤ) - L.δ) (hdN : (g.val : ℤ) - L.δ ≤ span L.μ.E) :
    phiAnti hW s t (landingF₁N (L.anti hW) t s σ' (.inr g)) =
      (-((alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
          ((-1) ^ (span L.μ.E - ((g.val : ℤ) - L.δ).toNat) *
            cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + s))) /
        phiAnti hW s t (dualCf hW s t ((L.μ.period.toNat : ℤ) + t))) *
        landingF₁N L s t σ (.inl (antiGtoP hW g)) := by
  have hδ : (L.anti hW).δ = L.δ := by
    have hw : (L.anti hW).μ.width = L.μ.width := MarkedInner.width_anti L.μ
    unfold LandingData.δ
    rw [hw]
    rfl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by
    have := (period_span L.legal).1; omega)
  rw [landingF₁N_anti_inr hW hca hph hin σ' g, hδ, landingF₁N_inl_general hW hca hph hin hcf σ,
    map_div₀]
  set d : ℕ := ((g.val : ℤ) - L.δ).toNat with hd
  have hdz : ((d : ℕ) : ℤ) = (g.val : ℤ) - L.δ := Int.toNat_of_nonneg hd0
  have hdN' : d ≤ span L.μ.E := by omega
  have hs := phi_dual_sum hW hca hph hin d hdN'
  rw [hdz] at hs
  rw [hs, antiGtoP_val, hrz]
  by_cases hz : phiAnti hW s t (dualCf hW s t (L.μ.period + (t : ℤ))) = 0
  · rw [hz]; simp
  · field_simp

end SkewRibbonRecognition
