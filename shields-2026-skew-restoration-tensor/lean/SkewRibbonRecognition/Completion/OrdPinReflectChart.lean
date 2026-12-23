-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinReflectChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinReflectChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinReflectChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinReflect
import SkewRibbonRecognition.Completion.OrdPinHyps
import SkewRibbonRecognition.Comparison.LandingPulses

/-!
# The coordinate homomorphism sends the dual letters to the elementary letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: for an ordinary finer `L`,
`φ (h†_n) = h_0⁻¹ · ψ(e_n)`, where `h` is the neutral alphabet of `L` and `ψ = alphaPsi h` is the
specialization of `Λ` at it, with `h_0 = P_0 / G_0`.

* `coeff_zero_landingNeutralP_ne_zero`, `phi_alphabet_elem`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing SkewRibbonRecognition

variable {L : LandingData}

theorem coeff_zero_landingNeutralP_ne_zero (L : LandingData) :
    (landingNeutralP L).coeff 0 ≠ 0 := by
  classical
  have h0 : 0 ∈ lowPPositions L := by
    unfold lowPPositions
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun h => ?_⟩
    have := betaX_pos h
    simp at this
  unfold landingNeutralP
  rw [Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff]
  have hlow : (∑ k ∈ lowPPositions L, (C (landingX L (.inr (.inr (.inl (.inl k))))) *
      (X : (CoordField (LandingCoords L))[X]) ^ k).coeff 0) =
      landingX L (.inr (.inr (.inl (.inl 0)))) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [Polynomial.coeff_X_pow, Ne.symm hk]
    · intro h; exact absurd h0 h
  have hout : (∑ p : OutsideP L.μ.E L.μ.width, (C (landingX L (landingPC L p)) *
      (X : (CoordField (LandingCoords L))[X]) ^ (p.val : ℤ).toNat).coeff 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp := p.property
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
    have : (p.val : ℤ).toNat ≠ 0 := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this.symm]
  rw [hlow, hout, add_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)

open SkewGluing in
theorem phi_alphabet_elem (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hs : s ∈ lowPPositions L)
    (hnm : ¬ L.μ.case.IsMixed) (hnma : ¬ (L.anti hW).μ.case.IsMixed) (s₀ : ℕ) (n : ℕ) :
    phiAnti hW s t (chartAlphabet (landingNeutralP (L.anti hW)) (landingBaseG (L.anti hW) s₀ s) n)
      = (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
        alphaPsi (alphaOf (landingNeutralP L) (landingBaseG L s t)) (elem n) := by
  haveI : CharZero (CoordField (LandingCoords L)) := charZero_coordField _
  rw [phi_chartAlphabet hW hca hph hs hnm hnma s₀ n]
  have hs := reflect_series (landingNeutralP L) (landingBaseG L s t)
    (coeff_zero_landingNeutralP_ne_zero L) (coeff_zero_landingBaseG_ne_zero s t)
  unfold chartAlphabet
  rw [if_neg (by omega), Int.toNat_natCast, hs, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

end SkewRibbonRecognition.Comparison
