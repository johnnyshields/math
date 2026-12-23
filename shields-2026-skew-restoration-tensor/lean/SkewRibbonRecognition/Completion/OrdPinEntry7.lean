-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinEntry7.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinEntry7.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinEntry7.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinEntry6
import SkewRibbonRecognition.Completion.OrdPinPartial
import SkewRibbonRecognition.Completion.OrdPinLettersFree
import SkewRibbonRecognition.Completion.OrdPinEntry4

/-!
# The entry identity at the neutral alphabet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, `ph:transpose`: step 3 and 4 of
the per-entry identity.  Under `NeutralEntryInputs`, `φ` carries the `GG` entry of the neutral first
matrix of `L.anti` to a nonzero multiple of the matching `PP` entry of `L`.

* `phi_A_anti`, `neutralOppositeDuality_of_inputs`.

Hypotheses: `NeutralEntryInputs` = `DualDetInputs` {`hR`, `hcf0`}, `hcf`, `UpperCoframeOutsideFree`,
`UpperDualCoframeOutsideFree`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

noncomputable local instance (priority := 2000) oreAlgE7 {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData}

theorem phi_A_anti (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : NeutralEntryInputs hW s t)
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows (L.anti hW)).card)
    (g g' : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width) :
    ∃ κ : CoordField (LandingCoords L), κ ≠ 0 ∧
      phiAnti hW s t (partialField (landingGC (L.anti hW) g')
          (landingF₁N (L.anti hW) t s σ' (.inr g))) =
        κ * partialField (landingPC L (antiGtoP hW g'))
          (landingF₁N L s t σ (.inl (antiGtoP hW g))) := by
  haveI : CharZero (CoordField (LandingCoords L)) := charZero_coordField _
  have hw : (L.anti hW).μ.width = L.μ.width := MarkedInner.width_anti L.μ
  have hδ : (L.anti hW).δ = L.δ := by
    unfold LandingData.δ; rw [hw]; rfl
  have hgt := outsidePosG_gt (L := L.anti hW) g
  simp only [outsidePosG] at hgt
  have hd0 : 0 ≤ (g.val : ℤ) - L.δ := by
    have hw' : (((L.anti hW).μ.width : ℕ) : ℤ) = (L.μ.width : ℤ) := by rw [hw]
    unfold LandingData.δ; omega
  by_cases hdN : (g.val : ℤ) - L.δ ≤ span L.μ.E
  · have key := phi_F1N_anti_inr hW hca hph hin.toDualDetInputs hin.hcf σ σ' g hd0 hdN
    set κg := (-((alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
          ((-1) ^ (span L.μ.E - ((g.val : ℤ) - L.δ).toNat) *
            cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + s))) /
        phiAnti hW s t (dualCf hW s t ((L.μ.period.toNat : ℤ) + t))) with hκg
    set p0 := antiGtoP hW g' with hp0
    set c := (-1 : CoordField (LandingCoords L)) ^ ((g'.val - (s : ℤ)).natAbs) /
      landingX L (.inr (.inr (.inl (.inl s)))) with hc
    have hR0 : landingX L (.inr (.inr (.inl (.inl s)))) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)
    have hc0 : c ≠ 0 := div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hR0
    have hpart := phi_partial_outside hW s t g' (landingF₁N (L.anti hW) t s σ' (.inr g))
    rw [key] at hpart
    -- the derivative of the scalar vanishes
    have hD : partialField (landingPC L p0) κg = 0 := by
      have hh0 : partialField (landingPC L p0)
          (alphaOf (landingNeutralP L) (landingBaseG L s t) 0) = 0 := by
        have := letters_outside_free (L := L) (Sum.inl p0) s t 0 (by positivity)
        simpa [inCoord, alphaOf, chartAlphabet] using this
      have hcf1 : partialField (landingPC L p0)
          (cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + s)) = 0 :=
        hin.upper _ (by omega) (Sum.inl p0)
      have hu : partialField (landingPC L p0) ((-1 : CoordField (LandingCoords L)) ^
          (span L.μ.E - ((g.val : ℤ) - L.δ).toNat)) = 0 := D_negpow _ _
      have hcd : partialField (landingPC L p0)
          (phiAnti hW s t (dualCf hW s t ((L.μ.period.toNat : ℤ) + t))) = 0 := by
        rw [phi_partial_outside hW s t g' _]
        have := hin.upperDual ((L.μ.period.toNat : ℤ) + t) (by omega) g'
        rw [this, map_zero, mul_zero]
      simp only [hκg, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, neg_mul,
        Derivation.map_neg, hh0, hcf1, hu, hcd, smul_eq_mul, mul_zero, zero_mul, add_zero,
        neg_zero, smul_zero, zero_add]
    refine ⟨c⁻¹ * κg, mul_ne_zero (inv_ne_zero hc0) ?_, ?_⟩
    · have hc00 : alphaOf (landingNeutralP L) (landingBaseG L s t) 0 ≠ 0 := by
        rw [alphaOf_zero _ _ (coeff_zero_landingNeutralP_ne_zero L)
          (coeff_zero_landingBaseG_ne_zero s t)]
        exact mul_ne_zero (coeff_zero_landingNeutralP_ne_zero L)
          (inv_ne_zero (coeff_zero_landingBaseG_ne_zero s t))
      have hcd0 : phiAnti hW s t (dualCf hW s t ((L.μ.period.toNat : ℤ) + t)) ≠ 0 :=
        fun h => by
          have hpt : (L.anti hW).μ.period.toNat = L.μ.period.toNat := by
            have hper : (L.anti hW).μ.period = L.μ.period := MarkedInner.period_anti L.μ
            rw [hper]
          have h0 := hin.hcf0
          rw [hpt] at h0
          exact h0 ((phiAnti hW s t).injective (by rw [h, map_zero]))
      rw [hκg]
      refine div_ne_zero (neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hc00)
        (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hin.hcf))) hcd0
    · rw [Derivation.leibniz] at hpart
      have hD' : partialField (landingPC L (antiGtoP hW g')) κg = 0 := hD
      simp only [hD', smul_eq_mul, mul_zero, add_zero] at hpart
      calc phiAnti hW s t (partialField (landingGC (L.anti hW) g')
            (landingF₁N (L.anti hW) t s σ' (.inr g))) =
          c⁻¹ * (c * phiAnti hW s t (partialField (landingGC (L.anti hW) g')
            (landingF₁N (L.anti hW) t s σ' (.inr g)))) := by rw [inv_mul_cancel_left₀ hc0]
        _ = _ := by rw [← hpart, mul_assoc]
  · -- `d > N`: both entries vanish identically
    push_neg at hdN
    have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
    have hN := span_eq_xi_zero hJ
    have hL0 : landingF₁N L s t σ (.inl (antiGtoP hW g)) = 0 := by
      have hcf := hin.hcf
      rw [landingF₁N_inl_general hW hca hph hin.toDualDetInputs hcf σ, antiGtoP_val, cfK_eq_zero_of_not_mem, neg_zero, zero_div]
      intro i hi
      have := (cellProfile L.μ.E).2.xi_strictAnti.antitone (Fin.zero_le i)
      omega
    have hA0 : landingF₁N (L.anti hW) t s σ' (.inr g) = 0 := by
      have hper : (L.anti hW).μ.period = L.μ.period := MarkedInner.period_anti L.μ
      rw [landingF₁N_anti_inr hW hca hph hin.toDualDetInputs σ' g, hδ]
      rw [Finset.sum_eq_zero, zero_div]
      intro x hx
      have hb := betaX_dual_bounds hJ hx
      have : dualAlphabet hW s t (x - ((g.val : ℤ) - L.δ)) = 0 := by
        simp only [dualAlphabet, chartAlphabet]
        rw [if_pos (by omega)]
      rw [this, mul_zero]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [hA0, hL0]
    simp

set_option maxHeartbeats 800000 in
-- the statement unfolds `firstMatrix` over the coordinate fields of both landings
/-- **The neutral opposite duality**, from the named inputs. -/
theorem neutralOppositeDuality_of_inputs (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : NeutralEntryInputs hW s t)
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows (L.anti hW)).card) :
    NeutralOppositeDuality L hW s t t s σ σ' (phiAnti hW s t) := by
  intro p p'
  obtain ⟨κ, hκ, h⟩ := phi_A_anti hW hca hph hin σ σ' (oppG hW p) (oppG hW p')
  refine ⟨oppG hW p, oppG hW p', κ, hκ, rfl, rfl, ?_⟩
  have e1 : antiGtoP hW (oppG hW p') = p' := Subtype.ext rfl
  have e2 : antiGtoP hW (oppG hW p) = p := Subtype.ext rfl
  rw [e1, e2] at h
  exact h

end SkewRibbonRecognition
