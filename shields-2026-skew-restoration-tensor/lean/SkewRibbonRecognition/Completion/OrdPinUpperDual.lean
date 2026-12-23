-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinUpperDual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinUpperDual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinUpperDual.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinUpper
import SkewRibbonRecognition.Completion.OrdPinConv
import SkewRibbonRecognition.Completion.OrdPinEntry7
import SkewRibbonRecognition.Completion.OrdPinPartial

/-!
# The numerator coefficients of the rotation at the low rows are killed by low-letter derivations

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: if a derivation `D` kills the
letters `hk k` for `k ≤ v`, then `D (cofacePK hk Q a) = 0` for `a ≤ v`, for a profile whose proper
block has as many rows `≤ v` as columns `≤ v`.

* `cofacePK_der_zero_low`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Pk

variable {K : Type*} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K)

theorem cofacePK_der_zero_low {m : ℕ} (hk : ℤ → K) (hneg : ∀ k < 0, hk k = 0) (v : ℤ)
    (hlow : ∀ k : ℤ, k ≤ v → D (hk k) = 0) (Q : Profile m)
    (hdet : (jtK hk (properRows Q) (properCols Q)).det ≠ 0)
    (hcard : (Finset.univ.filter fun i : Fin m => properRows Q i ≤ v).card =
      (Finset.univ.filter fun j : Fin m => properCols Q j ≤ v).card)
    (a : ℤ) (ha : a ≤ v) : D (cofacePK hk Q a) = 0 := by
  classical
  rw [cofacePK_eq_sum, map_add, hlow a ha, zero_add, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz0 : 0 ≤ properCols Q j := by
    have := Q.zeta_strictAnti.antitone (Fin.le_last (Fin.castSucc j))
    rw [Q.zeta_last] at this
    exact this
  by_cases hj : properCols Q j ≤ v
  · rw [Derivation.leibniz, hlow _ (by omega), cofaceGK_der_zero_low D hk hneg v hlow Q hdet hcard j hj]
    simp
  · have : hk (a - properCols Q j) = 0 := hneg _ (by omega)
    rw [this, zero_mul, map_zero]

end Pk

noncomputable local instance (priority := 2000) oreAlgUD {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData}

set_option maxHeartbeats 800000 in
-- unfolds the specialization of the letters of `Λ` at the neutral alphabet several times
theorem upperDualCoframeOutsideFree (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : DualDetInputs hW s t) :
    UpperDualCoframeOutsideFree hW s t := by
  classical
  haveI : CharZero (CoordField (LandingCoords L)) := charZero_coordField _
  intro x hx g'
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hN : (cellProfile L.μ.E).2.xi 0 = (span L.μ.E : ℤ) := (span_eq_xi_zero hJ).symm
  by_cases hxN : x ≤ (span L.μ.E : ℤ)
  · set p0 := antiGtoP hW g' with hp0
    set D := partialField (landingPC L p0) with hD
    have hR0 : landingX L (.inr (.inr (.inl (.inl s)))) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)
    have hc0 : (-1 : CoordField (LandingCoords L)) ^ ((g'.val - (s : ℤ)).natAbs) /
        landingX L (.inr (.inr (.inl (.inl s)))) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hR0
    have hpart := phi_partial_outside hW s t g' (dualCf hW s t x)
    have hphi := phi_dualCf hW hca hph hin.hR x (by omega) hxN
    have hDz : D (phiAnti hW s t (dualCf hW s t x)) = 0 := by
      rw [hphi, Derivation.leibniz, D_negpow, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      have hrot := cellProfile_rotate hJ
      have hv : ((span L.μ.E : ℤ) - x).toNat ≤ (L.μ.width : ℤ) := by omega
      have hh0 : D (alphaOf (landingNeutralP L) (landingBaseG L s t) 0) = 0 := by
        have := letters_outside_free (L := L) (Sum.inl p0) s t 0 (by positivity)
        simpa [inCoord, alphaOf, chartAlphabet] using this
      have hc : (alphaOf (landingNeutralP L) (landingBaseG L s t) 0) ≠ 0 := by
        rw [alphaOf_zero _ _ (coeff_zero_landingNeutralP_ne_zero L)
          (coeff_zero_landingBaseG_ne_zero s t)]
        exact mul_ne_zero (coeff_zero_landingNeutralP_ne_zero L)
          (inv_ne_zero (coeff_zero_landingBaseG_ne_zero s t))
      have hnegN : ∀ m < 0, alphaOf (landingNeutralP L) (landingBaseG L s t) m = 0 :=
        fun m hm => by simp [alphaOf, hm]
      have e2 : (fun m => neutralPsi L s t (hh m)) =
          fun m => (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
            neutralAlphabet L s t m := by
        funext m; unfold neutralPsi; rw [alphaPsi_hh _ hnegN hc, div_eq_inv_mul]; rfl
      have hk'neg : ∀ k < 0, neutralPsi L s t (hh k) = 0 := fun k hk => by
        have : hh k = 0 := by unfold hh; rw [if_pos hk]
        rw [this, map_zero]
      have hk'low : ∀ k : ℤ, k ≤ (L.μ.width : ℤ) → D (neutralPsi L s t (hh k)) = 0 := by
        intro k hk
        have := congrFun e2 k
        rw [this, Derivation.leibniz, Derivation.leibniz_inv, hh0]
        have hDk : D (neutralAlphabet L s t k) = 0 := by
          by_cases hk0 : k < 0
          · rw [neutralAlphabet_neg s t hk0]; exact map_zero _
          · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hk0)
            exact letters_outside_free (L := L) (Sum.inl p0) s t n hk
        rw [hDk]; simp
      have hdet : (jtK (fun m => neutralPsi L s t (hh m))
          (properRows (cellProfile L.μ.E).2.rotate) (properCols (cellProfile L.μ.E).2.rotate)).det
          ≠ 0 := by
        have hR := hin.hR
        rw [hrot] at hR
        have e : jtK (fun m => neutralPsi L s t (hh m))
            (properRows (cellProfile L.μ.E).2.rotate) (properCols (cellProfile L.μ.E).2.rotate) =
            (neutralPsi L s t).mapMatrix (SkewGluing.jtMatrix
              (properRows (cellProfile L.μ.E).2.rotate) (properCols (cellProfile L.μ.E).2.rotate)) := by
          ext a b; simp [jtK, SkewGluing.jtMatrix]
        rw [e, ← RingHom.map_det]
        exact hR
      have hcard : (Finset.univ.filter fun i : Fin (cellProfile L.μ.E).1 =>
          properRows (cellProfile L.μ.E).2.rotate i ≤ (L.μ.width : ℤ)).card =
          (Finset.univ.filter fun j : Fin (cellProfile L.μ.E).1 =>
          properCols (cellProfile L.μ.E).2.rotate j ≤ (L.μ.width : ℤ)).card := by
        rw [card_rotate_rows_low (L.μ.width : ℤ) hN (L.μ.period : ℤ) hsp (by omega),
          card_rotate_cols_low (L.μ.width : ℤ) hN (L.μ.period : ℤ) hsp]
        exact card_high_cols_eq_rows L.legal hW hca hph
      have hz := cofacePK_der_zero_low D (fun m => neutralPsi L s t (hh m)) hk'neg
        (L.μ.width : ℤ) hk'low _ hdet hcard (((span L.μ.E : ℤ) - x).toNat : ℤ)
        (by exact_mod_cast hv)
      rw [hrot, hz, mul_zero]
    rw [hDz] at hpart
    have : phiAnti hW s t (partialField (landingGC (L.anti hW) g') (dualCf hW s t x)) = 0 :=
      (mul_eq_zero.1 hpart.symm).resolve_left hc0
    exact (map_eq_zero_iff _ (phiAnti hW s t).injective).1 this
  · have : dualCf hW s t x = 0 := by
      unfold dualCf
      refine cfK_eq_zero_of_not_mem _ _ x (fun i hi => ?_)
      have hD := isConnectedSkew_antitranspose hJ
      have h0 : (cellProfile (antitranspose L.μ.E)).2.xi 0 = (span L.μ.E : ℤ) := by
        rw [← span_eq_xi_zero hD, span_antitranspose]
      have h2 : (cellProfile (antitranspose L.μ.E)).2.xi i ≤ (span L.μ.E : ℤ) := by
        rw [← h0]; exact (cellProfile (antitranspose L.μ.E)).2.xi_strictAnti.antitone (Fin.zero_le i)
      have hi' : (cellProfile (antitranspose L.μ.E)).2.xi i = x := hi
      omega
    rw [this, map_zero]

end SkewRibbonRecognition
