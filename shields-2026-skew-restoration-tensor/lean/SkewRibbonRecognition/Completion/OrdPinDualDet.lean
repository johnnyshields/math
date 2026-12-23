-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinDualDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinDualDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinDualDet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.DualFlagsCf
import SkewRibbonRecognition.Completion.OrdPinReflectChart
import SkewRibbonRecognition.Completion.OrdPinOmegaDetFlags

/-!
# The dual determinant from the corner determinant of the rotation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: `φ` carries the dual alphabet
to `h_0⁻¹ ψ(e_m)`, so the proper Jacobi-Trudi determinant of the dual alphabet at the rotated
antitranspose indices is `φ`-related to `h_0^{-k} ψ(ω det T_Q) = ± h_0^{-k} ψ(det T_R)`.

* `phi_dualAlphabet`, `hdetT_of_hR`, `DualDetInputs`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Polynomial

variable {L : LandingData}

/-- The corner determinant of the rotation at the neutral alphabet. -/
noncomputable def neutralPsi (L : LandingData) (s t : ℕ) :
    Lambda →+* CoordField (LandingCoords L) :=
  haveI : CharZero (CoordField (LandingCoords L)) := charZero_coordField _
  alphaPsi (alphaOf (landingNeutralP L) (landingBaseG L s t))

/-- **The named inputs of the dual route**: the corner determinant of `rotate J` at the neutral
alphabet and the nonvanishing of the dual coframe at `r + t`. -/
structure DualDetInputs (hW : L.μ.W.Nonempty) (s t : ℕ) : Prop where
  hR : neutralPsi L s t (SkewGluing.jtMatrix
    (properRows (cellProfile (SkewGluing.rotate L.μ.E)).2)
    (properCols (cellProfile (SkewGluing.rotate L.μ.E)).2)).det ≠ 0
  hcf0 : dualCf hW s t (((((L.anti hW).μ.period.toNat : ℕ) : ℤ)) + t) ≠ 0

theorem phi_dualAlphabet (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (n : ℤ) :
    phiAnti hW s t (dualAlphabet hW s t n) =
      (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
        neutralPsi L s t (schurInvolution (hh n)) := by
  have hs := clock_mem_lowP hW hca hph
  have hnm := not_mixed_of_case_a hca
  have hnma := not_mixed_anti_of_case_a hW hca
  by_cases hn : n < 0
  · have h0 : dualAlphabet hW s t n = 0 := by simp [dualAlphabet, chartAlphabet, hn]
    have h1 : hh n = 0 := by unfold hh; rw [if_pos hn]
    rw [h0, h1]; simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hn)
    have := phi_alphabet_elem hW hca hph hs hnm hnma t m
    unfold dualAlphabet
    rw [this, hh_natCast, schurInvolution_hPos]
    rfl

theorem hdetT_of_hR (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hR : neutralPsi L s t (SkewGluing.jtMatrix
      (properRows (cellProfile (SkewGluing.rotate L.μ.E)).2)
      (properCols (cellProfile (SkewGluing.rotate L.μ.E)).2)).det ≠ 0) :
    (jtK (dualAlphabet hW s t)
      (properRows (cellProfile (L.anti hW).μ.E).2.rotate)
      (properCols (cellProfile (L.anti hW).μ.E).2.rotate)).det ≠ 0 := by
  classical
  intro h0
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨ε, hε, hωd⟩ := omegaDetDual hJ
  set ξ := properRows (cellProfile (L.anti hW).μ.E).2.rotate with hξ
  set ζ := properCols (cellProfile (L.anti hW).μ.E).2.rotate with hζ
  have hc : (alphaOf (landingNeutralP L) (landingBaseG L s t) 0) ≠ 0 := by
    rw [alphaOf_zero _ _ (coeff_zero_landingNeutralP_ne_zero L)
      (coeff_zero_landingBaseG_ne_zero s t)]
    exact mul_ne_zero (coeff_zero_landingNeutralP_ne_zero L)
      (inv_ne_zero (coeff_zero_landingBaseG_ne_zero s t))
  have h1 := congrArg (phiAnti hW s t) h0
  rw [map_zero, RingHom.map_det] at h1
  have e : (phiAnti hW s t).mapMatrix (jtK (dualAlphabet hW s t) ξ ζ) =
      (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ •
        (neutralPsi L s t |>.comp (schurInvolution : Lambda →+* Lambda)).mapMatrix
          (SkewGluing.jtMatrix ξ ζ) := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jtK, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, SkewGluing.jtMatrix, RingHom.comp_apply]
    exact phi_dualAlphabet hW hca hph _
  rw [e, Matrix.det_smul, ← RingHom.map_det] at h1
  have h2 : (neutralPsi L s t |>.comp (schurInvolution : Lambda →+* Lambda))
      (SkewGluing.jtMatrix ξ ζ).det = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (pow_ne_zero _ (inv_ne_zero hc))
    · exact h
  rw [RingHom.comp_apply] at h2
  have h3 : schurInvolution (SkewGluing.jtMatrix ξ ζ).det = ε * (SkewGluing.jtMatrix
      (properRows (cellProfile (SkewGluing.rotate L.μ.E)).2)
      (properCols (cellProfile (SkewGluing.rotate L.μ.E)).2)).det := hωd
  have h4 : (neutralPsi L s t) (ε * (SkewGluing.jtMatrix
      (properRows (cellProfile (SkewGluing.rotate L.μ.E)).2)
      (properCols (cellProfile (SkewGluing.rotate L.μ.E)).2)).det) = 0 := by
    rw [← h3]; exact h2
  rw [map_mul] at h4
  apply hR
  rcases hε with rfl | rfl <;> simpa using h4

/-- **The dual left-record flags from the named inputs.** -/
theorem dualFlags_of_inputs (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : DualDetInputs hW s t) :
    DualLeftRecordFlags (dualAlphabet hW s t) (L.anti hW).μ.period.toNat (t : ℤ)
      ((L.anti hW).μ.width : ℤ) (fun b => ((natRows (L.anti hW) b : ℕ) : ℤ))
      (fun c => ((natCols (L.anti hW) s c : ℕ) : ℤ)) (dualCf hW s t)
      (insert (t : ℤ) ((Finset.univ.image fun b => ((natRows (L.anti hW) b : ℕ) : ℤ)).filter
        (fun w => w ≤ ((L.anti hW).μ.width : ℤ))))
      (-1 / dualCf hW s t ((((L.anti hW).μ.period.toNat : ℕ) : ℤ) + t)) :=
  dualLeftRecordFlags_cfK hW hca hph (hdetT_of_hR hW hca hph hin.hR) hin.hcf0

end SkewRibbonRecognition
