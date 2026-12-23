-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC5Plain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC5Plain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC5Plain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC4Final

/-!
# The cutoff-two current as a polynomial difference of two cell-splice differences

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: at cutoff two the current is
the difference `D(V) - D(V')` of the cell-splice differences `D(W) = s_{W ◁ CELL} - s_{CELL ◁ W}`
of the two coarse factors, read in the plain letters `ρ, x_1, x_2, …`.

* `profileSpliceDiff_map`: a ring homomorphism commutes with `profileSpliceDiff`.
* `profileSpliceDiff_rotate`: the half-turn reverses the sign, `D(W*) = -D(W)`, for every
  alphabet.
* `currentPoly_eq`: `currentPoly L = D(V) - D(V')` as polynomials.
* `gradeSplice_eq`: `J_2^{[g+1]}` is the `x`-degree `g + 1` component of `D(V) - D(V')`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Finset Matrix Polynomial

section Map

variable {K F : Type*} [CommRing K] [CommRing F]

theorem profileSpliceDiff_map {n : ℕ} (f : K →+* F) (P : Profile n) (R : ℤ → K) (M : ℤ) :
    f (profileSpliceDiff P R M) = profileSpliceDiff P (fun l => f (R l)) M := by
  unfold profileSpliceDiff
  have h1 : (cwMatrix P.xi P.zeta (fun l => f (R l))).updateCol (Fin.last n)
      (fun i => f (R (P.xi i + 1)))
      = ((cwMatrix P.xi P.zeta R).updateCol (Fin.last n) (fun i => R (P.xi i + 1))).map f := by
    ext i l
    by_cases hl : l = Fin.last n <;> simp [Matrix.updateCol_apply, hl, cwMatrix]
  have h2 : (cwMatrix P.xi P.zeta (fun l => f (R l))).updateRow 0
      (fun l => f (R (M + 1 - P.zeta l)))
      = ((cwMatrix P.xi P.zeta R).updateRow 0 (fun l => R (M + 1 - P.zeta l))).map f := by
    ext i l
    by_cases hi : i = 0 <;> simp [Matrix.updateRow_apply, hi, cwMatrix]
  rw [map_sub, h1, h2]
  congr 1
  · exact RingHom.map_det f ((cwMatrix P.xi P.zeta R).updateCol (Fin.last n)
      (fun i => R (P.xi i + 1)))
  · exact RingHom.map_det f ((cwMatrix P.xi P.zeta R).updateRow 0
      (fun l => R (M + 1 - P.zeta l)))

end Map

section Rotate

variable {K : Type*} [CommRing K]

/-- The determinant with the last column flag moved, the cell splice `W ◁ CELL`. -/
noncomputable def spliceColDet {n : ℕ} (P : Profile n) (R : ℤ → K) : K :=
  det ((cwMatrix P.xi P.zeta R).updateCol (Fin.last n) (fun i => R (P.xi i + 1)))

/-- The determinant with the top row flag moved to `M + 1`, the cell splice `CELL ◁ W`. -/
noncomputable def spliceRowDet {n : ℕ} (P : Profile n) (R : ℤ → K) (M : ℤ) : K :=
  det ((cwMatrix P.xi P.zeta R).updateRow 0 (fun l => R (M + 1 - P.zeta l)))

theorem profileSpliceDiff_eq {n : ℕ} (P : Profile n) (R : ℤ → K) (M : ℤ) :
    profileSpliceDiff P R M = spliceColDet P R - spliceRowDet P R M := rfl

theorem det_rev_transpose {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (B.transpose.submatrix Fin.rev Fin.rev).det = B.det := by
  have := Matrix.det_submatrix_equiv_self (Fin.revPerm : Equiv.Perm (Fin (n + 1))) B.transpose
  rw [Matrix.det_transpose] at this
  exact this

theorem rotate_xi_zero {n : ℕ} (P : Profile n) : P.rotate.xi 0 = P.xi 0 := by
  rw [Profile.xi_rotate, Fin.rev_zero, Profile.zeta_last]; ring

/-- **The half-turn exchanges the two cell splices:** `s_{W* ◁ CELL} = s_{CELL ◁ W}`. -/
theorem spliceColDet_rotate {n : ℕ} (P : Profile n) (R : ℤ → K) :
    spliceColDet P.rotate R = spliceRowDet P R (P.xi 0) := by
  unfold spliceColDet spliceRowDet
  set A := cwMatrix P.xi P.zeta R with hA
  have e1 : (cwMatrix P.rotate.xi P.rotate.zeta R).updateCol (Fin.last n)
        (fun i => R (P.rotate.xi i + 1))
      = ((A.updateRow 0 (fun l => R (P.xi 0 + 1 - P.zeta l))).transpose).submatrix Fin.rev
          Fin.rev := by
    ext i l
    by_cases hl : l = Fin.last n
    · subst hl
      simp [Matrix.updateCol_apply, Matrix.updateRow_apply, Profile.xi_rotate]
      congr 1
      ring
    · have : l.rev ≠ 0 := fun h => hl (by simpa using congrArg Fin.rev h)
      simp [Matrix.updateCol_apply, Matrix.updateRow_apply, hl, this, cwMatrix, hA,
        Profile.xi_rotate, Profile.zeta_rotate]
  rw [e1, det_rev_transpose]

theorem spliceRowDet_rotate {n : ℕ} (P : Profile n) (R : ℤ → K) :
    spliceRowDet P.rotate R (P.rotate.xi 0) = spliceColDet P R := by
  have h := spliceColDet_rotate P.rotate R
  rw [Profile.rotate_rotate, rotate_xi_zero] at h
  rw [rotate_xi_zero]
  exact h.symm

/-- **The half-turn reverses the sign of the cell-splice difference**, for every alphabet:
`s_{W* ◁ CELL} - s_{CELL ◁ W*} = -(s_{W ◁ CELL} - s_{CELL ◁ W})`. -/
theorem profileSpliceDiff_rotate {n : ℕ} (P : Profile n) (R : ℤ → K) :
    profileSpliceDiff P.rotate R (P.rotate.xi 0) = -profileSpliceDiff P R (P.xi 0) := by
  rw [profileSpliceDiff_eq, profileSpliceDiff_eq, spliceColDet_rotate, spliceRowDet_rotate]
  ring

/-- The cell-splice difference is the difference of the row-moved determinants of the half-turn
and of the profile. -/
theorem profileSpliceDiff_eq_rotate {n : ℕ} (P : Profile n) (R : ℤ → K) :
    profileSpliceDiff P R (P.xi 0)
      = spliceRowDet P.rotate R (P.xi 0) - spliceRowDet P R (P.xi 0) := by
  rw [profileSpliceDiff_eq, ← spliceRowDet_rotate P, rotate_xi_zero]

end Rotate

variable (L : LandingData)

/-- The cell-splice difference of a profile in the plain letters `ρ, x_ℓ`. -/
noncomputable def plainSpliceDiff {n : ℕ} (P : Profile n) : CoordRing :=
  profileSpliceDiff P plainLetter (P.xi 0)

theorem plainSpliceDiff_rotate {n : ℕ} (P : Profile n) :
    plainSpliceDiff P.rotate = -plainSpliceDiff P :=
  profileSpliceDiff_rotate P plainLetter

theorem landingEv_plainLetter_all (s : ℕ) (l : ℤ) :
    landingEv L s (plainLetter l) = landingLetter L s l := by
  unfold landingLetter
  rw [← scaleEps_letter, evalOne_scaleEps]

/-- **`J_2` of a landing is the difference of the cell-splice differences of the two coarse
factors, as polynomials in `ρ, x_1, x_2, …`.** -/
theorem currentPoly_eq :
    currentPoly L = plainSpliceDiff (cellProfile L.V).2 - plainSpliceDiff (cellProfile L.V').2 := by
  apply landingEv_injective L 0
  rw [map_sub, plainSpliceDiff, plainSpliceDiff, profileSpliceDiff_map, profileSpliceDiff_map]
  have hM : ((cellProfile L.V).2.xi 0) = (L.M : ℤ) := (span_eq_xi_zero L.connV).symm
  have hM' : ((cellProfile L.V').2.xi 0) = (L.M : ℤ) := by
    rw [← span_eq_xi_zero L.connV']
    have := L.span_eq
    unfold LandingData.M
    exact_mod_cast this.symm
  have hf : (fun l => landingEv L 0 (plainLetter l)) = landingLetter L 0 :=
    funext fun l => landingEv_plainLetter_all L 0 l
  rw [hf, hM, hM', ← landingJ2_eq, jacobi_two_eq_currentPoly]

/-- `J_2^{[g+1]}` is the coefficient of `ε^{g+1}` of `D(V) - D(V')` under `x_ℓ ↦ ε x_ℓ`. -/
theorem gradeSplice_eq (g : ℕ) :
    gradeSplice L g = (scaleEps (plainSpliceDiff (cellProfile L.V).2
      - plainSpliceDiff (cellProfile L.V').2)).coeff (g + 1) := by
  rw [← currentPoly_eq, coeff_scaleEps_currentPoly]

end SkewRibbonRecognition.Comparison
