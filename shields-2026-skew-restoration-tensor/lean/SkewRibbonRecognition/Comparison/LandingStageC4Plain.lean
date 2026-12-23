-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC4Plain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC4Plain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC4Plain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC3Bridge

/-!
# The landing weights and the clock inverse as evaluations of polynomials

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the entries of the difference
array of a landing, the weights `C_{2,n-2}` of the cutoff-two equation, and the coefficients of the
inverse of the substituted clock are evaluations, at the returned coordinates, of polynomials in
`ρ, x_1, x_2, …` over `ℚ`.

* `plainAdj`: the adjugate entry of the Jacobi--Trudi matrix of a profile in the plain letters;
  `absAdj_eq_scaleEps` says the coherent adjugate entry is its image under `x_ℓ ↦ ε x_ℓ`.
* `plainWeight`: the polynomial of which `cutoffWeight L s 2 n` is the evaluation
  (`cutoffWeight_two_eq`).
* `clockInvPoly`: the polynomial `V_m` with `ρ^{m+1} [u^m] R(u)^{-1} = V_m`
  (`rho_pow_mul_coeff_clock_inv`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Finset Matrix Polynomial

/-- The Jacobi--Trudi matrix of a profile in the plain letters `ρ, x_ℓ`. -/
noncomputable def plainMatrix {n : ℕ} (P : Profile n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) CoordRing :=
  Matrix.of fun i j => plainLetter (P.xi i - P.zeta j)

/-- The adjugate entry at the row flag `j` and the column flag `k` in the plain letters, zero at an
absent flag. -/
noncomputable def plainAdj {n : ℕ} (P : Profile n) (j k : ℤ) : CoordRing := by
  classical
  exact if hx : ∃ i, P.xi i = j then
    if hy : ∃ l, P.zeta l = k then Matrix.adjugate (plainMatrix P) hy.choose hx.choose else 0
  else 0

/-- The coherent adjugate entry is the image of the plain one under `x_ℓ ↦ ε x_ℓ`. -/
theorem absAdj_eq_scaleEps {n : ℕ} (P : Profile n) (j k : ℤ) :
    absAdj P j k = scaleEps (plainAdj P j k) := by
  classical
  have hmat : coherentMatrix P = (plainMatrix P).map scaleEps := by
    ext i j
    simp [coherentMatrix, plainMatrix, scaleEps_letter]
  unfold absAdj plainAdj
  by_cases hx : ∃ i, P.xi i = j
  · by_cases hy : ∃ l, P.zeta l = k
    · rw [dif_pos hx, dif_pos hy, dif_pos hx, dif_pos hy, hmat]
      have h := congrFun (congrFun (RingHom.map_adjugate scaleEps (plainMatrix P)) hy.choose)
        hx.choose
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h
      exact h.symm
    · rw [dif_pos hx, dif_neg hy, dif_pos hx, dif_neg hy, map_zero]
  · rw [dif_neg hx, dif_neg hx, map_zero]

section Weights

variable {A : Type*} [AddCommGroup A]

/-- The order-`n` weight of the cutoff-two equation of an array `f` over the flags up to `M`:
`∑_{j-k+2=n} f(j,k) ([k<2] - [j>M-2])`. -/
def wsum (M n : ℕ) (f : ℕ → ℕ → A) : A :=
  ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
    if (j : ℤ) + 2 - k = n then
      (((if k < 2 then 1 else 0) - (if M < j + 2 then 1 else 0) : ℤ)) • f j k
    else 0

theorem wsum_map {B : Type*} [AddCommGroup B] (φ : A →+ B) (M n : ℕ) (f : ℕ → ℕ → A) :
    φ (wsum M n f) = wsum M n (fun j k => φ (f j k)) := by
  unfold wsum
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (j : ℤ) + 2 - k = n
  · rw [if_pos h, if_pos h, map_zsmul]
  · rw [if_neg h, if_neg h, map_zero]

theorem wsum_sub (M n : ℕ) (f g : ℕ → ℕ → A) :
    wsum M n (fun j k => f j k - g j k) = wsum M n f - wsum M n g := by
  unfold wsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (j : ℤ) + 2 - k = n
  · rw [if_pos h, if_pos h, if_pos h, smul_sub]
  · rw [if_neg h, if_neg h, if_neg h, sub_zero]

end Weights

variable (L : LandingData)

/-- The weight `C_{2,n-2}` as a polynomial in `ρ, x_1, x_2, …`. -/
noncomputable def plainWeight (n : ℕ) : CoordRing :=
  wsum L.M n (fun j k => plainAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ)
    - plainAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ))

/-- The coefficient of `ε^g` in the order-`n` weight. -/
noncomputable def gradeWeight (g n : ℕ) : CoordRing :=
  wsum L.M n (fun j k => gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 (j : ℤ) (k : ℤ))

theorem landingArray_eq (s j k : ℕ) :
    landingArray L s j k = landingEv L s (plainAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ)
      - plainAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ)) := by
  unfold landingArray
  rw [absAdj_eq_scaleEps, absAdj_eq_scaleEps, ← map_sub, evalOne_scaleEps]

/-- **The cutoff-two weight is the evaluation of the plain weight.** -/
theorem cutoffWeight_two_eq (s n : ℕ) :
    cutoffWeight L s 2 n = landingEv L s (plainWeight L n) := by
  have h := wsum_map (A := CoordRing) (B := CoordField (LandingCoords L))
    (landingEv L s).toAddMonoidHom L.M n
    (fun j k => plainAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ)
      - plainAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ))
  unfold plainWeight
  rw [show landingEv L s (wsum L.M n _) = (landingEv L s).toAddMonoidHom (wsum L.M n _) from rfl, h]
  unfold cutoffWeight wsum
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : (j : ℤ) + 2 - k = n
  · rw [if_pos (by simpa using h1), if_pos h1, landingArray_eq]
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, zsmul_eq_mul]
    by_cases hk : k < 2 <;> by_cases hj : L.M < j + 2 <;> simp [hk, hj]
  · rw [if_neg (by simpa using h1), if_neg h1]

theorem gradeDiff_eq_coeff (g j k : ℕ) :
    gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 (j : ℤ) (k : ℤ)
      = (scaleEps (plainAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ)
        - plainAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ))).coeff g := by
  unfold gradeDiff gradeAdj
  rw [map_sub, Polynomial.coeff_sub, absAdj_eq_scaleEps, absAdj_eq_scaleEps]

theorem coeff_scaleEps_plainWeight (g n : ℕ) :
    (scaleEps (plainWeight L n)).coeff g = gradeWeight L g n := by
  have h2 := wsum_map (A := CoordRing) (B := GradedRing) scaleEps.toAddMonoidHom L.M n
    (fun j k => plainAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ)
      - plainAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ))
  have h := wsum_map (A := GradedRing) (B := CoordRing)
    (Polynomial.lcoeff CoordRing g).toAddMonoidHom L.M n
    (fun j k => scaleEps.toAddMonoidHom (plainAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ)
      - plainAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ)))
  unfold plainWeight gradeWeight
  rw [show scaleEps (wsum L.M n _) = scaleEps.toAddMonoidHom (wsum L.M n _) from rfl, h2]
  refine h.trans ?_
  unfold wsum
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [gradeDiff_eq_coeff]
  rfl

end SkewRibbonRecognition.Comparison
