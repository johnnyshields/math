-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedSpecialize.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedSpecialize.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedSpecialize.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedLetterEval
import SkewRibbonRecognition.Cofaces.MixedLift
import SkewRibbonRecognition.Cofaces.MixedArrayGraded
import SkewRibbonRecognition.Children.BigTwistAgree

/-!
# Specializing the polynomial lift of the mixed array

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the difference
array `ΔA(j,k)` of the landing is the value at the returned letters of an explicit polynomial
`arrPoly L s j k` over the fine field (`arrPoly_eval`); specializing the letters to any
assignment `ν` into a field `E` gives the difference of the adjugates of the two Jacobi-Trudi
matrices of the letters `hv` (`specialize_arrPoly`), `hv 0 = -ν(clock)`, `hv ℓ = ν(R_ℓ)`.

* `arrPoly`, `arrPoly_eval`, `evalOne_coherentLetter_of`, `specialize_arrPoly`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial SkewGluing Endpoints SkewCoframeRigidity.Coframe Matrix

variable {L : LandingData}

/-- The explicit polynomial of the array entry `ΔA(j,k)` in the returned letters. -/
noncomputable def arrPoly (L : LandingData) (s : ℕ) (j k : ℕ) :
    MvPolynomial ℕ+ (CoordField (FineCoords L)) :=
  ∑ i ∈ Finset.range ((absAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
      absAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ)).natDegree + 1),
    liftMix L s ((absAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
      absAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ)).coeff i)

theorem arrPoly_eval (s : ℕ) (j k : ℕ) :
    MvPolynomial.eval₂ (fineMap L) (returnedLetters L) (arrPoly L s j k) = mixedArray L s j k := by
  unfold arrPoly mixedArray evalOne
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  have := map_sum (MvPolynomial.eval₂Hom (fineMap L) (returnedLetters L))
    (fun i => liftMix L s ((absAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
      absAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ)).coeff i))
    (Finset.range ((absAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
      absAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ)).natDegree + 1))
  simp only [MvPolynomial.coe_eval₂Hom] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_liftMix, one_pow, mul_one]

section Spec

variable {E : Type*} [Field E] (ev : CoordRing →+* E) (hv : ℕ → E)

theorem evalOne_coherentLetter_of (h0 : ev (MvPolynomial.X none) = hv 0)
    (hx : ∀ ℓ : ℕ+, ev (MvPolynomial.X (some ℓ)) = hv ℓ) (l : ℤ) :
    evalOne ev (coherentLetter l) = letterOf hv l := by
  by_cases hneg : l < 0
  · simp [letterOf, hneg, coherentLetter]
  by_cases hz : l = 0
  · subst hz
    simp only [letterOf, lt_self_iff_false, ite_false, Int.toNat_zero, coherentLetter,
      dite_false, dite_true, evalOne_C]
    exact h0
  · have hpos : 0 < l.toNat := by omega
    have hl : l.toNat = l.toNat := rfl
    simp only [coherentLetter, hneg, hz, dite_false, map_mul, evalOne_X, evalOne_C, one_mul,
      letterOf, ite_false]
    have := hx ⟨l.toNat, hpos⟩
    simpa using this

theorem evalOne_adjugate_of (h0 : ev (MvPolynomial.X none) = hv 0)
    (hx : ∀ ℓ : ℕ+, ev (MvPolynomial.X (some ℓ)) = hv ℓ) {n : ℕ} (P : Profile n)
    (c r : Fin (n + 1)) :
    evalOne ev (adjugate (coherentMatrix P) c r) =
      adjugate (fullMatrixOf hv (betaDiagramOf P)) c r := by
  have h2 := congrFun (congrFun (RingHom.map_adjugate (evalOne ev) (coherentMatrix P)) c) r
  change evalOne ev _ = _ at h2
  have hm : (evalOne ev).mapMatrix (coherentMatrix P) = fullMatrixOf hv (betaDiagramOf P) := by
    ext i j
    simp [fullMatrixOf, coherentMatrix, betaDiagramOf, evalOne_coherentLetter_of ev hv h0 hx]
  rw [h2, hm]

/-- The absolute adjugate entry of the letters `hv`: zero at an absent flag. -/
noncomputable def absAdjSpec (hv : ℕ → E) {n : ℕ} (P : Profile n) (j k : ℤ) : E := by
  classical
  exact if hx : ∃ i, P.xi i = j then
    if hy : ∃ l, P.zeta l = k then
      Matrix.adjugate (fullMatrixOf hv (betaDiagramOf P)) hy.choose hx.choose else 0
  else 0

theorem evalOne_absAdj_of (h0 : ev (MvPolynomial.X none) = hv 0)
    (hx : ∀ ℓ : ℕ+, ev (MvPolynomial.X (some ℓ)) = hv ℓ) {n : ℕ} (P : Profile n) (j k : ℤ) :
    evalOne ev (absAdj P j k) = absAdjSpec hv P j k := by
  classical
  unfold absAdj absAdjSpec
  by_cases hX : ∃ i, P.xi i = j
  · by_cases hY : ∃ l, P.zeta l = k
    · rw [dif_pos hX, dif_pos hY, dif_pos hX, dif_pos hY]
      exact evalOne_adjugate_of ev hv h0 hx P _ _
    · rw [dif_pos hX, dif_neg hY, dif_pos hX, dif_neg hY]; simp
  · rw [dif_neg hX, dif_neg hX]; simp

end Spec

variable (s : ℕ)

/-- **Specializing the lifted array.**  For any ring map `ν` of the polynomial ring of the
returned letters into a field `E`, `ν (arrPoly j k)` is the difference of the absolute adjugate
entries of the two Jacobi-Trudi matrices of the letters `hv 0 = ν(-clock)`, `hv ℓ = ν(R_ℓ)`. -/
theorem specialize_arrPoly {E : Type*} [Field E] (ν : MvPolynomial ℕ+ (CoordField (FineCoords L)) →+* E)
    (j k : ℕ) :
    ν (arrPoly L s j k) =
      absAdjSpec (fun m => if m = 0 then ν (MvPolynomial.C (-(coordElt (clockG L s))))
        else if h : 0 < m then ν (MvPolynomial.X ⟨m, h⟩) else 0)
        (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
      absAdjSpec (fun m => if m = 0 then ν (MvPolynomial.C (-(coordElt (clockG L s))))
        else if h : 0 < m then ν (MvPolynomial.X ⟨m, h⟩) else 0)
        (cellProfile L.V').2 (j : ℤ) (k : ℤ) := by
  classical
  set hv : ℕ → E := fun m => if m = 0 then ν (MvPolynomial.C (-(coordElt (clockG L s))))
    else if h : 0 < m then ν (MvPolynomial.X ⟨m, h⟩) else 0 with hvdef
  set ev : CoordRing →+* E := ν.comp (liftMix L s) with hev
  have h0 : ev (MvPolynomial.X none) = hv 0 := by
    simp [hev, hvdef, liftMix, graftMix]
  have hx : ∀ ℓ : ℕ+, ev (MvPolynomial.X (some ℓ)) = hv ℓ := fun ℓ => by
    simp [hev, hvdef, liftMix, graftMix]
    rfl
  rw [← evalOne_absAdj_of ev hv h0 hx, ← evalOne_absAdj_of ev hv h0 hx, ← map_sub]
  unfold arrPoly evalOne
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one]
  rfl

end SkewRibbonRecognition.Comparison
