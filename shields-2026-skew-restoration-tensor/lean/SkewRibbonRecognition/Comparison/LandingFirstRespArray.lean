-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingFirstRespArray.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingFirstRespArray.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingFirstRespArray.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingFirstRespWeight
import SkewRibbonRecognition.Comparison.Crossing
import SkewRibbonRecognition.Cofaces.LandingCurrent

/-!
# The keyed coarse array of a landing over the fine field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`: the grade-`μ` adjugate
difference `ΔA^{[μ]}(j, k)` of the two coarse factors, with `ρ ↦ R_0` (a fine constant) and
`x_ℓ ↦ R_ℓ` (a returned coordinate), is a polynomial in the returned coordinates over the fine
field, weighted homogeneous of weight `area - j + k` in the weights `ℓ`.

* `keyedArray`: the array.
* `keyedArray_weighted`, `keyedArray_neg`, `keyedArray_big`, `keyedArray_flags`: the hypotheses
  `hA`, `hA0`, `hAN`, `hAflag` of `landing_finite_block`.
* `aeval_keyedArray`: its evaluation at the returned coordinates is `landingEv` of the difference.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Polynomial MvPolynomial

attribute [local instance] Classical.propDecidable

/-- The algebra structure the coordinate field is written against. -/
noncomputable local instance (priority := 2000) oreAlg7 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

/-- The chart field as an algebra over the fine field. -/
noncomputable local instance fineAlg (L : LandingData) :
    Algebra (CoordField (FineCoords L)) (CoordField (LandingCoords L)) := fineAlgebra L

variable (L : LandingData)

/-- The returned coordinates: those outside the range of the fine embedding. -/
abbrev RetIdx : Type := ↥(Set.range (fineEmb L))ᶜ

/-- The returned coordinate `R_ℓ`. -/
def retCoord (ℓ : ℕ+) : RetIdx L :=
  ⟨.inr (.inr (.inr ℓ)), fun h => (mem_range_fineEmb L _).mp h ℓ rfl⟩

/-- The images of the coherent coordinates: `ρ ↦ R_0` (a fine constant), `x_ℓ ↦ R_ℓ`. -/
noncomputable def graftVars (s : ℕ) : Option ℕ+ → MvPolynomial (RetIdx L) (CoordField (FineCoords L))
  | none => MvPolynomial.C (coordElt (clockCoord L s))
  | some ℓ => MvPolynomial.X (retCoord L ℓ)

/-- The weights of the returned coordinates: `ℓ` at `R_ℓ`. -/
def retWeight : RetIdx L → ℤ := fun c =>
  match c.1 with
  | .inr (.inr (.inr m)) => ((m : ℕ) : ℤ)
  | _ => 0

/-- **The keyed coarse array over the fine field**: `ΔA^{[μ]}(j, k)` with `ρ ↦ R_0`,
`x_ℓ ↦ R_ℓ`. -/
noncomputable def keyedArray (s μ : ℕ) (j k : ℤ) :
    MvPolynomial (RetIdx L) (CoordField (FineCoords L)) :=
  MvPolynomial.aeval (graftVars L s)
    (gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k)

theorem graftVars_weighted (s : ℕ) (o : Option ℕ+) :
    IsWeightedHomogeneous (retWeight L) (graftVars L s o) (coordWeight o) := by
  cases o with
  | none => exact isWeightedHomogeneous_C _ _
  | some ℓ =>
    have := isWeightedHomogeneous_X (CoordField (FineCoords L)) (retWeight L) (retCoord L ℓ)
    have e : retWeight L (retCoord L ℓ) = coordWeight (some ℓ) := rfl
    rw [e] at this
    exact this

/-- The substitution preserves the weight. -/
theorem aeval_graft_weighted (s : ℕ) (p : CoordRing) (d : ℤ)
    (hp : IsWeightedHomogeneous coordWeight p d) :
    IsWeightedHomogeneous (retWeight L) (MvPolynomial.aeval (graftVars L s) p) d := by
  rw [p.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  have hmd : Finsupp.weight coordWeight m = d := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.aeval_monomial]
  have h1 : IsWeightedHomogeneous (retWeight L)
      (algebraMap ℚ (MvPolynomial (RetIdx L) (CoordField (FineCoords L))) (p.coeff m)) 0 :=
    isWeightedHomogeneous_C _ _
  have h2 := IsWeightedHomogeneous.prod m.support
    (fun i => graftVars L s i ^ m i) (fun i => (m i : ℤ) * coordWeight i)
    (fun i _ => (graftVars_weighted L s i).pow (m i))
  have := h1.mul h2
  rw [zero_add] at this
  have e : d = ∑ i ∈ m.support, (m i : ℤ) * coordWeight i := by
    rw [← hmd, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [e]
  exact this

theorem landing_schur_eq :
    (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
  have := L.schur_eq
  rwa [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] at this

/-- The area `∑ X - ∑ Y` of the first factor. -/
noncomputable def landingArea : ℤ := areaOf (betaDiagramOf (cellProfile L.V).2)

/-- The weight function of the array, `e D = area - D`. -/
noncomputable def arrayWeight (D : ℤ) : ℤ := landingArea L - D

theorem keyedArray_weighted (s μ : ℕ) (j k : ℤ) :
    IsWeightedHomogeneous (retWeight L) (keyedArray L s μ j k) (arrayWeight L (j - k)) := by
  have h := gradeDiff_weighted (landing_schur_eq L) μ j k
  have := aeval_graft_weighted L s _ _ h
  unfold keyedArray arrayWeight landingArea
  convert this using 2
  ring

theorem keyedArray_neg (s μ : ℕ) (j k : ℤ) (hj : j < 0) : keyedArray L s μ j k = 0 := by
  unfold keyedArray
  rw [(gradeDiff_support μ (cellProfile L.V).2 (cellProfile L.V').2 L.M
    (span_profile_xi L) (span_profile_xi' L)).1 j k hj, map_zero]

theorem keyedArray_big (s μ : ℕ) (j k : ℤ) (hk : (L.M : ℤ) < k) : keyedArray L s μ j k = 0 := by
  unfold keyedArray
  rw [(gradeDiff_support μ (cellProfile L.V).2 (cellProfile L.V').2 L.M
    (span_profile_xi L) (span_profile_xi' L)).2 j k hk, map_zero]

/-- The array vanishes off the flag boxes `1 ≤ j ≤ M`, `0 ≤ k < M`. -/
theorem keyedArray_flags (s μ : ℕ) (j k : ℤ)
    (h : j < 1 ∨ (L.M : ℤ) < j ∨ k < 0 ∨ (L.M : ℤ) ≤ k) : keyedArray L s μ j k = 0 := by
  have hb := profile_flag_bounds (cellProfile L.V).2 L.M (span_profile_xi L)
  have hb' := profile_flag_bounds (cellProfile L.V').2 L.M (span_profile_xi' L)
  have hz : gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k = 0 := by
    unfold gradeDiff gradeAdj
    rcases h with h | h | h | h
    · rw [absAdj_eq_zero_of_row _ (fun r hr => by have := (hb.1 r).1; omega),
        absAdj_eq_zero_of_row _ (fun r hr => by have := (hb'.1 r).1; omega)]; simp
    · rw [absAdj_eq_zero_of_row _ (fun r hr => by have := (hb.1 r).2; omega),
        absAdj_eq_zero_of_row _ (fun r hr => by have := (hb'.1 r).2; omega)]; simp
    · rw [absAdj_eq_zero_of_col _ _ (fun c hc => by have := (hb.2 c).1; omega),
        absAdj_eq_zero_of_col _ _ (fun c hc => by have := (hb'.2 c).1; omega)]; simp
    · rw [absAdj_eq_zero_of_col _ _ (fun c hc => by have := (hb.2 c).2; omega),
        absAdj_eq_zero_of_col _ _ (fun c hc => by have := (hb'.2 c).2; omega)]; simp
  unfold keyedArray
  rw [hz, map_zero]

/-- The evaluation of the grafted polynomial at the returned coordinates is `landingEv`. -/
theorem aeval_graft_eval (s : ℕ) (p : CoordRing) :
    MvPolynomial.aeval (fun c : RetIdx L => (coordElt (c : LandingCoords L) :
        CoordField (LandingCoords L))) (MvPolynomial.aeval (graftVars L s) p)
      = landingEv L s p := by
  have key : ((MvPolynomial.aeval (fun c : RetIdx L => (coordElt (c : LandingCoords L) :
      CoordField (LandingCoords L))) : MvPolynomial (RetIdx L) (CoordField (FineCoords L)) →ₐ[_]
        CoordField (LandingCoords L)).toRingHom.comp
      (MvPolynomial.aeval (graftVars L s) : CoordRing →ₐ[ℚ]
        MvPolynomial (RetIdx L) (CoordField (FineCoords L))).toRingHom) = landingEv L s := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := DFunLike.congr_fun (RingHom.ext_rat
        ((((MvPolynomial.aeval (fun c : RetIdx L => (coordElt (c : LandingCoords L) :
          CoordField (LandingCoords L))) : MvPolynomial (RetIdx L) (CoordField (FineCoords L)) →ₐ[_]
            CoordField (LandingCoords L)).toRingHom.comp
          (MvPolynomial.aeval (graftVars L s) : CoordRing →ₐ[ℚ]
            MvPolynomial (RetIdx L) (CoordField (FineCoords L))).toRingHom)).comp
              (MvPolynomial.C : ℚ →+* CoordRing))
        ((landingEv L s).comp (MvPolynomial.C : ℚ →+* CoordRing))) r
      exact h
    · intro i
      cases i with
      | none =>
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, graftVars, MvPolynomial.aeval_C, landingEv_rho]
        exact fineMap_coordElt L (clockCoord L s)
      | some ℓ =>
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, graftVars, landingEv_x]
        rfl
  exact congrFun (congrArg DFunLike.coe key) p

theorem landing_cells_ne (t : ℤ × ℤ) :
    (cellProfile L.V').2.cells ≠ translate t (cellProfile L.V).2.cells := by
  intro h
  have h1 : cellProfile (cellProfile L.V').2.cells = cellProfile L.V' := by
    rw [cellProfile_cells]
  have h2 : cellProfile (translate t (cellProfile L.V).2.cells) = cellProfile L.V := by
    rw [cellProfile_translate_cells]
  rw [h] at h1
  obtain ⟨v, hv⟩ := exists_translate_of_cellProfile_eq L.connV L.connV' (h2.symm.trans h1)
  exact L.ne v hv

/-- **The first grade, on the keyed array.**  At a grade `μ` that is the first nonzero grade of the
adjugate difference, there is a distance `d` in the upper half of the box for which the prefix sums
of the keyed array satisfy the hypotheses of `landing_finite_block`. -/
theorem keyed_first_grade (s μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0) :
    ∃ d : ℤ, d ∈ boxDist L.M ∧ (L.M : ℤ) - d ≤ d ∧ 1 ≤ (L.M : ℤ) - d ∧
      keyedPrefix (keyedArray L s μ) L.M 1 d = keyedPrefix (keyedArray L s μ) L.M (L.M - d) d ∧
      MvPolynomial.aeval (fun c : RetIdx L => (coordElt (c : LandingCoords L) :
        CoordField (LandingCoords L))) (keyedPrefix (keyedArray L s μ) L.M (L.M - d) d) ≠ 0 ∧
      ∀ a, (L.M : ℤ) - d < a → keyedPrefix (keyedArray L s μ) L.M a d = 0 := by
  have hM := span_profile_xi L
  have hM' := span_profile_xi' L
  have h3 : 3 ≤ (cellProfile L.V).2.xi 0 := by rw [hM]; exact_mod_cast L.span_ge
  obtain ⟨d, hd1, hd2, ha1, ha2, -, -, -, hC1, hC0, hCvan⟩ :=
    firstGradeStatement (cellProfile L.V).2 (cellProfile L.V').2 (hM.trans hM'.symm) h3
      (landing_schur_eq L) (landing_cells_ne L) μ hμ hfirst
  rw [hM] at hd1 hd2 ha1 ha2 hC1 hC0 hCvan
  have hmap : ∀ a D : ℤ, keyedPrefix (keyedArray L s μ) L.M a D
      = MvPolynomial.aeval (graftVars L s)
        (keyedPrefix (gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2) L.M a D) := by
    intro a D
    have e : keyedArray L s μ = fun j k => (MvPolynomial.aeval (graftVars L s)).toRingHom
        (gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k) := by
      funext j k; rfl
    rw [e]
    have h := keyedPrefix_map (R := CoordRing) (S := MvPolynomial (RetIdx L) (CoordField (FineCoords L)))
      (MvPolynomial.aeval (graftVars L s)).toRingHom
      (gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2) (L.M : ℤ) a D
    exact h.symm
  refine ⟨d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hmap, hmap, keyedPrefix_gradeDiff _ _ _ _ _ _ (by omega),
      keyedPrefix_gradeDiff _ _ _ _ _ _ (by omega), hC1]
  · rw [hmap, keyedPrefix_gradeDiff _ _ _ _ _ _ (by omega), aeval_graft_eval]
    intro h
    exact hC0 (by
      have := landingEv_injective L s (h.trans (map_zero (landingEv L s)).symm)
      rw [hC1]; exact this)
  · intro a ha
    rw [hmap, keyedPrefix_gradeDiff _ _ _ _ _ _ (by omega), hCvan a ha, map_zero]

end SkewRibbonRecognition.Comparison
