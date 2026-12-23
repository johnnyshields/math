-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBArray.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBArray.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBArray.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBOpposite
import SkewRibbonRecognition.Comparison.LandingFirstRespArray

/-!
# The keyed coarse array over an explicit pair of profiles

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-grade`, `ph:finite-block`, for the
opposite field of `ph:transpose`.  Source: `keyedArray`, `keyedArray_weighted`, `keyedArray_neg`,
`keyedArray_big`, `keyedArray_flags` and `keyed_first_grade` of
`Comparison/LandingFirstRespArray.lean`, with `cellProfile L.V` and `cellProfile L.V'` replaced by
an explicit pair of profiles `(P, P')` of first coordinate `L.M`.  The opposite field of a landing
`L` with a nonempty ordinary mark is the finer `L.μ.anti` of case `(b)`, whose source is
`L.μ.anti ∘ L.V`, and whose coarse rows are those of the antitranspose
(`caseB_coarse_rows`), so its array is that of `(AT V, AT V')`
(`oppPair_connected`, `oppPair_schur`, `oppPair_ne`).  The phase `v - t` of the text of
`ph:transpose` is not used: only `s` and `t` occur.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Polynomial MvPolynomial

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgCA {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

noncomputable local instance fineAlgCA (L : LandingData) :
    Algebra (CoordField (FineCoords L)) (CoordField (LandingCoords L)) := fineAlgebra L

section ArrayO

variable (L : LandingData) {n n' : ℕ} (P : Profile n) (P' : Profile n')

/-- **The keyed coarse array** of the profile pair `(P, P')`, over the fine field. -/
noncomputable def keyedArrayO (s μ : ℕ) (j k : ℤ) :
    MvPolynomial (RetIdx L) (CoordField (FineCoords L)) :=
  MvPolynomial.aeval (graftVars L s) (gradeDiff μ P P' j k)

/-- The weight function of the array, `e D = area - D`. -/
noncomputable def arrayWeightO (D : ℤ) : ℤ := areaOf (betaDiagramOf P) - D

variable {P P'}

theorem keyedArrayO_weighted (hs : P.schur = P'.schur) (s μ : ℕ) (j k : ℤ) :
    IsWeightedHomogeneous (retWeight L) (keyedArrayO L P P' s μ j k) (arrayWeightO P (j - k)) := by
  have h := gradeDiff_weighted hs μ j k
  have := aeval_graft_weighted L s _ _ h
  unfold keyedArrayO arrayWeightO
  convert this using 2
  ring

theorem keyedArrayO_neg (hM : P.xi 0 = L.M) (hM' : P'.xi 0 = L.M) (s μ : ℕ) (j k : ℤ)
    (hj : j < 0) : keyedArrayO L P P' s μ j k = 0 := by
  unfold keyedArrayO
  rw [(gradeDiff_support μ P P' L.M hM hM').1 j k hj, map_zero]

theorem keyedArrayO_big (hM : P.xi 0 = L.M) (hM' : P'.xi 0 = L.M) (s μ : ℕ) (j k : ℤ)
    (hk : (L.M : ℤ) < k) : keyedArrayO L P P' s μ j k = 0 := by
  unfold keyedArrayO
  rw [(gradeDiff_support μ P P' L.M hM hM').2 j k hk, map_zero]

theorem keyedArrayO_flags (hM : P.xi 0 = L.M) (hM' : P'.xi 0 = L.M) (s μ : ℕ) (j k : ℤ)
    (h : j < 1 ∨ (L.M : ℤ) < j ∨ k < 0 ∨ (L.M : ℤ) ≤ k) : keyedArrayO L P P' s μ j k = 0 := by
  have hb := profile_flag_bounds P L.M hM
  have hb' := profile_flag_bounds P' L.M hM'
  have hz : gradeDiff μ P P' j k = 0 := by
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
  unfold keyedArrayO
  rw [hz, map_zero]

/-- **The first grade, on the keyed array of a profile pair.** -/
theorem keyed_first_gradeO (hM : P.xi 0 = L.M) (hM' : P'.xi 0 = L.M) (h3 : 3 ≤ L.M)
    (hs : P.schur = P'.schur) (hne : ∀ t, P'.cells ≠ translate t P.cells) (s μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ P P' j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g P P' j k = 0) :
    ∃ d : ℤ, d ∈ boxDist L.M ∧ (L.M : ℤ) - d ≤ d ∧ 1 ≤ (L.M : ℤ) - d ∧
      keyedPrefix (keyedArrayO L P P' s μ) L.M 1 d =
        keyedPrefix (keyedArrayO L P P' s μ) L.M (L.M - d) d ∧
      MvPolynomial.aeval (fun c : RetIdx L => (coordElt (c : LandingCoords L) :
        CoordField (LandingCoords L))) (keyedPrefix (keyedArrayO L P P' s μ) L.M (L.M - d) d) ≠ 0 ∧
      ∀ a, (L.M : ℤ) - d < a → keyedPrefix (keyedArrayO L P P' s μ) L.M a d = 0 := by
  have h3' : 3 ≤ P.xi 0 := by rw [hM]; exact_mod_cast h3
  obtain ⟨d, hd1, hd2, ha1, ha2, -, -, -, hC1, hC0, hCvan⟩ :=
    firstGradeStatement P P' (hM.trans hM'.symm) h3' hs hne μ hμ hfirst
  rw [hM] at hd1 hd2 ha1 ha2 hC1 hC0 hCvan
  have hmap : ∀ a D : ℤ, keyedPrefix (keyedArrayO L P P' s μ) L.M a D
      = MvPolynomial.aeval (graftVars L s) (keyedPrefix (gradeDiff μ P P') L.M a D) := by
    intro a D
    have e : keyedArrayO L P P' s μ = fun j k => (MvPolynomial.aeval (graftVars L s)).toRingHom
        (gradeDiff μ P P' j k) := by
      funext j k; rfl
    rw [e]
    have h := keyedPrefix_map (R := CoordRing)
      (S := MvPolynomial (RetIdx L) (CoordField (FineCoords L)))
      (MvPolynomial.aeval (graftVars L s)).toRingHom (gradeDiff μ P P') (L.M : ℤ) a D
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

end ArrayO

end SkewRibbonRecognition.Comparison
