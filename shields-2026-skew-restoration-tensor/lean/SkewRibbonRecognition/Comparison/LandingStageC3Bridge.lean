-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC3Bridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC3Bridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC3Bridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC3Splice
import SkewRibbonRecognition.Comparison.LandingStageCWeights
import SkewRibbonRecognition.Comparison.ActualSupport

/-!
# The cutoff-two current of a landing is the difference of two cell-splice differences

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: at cutoff two the current of
the difference array of the two coarse factors is
`J_2 = (s_{V ◁ CELL} - s_{CELL ◁ V}) - (s_{V' ◁ CELL} - s_{CELL ◁ V'})`, each term read as the
determinant of the coarse matrix in the returned letters with one column or row flag moved
(`jacobi_two_cwAdj`).

* `cwAdj_map`: a ring homomorphism commutes with `cwAdj`.
* `profileSpliceDiff`: the difference of the two cell-splice determinants of a profile.
* `landingJ2_eq`: `J_2` of `landingArray` is `profileSpliceDiff V - profileSpliceDiff V'`, in the
  returned letters of the landing.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Finset Matrix

section Map

variable {K : Type*} [CommRing K]

theorem cwAdj_map {N : ℕ} {F : Type*} [CommRing F] (f : K →+* F) (x y : Fin N → ℤ)
    (R : ℤ → K) (j k : ℤ) : f (cwAdj x y R j k) = cwAdj x y (fun l => f (R l)) j k := by
  classical
  unfold cwAdj
  by_cases hx : ∃ i, x i = j
  · by_cases hy : ∃ l, y l = k
    · rw [dif_pos hx, dif_pos hy, dif_pos hx, dif_pos hy]
      have h := congrFun (congrFun (RingHom.map_adjugate f (cwMatrix x y R)) hy.choose) hx.choose
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h
      show f ((cwMatrix x y R).adjugate hy.choose hx.choose) = _
      rw [h]
      rfl
    · rw [dif_pos hx, dif_neg hy, dif_pos hx, dif_neg hy, map_zero]
  · rw [dif_neg hx, dif_neg hx, map_zero]

theorem jacobiForm_sub (a b : ℕ → ℕ → K) (R : ℤ → K) (M c : ℕ) :
    jacobiForm (fun j k => a j k - b j k) R M c = jacobiForm a R M c - jacobiForm b R M c := by
  unfold jacobiForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Map

/-- The difference `det (column flag 0 moved) - det (row flag M moved)` of the two cell-splice
determinants of a profile in the letters `R`. -/
noncomputable def profileSpliceDiff {K : Type*} [CommRing K] {n : ℕ} (P : Profile n) (R : ℤ → K)
    (M : ℤ) : K :=
  det ((cwMatrix P.xi P.zeta R).updateCol (Fin.last n) (fun i => R (P.xi i + 1)))
    - det ((cwMatrix P.xi P.zeta R).updateRow 0 (fun l => R (M + 1 - P.zeta l)))

theorem absAdj_eq_cwAdj {n : ℕ} (P : Profile n) (j k : ℤ) :
    absAdj P j k = cwAdj P.xi P.zeta coherentLetter j k := rfl

/-- The coherent letters at the returned coordinates of a landing. -/
noncomputable def landingLetter (L : LandingData) (s : ℕ) (l : ℤ) : CoordField (LandingCoords L) :=
  evalOne (landingEv L s) (coherentLetter l)

theorem landingLetter_pos (L : LandingData) (s : ℕ) {l : ℤ} (hl : 1 ≤ l) :
    landingLetter L s l = landingR L l.toNat := by
  unfold landingLetter coherentLetter
  rw [dif_neg (by omega), dif_neg (by omega), map_mul, evalOne_X, one_mul, evalOne_C]
  exact landingEv_x L s ⟨l.toNat, by omega⟩

theorem profile_flags {n : ℕ} (P : Profile n) :
    Function.Injective P.xi ∧ Function.Injective P.zeta ∧
      (∀ i, 1 ≤ P.xi i ∧ P.xi i ≤ P.xi 0) ∧ (∀ l, 0 ≤ P.zeta l ∧ P.zeta l < P.xi 0) := by
  refine ⟨P.xi_strictAnti.injective, P.zeta_strictAnti.injective, fun i => ?_, fun l => ?_⟩
  · exact ⟨P.xi_pos i, P.xi_strictAnti.antitone (Fin.zero_le i)⟩
  · have h1 := P.zeta_strictAnti.antitone (Fin.zero_le l)
    have h2 := P.xi_sub_zeta 0
    have h3 := P.r_pos 0
    have h4 := P.zeta_nonneg l
    exact ⟨h4, by omega⟩

/-- **The cutoff-two current of a landing is the difference of the cell-splice differences of the
two coarse factors**, in the returned letters. -/
theorem landingJ2_eq (L : LandingData) (s : ℕ) :
    jacobiForm (landingArray L s)
        (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2
      = profileSpliceDiff (cellProfile L.V).2 (landingLetter L s) L.M
        - profileSpliceDiff (cellProfile L.V').2 (landingLetter L s) L.M := by
  have hR : (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0)
      = fun l : ℤ => if 1 ≤ l then landingLetter L s l else 0 := by
    funext l
    by_cases hl : 1 ≤ l
    · rw [if_pos hl, if_pos hl, landingLetter_pos L s hl]
    · rw [if_neg hl, if_neg hl]
  have hA : landingArray L s = fun j k : ℕ =>
      cwAdj (cellProfile L.V).2.xi (cellProfile L.V).2.zeta (landingLetter L s) j k
      - cwAdj (cellProfile L.V').2.xi (cellProfile L.V').2.zeta (landingLetter L s) j k := by
    funext j k
    unfold landingArray
    rw [map_sub, absAdj_eq_cwAdj, absAdj_eq_cwAdj, cwAdj_map, cwAdj_map]
    rfl
  rw [hR, hA, jacobiForm_sub]
  have hM : (L.M : ℤ) = (cellProfile L.V).2.xi 0 := span_eq_xi_zero L.connV
  have hM' : (L.M : ℤ) = (cellProfile L.V').2.xi 0 := by
    rw [← span_eq_xi_zero L.connV']
    have := L.span_eq
    unfold LandingData.M
    exact_mod_cast this
  have h2 : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  unfold profileSpliceDiff
  rw [jacobi_two_cwAdj (cellProfile L.V).2.xi (cellProfile L.V).2.zeta _
      (profile_flags _).1 (profile_flags _).2.1 L.M h2
      (fun i => by rw [hM]; exact (profile_flags _).2.2.1 i)
      (fun l => by rw [hM]; exact (profile_flags _).2.2.2 l) 0 (Fin.last _) (by rw [hM])
      (Profile.zeta_last _),
    jacobi_two_cwAdj (cellProfile L.V').2.xi (cellProfile L.V').2.zeta _
      (profile_flags _).1 (profile_flags _).2.1 L.M h2
      (fun i => by rw [hM']; exact (profile_flags _).2.2.1 i)
      (fun l => by rw [hM']; exact (profile_flags _).2.2.2 l) 0 (Fin.last _) (by rw [hM'])
      (Profile.zeta_last _)]

/-- **The pair cell-splice nonvanishing** (the content of `J_2^{[λ]} ≠ 0` in `ph:gradient`): the
two coarse factors of a landing have different cell-splice differences in the returned letters.
This is the open input of the nonvanishing of `J_2`; single-diagram fixed-cap rigidity gives
`s_{V ◁ CELL} ≠ s_{CELL ◁ V}` for one diagram that is not its own half-turn, not the inequality
between two coequal diagrams. -/
def LandingPairSplice (L : LandingData) (s : ℕ) : Prop :=
  profileSpliceDiff (cellProfile L.V).2 (landingLetter L s) L.M
    ≠ profileSpliceDiff (cellProfile L.V').2 (landingLetter L s) L.M

/-- The nonvanishing of the cutoff-two current `J_2` of a landing, from the pair cell-splice
nonvanishing. -/
theorem landing_J2_ne_zero_of_pairSplice (L : LandingData) (s : ℕ) (h : LandingPairSplice L s) :
    jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0 := by
  rw [landingJ2_eq]
  exact sub_ne_zero.mpr h

end SkewRibbonRecognition.Comparison
