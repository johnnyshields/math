-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckGeneric.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckGeneric.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckGeneric.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckK
import SkewRibbonRecognition.Endpoints.AllJCrossed

/-!
# The generic coherent letters at the returned coordinates of a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:all-J` and `ph:gradient`: the cutoff
family `J_a` of `ph:all-J` is computed over the generic letters `R_0 = ϑ`, `R_ℓ = H_ℓ`; the
landing evaluates the coherent letters at independent coordinates, so the generic ring maps
injectively into the field of the landing chart.

* `idxOpt`: the index equivalence `ℕ ≃ Option ℕ+` (`0 ↦ none`).
* `genMap L s`: the ring map `ℚ[ϑ, H₁, H₂, …] → CoordField`, `H_k ↦ R_k`, `ϑ ↦ R_0`.
* `genMap_injective`: it is injective.
* `genMap_letterOf`: it carries the generic letter to the coherent letter at the landing.
* `genMap_keyAdj`: it carries the keyed adjugate of a profile to the absolute adjugate entry.
* `genMap_adjDiff`: it carries the generic adjugate difference to the landing array.
* `genMap_allJ`: it carries `J_a` of `ph:all-J` to the unfurled landing current.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Endpoints Comparison SkewCoframeRigidity.Coframe Matrix

namespace LineTail

/-- The index equivalence `ℕ → Option ℕ+`, `0 ↦ none`, `k ↦ some k`. -/
def idxOpt (k : ℕ) : Option ℕ+ := if h : 0 < k then some ⟨k, h⟩ else none

theorem idxOpt_injective : Function.Injective idxOpt := by
  intro a b h
  unfold idxOpt at h
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> simp [ha, hb] at h
  · have := congrArg PNat.val (Option.some.inj h)
    exact this
  · omega

variable (L : LandingData) (s : ℕ)

/-- The ring map from the generic coherent ring to the field of the landing chart. -/
noncomputable def genMap : CohRing →+* CoordField (LandingCoords L) :=
  MvPolynomial.eval₂Hom (Rat.castHom _) fun k =>
    algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L))
      (MvPolynomial.X (landingKappa L s (idxOpt k)))

theorem genMap_X (k : ℕ) :
    genMap L s (MvPolynomial.X k) = algebraMap (MvPolynomial (LandingCoords L) ℚ)
      (CoordField (LandingCoords L)) (MvPolynomial.X (landingKappa L s (idxOpt k))) := by
  simp [genMap]

theorem genMap_eq : genMap L s =
    (algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L))).comp
      (MvPolynomial.rename (landingKappa L s ∘ idxOpt) :
        MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial (LandingCoords L) ℚ).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
  · exact congrArg (fun f => f r) (RingHom.ext_rat
      ((genMap L s).comp MvPolynomial.C) (((algebraMap (MvPolynomial (LandingCoords L) ℚ)
        (CoordField (LandingCoords L))).comp
        (MvPolynomial.rename (landingKappa L s ∘ idxOpt) :
        MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial (LandingCoords L) ℚ).toRingHom).comp
        MvPolynomial.C))
  · simp [genMap_X]

theorem genMap_injective : Function.Injective (genMap L s) := by
  rw [genMap_eq]
  exact (IsFractionRing.injective _ _).comp
    (MvPolynomial.rename_injective _ ((landingKappa_injective L s).comp idxOpt_injective))

theorem genMap_letterOf (l : ℤ) :
    genMap L s (letterOf (MvPolynomial.X : ℕ → CohRing) l) =
      evalOne (landingEv L s) (coherentLetter l) := by
  by_cases hneg : l < 0
  · simp [letterOf, hneg, coherentLetter]
  by_cases h0 : l = 0
  · subst h0
    simp only [letterOf, lt_self_iff_false, ite_false, Int.toNat_zero, genMap_X, coherentLetter,
      dite_false, dite_true, evalOne_C, landingEv_eq]
    simp [idxOpt]
  · have hpos : 0 < l.toNat := by omega
    simp only [letterOf, hneg, ite_false, genMap_X, coherentLetter, dite_false, h0, map_mul,
      evalOne_X, one_mul, evalOne_C, landingEv_eq]
    simp [idxOpt, hpos, MvPolynomial.rename_X]

theorem genMap_fullMatrix {n : ℕ} (P : Profile n) :
    (genMap L s).mapMatrix (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) (betaDiagramOf P)) =
      (evalOne (landingEv L s)).mapMatrix (coherentMatrix P) := by
  ext i j
  simp [fullMatrixOf, coherentMatrix, betaDiagramOf, genMap_letterOf]

theorem genMap_adjugate_fullMatrix {n : ℕ} (P : Profile n) (c r : Fin (n + 1)) :
    genMap L s (adjugate (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) (betaDiagramOf P)) c r) =
      evalOne (landingEv L s) (adjugate (coherentMatrix P) c r) := by
  have h1 := congrFun (congrFun (RingHom.map_adjugate (genMap L s)
    (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) (betaDiagramOf P))) c) r
  have h2 := congrFun (congrFun (RingHom.map_adjugate (evalOne (landingEv L s))
    (coherentMatrix P)) c) r
  have h3 := genMap_fullMatrix L s P
  change genMap L s _ = _ at h1
  change evalOne (landingEv L s) _ = _ at h2
  rw [h1, h3, ← h2]

/-- **The generic keyed adjugate goes to the absolute adjugate entry.** -/
theorem genMap_keyAdj {n : ℕ} (P : Profile n) (j k : ℤ) :
    genMap L s (keyAdj (betaDiagramOf P) j k) = evalOne (landingEv L s) (absAdj P j k) := by
  classical
  by_cases hx : ∃ i, P.xi i = j
  · by_cases hy : ∃ l, P.zeta l = k
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨l, rfl⟩ := hy
      rw [show P.xi i = (betaDiagramOf P).row i from rfl,
        show P.zeta l = (betaDiagramOf P).col l from rfl, keyAdj_apply,
        show (betaDiagramOf P).row i = P.xi i from rfl,
        show (betaDiagramOf P).col l = P.zeta l from rfl, absAdj_xi_zeta,
        genMap_adjugate_fullMatrix]
    · rw [keyAdj_of_col _ _ (fun c h => hy ⟨c, h⟩), absAdj_eq_zero_of_not_zeta P _ hy]
      simp
  · rw [keyAdj_of_row _ (fun r h => hx ⟨r, h⟩), absAdj_eq_zero_of_not_xi P _ hx]
    simp

/-- **The generic adjugate difference goes to the landing array.** -/
theorem genMap_adjDiff (j k : ℕ) :
    genMap L s (adjDiff (cellProfile L.V).2 (cellProfile L.V').2 j k) = landingArray L s j k := by
  unfold adjDiff landingArray
  rw [map_sub, map_sub, genMap_keyAdj, genMap_keyAdj]

/-- **The generic adjugate difference at integer flags.** -/
theorem genMap_adjDiffZ (j k : ℤ) :
    genMap L s (adjDiff (cellProfile L.V).2 (cellProfile L.V').2 j k) =
      evalOne (landingEv L s) (absAdj (cellProfile L.V).2 j k - absAdj (cellProfile L.V').2 j k) := by
  unfold adjDiff
  rw [map_sub, map_sub, genMap_keyAdj, genMap_keyAdj]

/-- **`ph:all-J` at a landing.**  For a landing there is `2 ≤ a < M` whose generic current
`J_a` is nonzero, hence nonzero at the returned coordinates of the landing. -/
theorem exists_allJ_ne_zero (L : LandingData) (s : ℕ) :
    ∃ a : ℤ, 2 ≤ a ∧ a < L.M ∧ genMap L s (allJ (cellProfile L.V).2 (cellProfile L.V').2 a) ≠ 0 := by
  have h1 := span_eq_xi_zero L.connV
  have h2 := span_eq_xi_zero L.connV'
  have hM : (cellProfile L.V).2.xi 0 = (cellProfile L.V').2.xi 0 := by
    have := L.span_eq
    rw [← h1, ← h2]; exact_mod_cast this
  have h3 : 3 ≤ (cellProfile L.V).2.xi 0 := by
    have := L.span_ge
    rw [← h1]; exact_mod_cast this
  have hsch : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := landing_profile_schur_eq L
  have hne : ∀ t : ℤ × ℤ, (cellProfile L.V').2.cells ≠
      SkewGluing.translate t (cellProfile L.V).2.cells := by
    intro t ht
    obtain ⟨u, hu⟩ := L.connV.exists_translate_cells
    obtain ⟨u', hu'⟩ := L.connV'.exists_translate_cells
    apply L.ne (u' + t + -u)
    have hc : (cellProfile L.V).2.cells = SkewGluing.translate (-u) L.V := by
      conv_rhs => rw [hu]
      rw [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    rw [hu', ht, hc, SkewGluing.translate_translate, SkewGluing.translate_translate]
  obtain ⟨a, ha2, haM, hJ⟩ := Endpoints.allJStatement _ _ hM h3 hsch hne
  refine ⟨a, ha2, by unfold LandingData.M; omega, ?_⟩
  intro h0
  apply hJ
  have : allJ (cellProfile L.V).2 (cellProfile L.V').2 a = 0 :=
    (genMap_injective L s) (by rw [h0, map_zero])
  rw [this]; exact dvd_zero _

end LineTail

end SkewRibbonRecognition
