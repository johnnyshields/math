-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyPsi.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyPsi.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyPsi.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyChain
import SkewRibbonRecognition.Completion.EndpointRecovery

/-!
# The coarse adjugate in the chart alphabet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": the
coarse Jacobi--Trudi matrix of `V` in the alphabet `φ` and its adjugate.  `ψ : Λ → F`, `h_n ↦ Φ_n`
carries the keyed adjugate of `V` to the adjugate of the Schur complement `Z`.

* `psiOf`, `psi_hh`: the evaluation and its value on the letters.
* `portXs_eq_xi`, `portYs_eq_zeta`: the ascending ports are the reversed beta lists.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section psi

variable {F : Type} [Field F] [Algebra ℚ F]

/-- The evaluation `ψ : Λ → F`, `h_n ↦ Φ_n`. -/
noncomputable def psiOf (Φ : ℕ → F) : Lambda →ₐ[ℚ] F := MvPolynomial.aeval fun n : ℕ+ => Φ n

theorem psi_hh (Φ : ℕ → F) (hΦ : Φ 0 = 1) (m : ℤ) : psiOf Φ (hh m) = Hl Φ m := by
  unfold hh Hl
  by_cases hm : m < 0
  · simp [hm]
  · simp only [hm, if_false]
    unfold hPos
    by_cases h0 : 0 < m.toNat
    · rw [dif_pos h0]
      exact MvPolynomial.aeval_X (fun n : ℕ+ => Φ n) (⟨m.toNat, h0⟩ : ℕ+)
    · have : m.toNat = 0 := by omega
      simp [h0, this, hΦ]

end psi

section ports

variable {V : Diagram} (hV : IsConnectedSkew V)

theorem card_betaX_succ : (betaX V).card = (cellProfile V).1 + 1 := by
  unfold betaX
  rw [Finset.card_image_of_injective _ (cellProfile V).2.xi_strictAnti.injective]
  simp

theorem card_betaY_succ : (betaY V).card = (cellProfile V).1 + 1 := by
  unfold betaY
  rw [Finset.card_image_of_injective _ (cellProfile V).2.zeta_strictAnti.injective]
  simp

/-- The reversal identifying the ascending ports with the descending profile indices. -/
noncomputable def portPerm (V : Diagram) : Fin (betaX V).card → Fin ((cellProfile V).1 + 1) :=
  fun a => Fin.rev (Fin.cast (card_betaX_succ (V := V)) a)

theorem portPerm_bijective : Function.Bijective (portPerm V) := by
  refine ⟨fun a b h => ?_, fun i => ?_⟩
  · unfold portPerm at h
    have := Fin.rev_injective h
    exact Fin.cast_injective _ this
  · refine ⟨Fin.cast (card_betaX_succ (V := V)).symm (Fin.rev i), ?_⟩
    simp [portPerm]

include hV in
theorem portXs_eq_xi (a : Fin (betaX V).card) :
    ((portXs V a : ℕ) : ℤ) = (cellProfile V).2.xi (portPerm V a) := by
  rw [portXs_cast hV]
  have hf : (fun b : Fin (betaX V).card => (cellProfile V).2.xi (portPerm V b)) =
      (betaX V).orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique rfl (fun b => ?_) ?_
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro b c hbc
      apply (cellProfile V).2.xi_strictAnti
      simp only [portPerm]
      rw [Fin.rev_lt_rev]
      exact hbc
  exact (congrFun hf a).symm

include hV in
theorem portYs_eq_zeta (a : Fin (betaX V).card) :
    ((portYs V a : ℕ) : ℤ) = (cellProfile V).2.zeta (portPerm V a) := by
  rw [portYs_cast hV]
  have hf : (fun b : Fin (betaX V).card => (cellProfile V).2.zeta (portPerm V b)) =
      (betaY V).orderEmbOfFin (card_betaX_eq_betaY V).symm := by
    refine Finset.orderEmbOfFin_unique (card_betaX_eq_betaY V).symm (fun b => ?_) ?_
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro b c hbc
      apply (cellProfile V).2.zeta_strictAnti
      simp only [portPerm]
      rw [Fin.rev_lt_rev]
      exact hbc
  exact (congrFun hf a).symm

end ports

section adj

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.HasPhases 0 0)
  {V : Diagram}

/-- The permutation as an equivalence. -/
noncomputable def portEquiv (V : Diagram) : Fin (betaX V).card ≃ Fin ((cellProfile V).1 + 1) :=
  Equiv.ofBijective _ portPerm_bijective

theorem eZ_eq_psi (hW : μ.W = ∅) (hV : IsConnectedSkew V) {t : ℤ × ℤ}
    (ht : μ.E = translate t (rotate μ.E)) {L : ℕ}
    {g q : ℕ → ℕ → FractionRing Lambda} {φ : ℕ → FractionRing Lambda}
    (hrec : ChartRecurrence (span μ.E) L (chartC μ.E) (chartD μ.E) (fun n => hΛ (n : ℤ)) φ g q)
    (hML : span V ≤ L) :
    eZ hl hc hph (V := V) =
      ((psiOf (chartPhi φ)).toRingHom.mapMatrix
        (SkewGluing.jtMatrix (cellProfile V).2.xi (cellProfile V).2.zeta)).submatrix (portEquiv V)
        (portEquiv V) := by
  have hΦ : chartPhi φ 0 = 1 := by simp [chartPhi]
  ext x y
  have hx := portXs_eq_xi hV x
  have hy := portYs_eq_zeta hV y
  simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, SkewGluing.jtMatrix,
    Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  change _ = psiOf (chartPhi φ) (hh ((cellProfile V).2.xi (portPerm V x) -
    (cellProfile V).2.zeta (portPerm V y)))
  rw [psi_hh _ hΦ, ← hx, ← hy]
  have hxL : portXs V x ≤ L := (portXs_le hV x).trans hML
  by_cases hyx : portYs V y ≤ portXs V x
  · rw [chain_Z hl hc hph hW hV ht hrec (hML.trans (Nat.le_succ _)) x y hxL hyx]
    simp only [Hl]
    rw [if_neg (by omega)]
    congr 1; omega
  · rw [chain_Z_neg hl hc hph hW hV ht hrec (hML.trans (Nat.le_succ _)) x y (by omega)]
    simp only [Hl]
    rw [if_pos (by omega)]

theorem adjZ_left (hW : μ.W = ∅) (hV : IsConnectedSkew V) {t : ℤ × ℤ}
    (ht : μ.E = translate t (rotate μ.E)) {L : ℕ}
    {g q : ℕ → ℕ → FractionRing Lambda} {φ : ℕ → FractionRing Lambda}
    (hrec : ChartRecurrence (span μ.E) L (chartC μ.E) (chartD μ.E) (fun n => hΛ (n : ℤ)) φ g q)
    (hML : span V ≤ L) (y0 x : Fin (betaX V).card) (hy0 : portYs V y0 = 0) :
    adjugate (eZ hl hc hph (V := V)) y0 x =
      psiOf (chartPhi φ) (diagramAdj V (portXs V x) 0) := by
  rw [eZ_eq_psi hl hc hph hW hV ht hrec hML]
  have hs : portEquiv V y0 = Fin.last _ := by
    apply (cellProfile V).2.zeta_strictAnti.injective
    have := portYs_eq_zeta hV y0
    rw [(cellProfile V).2.zeta_last]
    show (cellProfile V).2.zeta (portPerm V y0) = 0
    rw [← this, hy0]; rfl
  rw [Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply, hs]
  have hx : diagramAdj V (portXs V x) 0 = adjugate (SkewGluing.jtMatrix (cellProfile V).2.xi
      (cellProfile V).2.zeta) (Fin.last _) (portEquiv V x) := by
    rw [← (cellProfile V).2.zeta_last]
    unfold diagramAdj
    have : ((portXs V x : ℕ) : ℤ) = (cellProfile V).2.xi (portEquiv V x) := portXs_eq_xi hV x
    rw [this]
    exact EndpointRec.keyedAdj_eq _ _ _
  rw [hx, ← RingHom.map_adjugate]
  rfl

theorem adjZ_right (hW : μ.W = ∅) (hV : IsConnectedSkew V) {t : ℤ × ℤ}
    (ht : μ.E = translate t (rotate μ.E)) {L : ℕ}
    {g q : ℕ → ℕ → FractionRing Lambda} {φ : ℕ → FractionRing Lambda}
    (hrec : ChartRecurrence (span μ.E) L (chartC μ.E) (chartD μ.E) (fun n => hΛ (n : ℤ)) φ g q)
    (hML : span V ≤ L) (x0 y : Fin (betaX V).card) (hx0 : portXs V x0 = span V) :
    adjugate (eZ hl hc hph (V := V)) y x0 =
      psiOf (chartPhi φ) (diagramAdj V (span V) (portYs V y)) := by
  rw [eZ_eq_psi hl hc hph hW hV ht hrec hML]
  have hspan : (span V : ℤ) = (cellProfile V).2.xi 0 := EndpointRec.span_eq hV
  have hs : portEquiv V x0 = 0 := by
    apply (cellProfile V).2.xi_strictAnti.injective
    have := portXs_eq_xi hV x0
    show (cellProfile V).2.xi (portPerm V x0) = _
    rw [← this, hx0, hspan]
  rw [Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply, hs]
  have hy : diagramAdj V (span V) (portYs V y) = adjugate (SkewGluing.jtMatrix
      (cellProfile V).2.xi (cellProfile V).2.zeta) (portEquiv V y) 0 := by
    unfold diagramAdj
    have h1 : ((portYs V y : ℕ) : ℤ) = (cellProfile V).2.zeta (portEquiv V y) := portYs_eq_zeta hV y
    rw [hspan, h1]
    exact EndpointRec.keyedAdj_eq _ _ _
  rw [hy, ← RingHom.map_adjugate]
  rfl

end adj

end SkewRibbonRecognition
