/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedFlagsFromCoframes
import SkewRibbonRecognition.Cofaces.MixedKeyedBridge
import SkewRibbonRecognition.Comparison.SplAdjDiff

/-!
# The coframes and the boundary adjugate entries do not read the top letter

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the proper block and the
top vector of a diagram read only the letters of index below the span `M`, and the adjugate
entries on the top row and the last column delete the corner holding `H_M`.  Hence the coframes,
the corner and these adjugate entries at the landing letters `hMix` equal those at the neutral
letters `Function.update (hMix L s) M t`.

* `coframeOf_update`, `cornerOf_update`.
* `rowEntry_update`, `colEntry_update`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Matrix

section Generic

variable {K : Type*} [Field K] {n : ℕ}

theorem letterOf_update_lt (h : ℕ → K) (m : ℕ) (t : K) (k : ℤ) (hk : k < m) :
    letterOf (Function.update h m t) k = letterOf h k := by
  unfold letterOf
  by_cases h0 : k < 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0, Function.update_of_ne]
    omega

theorem properMatrixOf_update (D : BetaDiagram (n + 1)) (h : ℕ → K) (m : ℕ) (t : K)
    (hrow : ∀ i : Fin n, D.row i.succ < m) (hcol : ∀ j : Fin (n + 1), 0 ≤ D.col j) :
    properMatrixOf (Function.update h m t) D = properMatrixOf h D := by
  ext i j
  simp only [properMatrixOf, Matrix.of_apply]
  exact letterOf_update_lt h m t _ (by have := hrow i; have := hcol j.castSucc; omega)

theorem topVecOf_update (D : BetaDiagram (n + 1)) (h : ℕ → K) (m : ℕ) (t : K)
    (hrow : ∀ i : Fin n, D.row i.succ < m) (hcol : ∀ j : Fin (n + 1), 0 ≤ D.col j) :
    topVecOf (Function.update h m t) D = topVecOf h D := by
  funext i
  simp only [topVecOf]
  exact letterOf_update_lt h m t _ (by have := hrow i; have := hcol (Fin.last n); omega)

theorem coframeOf_update (D : BetaDiagram (n + 1)) (h : ℕ → K) (m : ℕ) (t : K)
    (hrow : ∀ i : Fin n, D.row i.succ < m) (hcol : ∀ j : Fin (n + 1), 0 ≤ D.col j) :
    coframeOf (Function.update h m t) D = coframeOf h D := by
  rw [coframeOf_eq_uniPoly, coframeOf_eq_uniPoly]
  unfold coframeVecOf
  rw [properMatrixOf_update D h m t hrow hcol, topVecOf_update D h m t hrow hcol]

theorem cornerOf_update (D : BetaDiagram (n + 1)) (h : ℕ → K) (m : ℕ) (t : K)
    (hrow : ∀ i : Fin n, D.row i.succ < m) (hcol : ∀ j : Fin (n + 1), 0 ≤ D.col j) :
    cornerOf (Function.update h m t) D = cornerOf h D := by
  unfold cornerOf
  rw [properMatrixOf_update D h m t hrow hcol]

end Generic

section Landing

variable {L : LandingData} {n : ℕ}

theorem profile_row_lt (P : Profile n) (i : Fin n) :
    (betaDiagramOf P).row i.succ < (((P.xi 0).toNat : ℕ) : ℤ) := by
  have h1 : P.xi i.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
  have h2 := P.xi_pos i.succ
  show P.xi i.succ < _
  omega

theorem profile_col_nonneg (P : Profile n) (j : Fin (n + 1)) : 0 ≤ (betaDiagramOf P).col j :=
  P.zeta_nonneg j

/-- **The right coframe at the neutral letters is the right coframe at `hMix`.** -/
theorem coframeOf_hN_eq (s : ℕ) (P : Profile n) (t : CoordField (LandingCoords L)) :
    coframeOf (Function.update (hMix L s) (P.xi 0).toNat t) (betaDiagramOf P)
      = coframeOf (hMix L s) (betaDiagramOf P) :=
  coframeOf_update _ _ _ t (profile_row_lt P) (profile_col_nonneg P)

theorem cornerOf_hN_eq (s : ℕ) (P : Profile n) (t : CoordField (LandingCoords L)) :
    cornerOf (Function.update (hMix L s) (P.xi 0).toNat t) (betaDiagramOf P)
      = cornerOf (hMix L s) (betaDiagramOf P) :=
  cornerOf_update _ _ _ t (profile_row_lt P) (profile_col_nonneg P)

/-- **The left coframe at the neutral letters is the left coframe at `hMix`.** -/
theorem leftCoframeOf_hN_eq (s : ℕ) (P : Profile n) (t : CoordField (LandingCoords L))
    (hD : (betaDiagramOf P).Connected) :
    leftCoframeOf (Function.update (hMix L s) (P.xi 0).toNat t) (betaDiagramOf P)
      = leftCoframeOf (hMix L s) (betaDiagramOf P) := by
  have hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det :=
    isUnit_iff_ne_zero.mpr (properDet_hMix_ne_zero s hD)
  have hT' : IsUnit (properMatrixOf (Function.update (hMix L s) (P.xi 0).toNat t)
      (betaDiagramOf P)).det := by
    rw [properMatrixOf_update _ _ _ t (profile_row_lt P) (profile_col_nonneg P)]; exact hT
  have e1 := (leftCoframe_eq_leftCoframeOf _ P hT').symm
  have e2 := (leftCoframe_eq_leftCoframeOf _ P hT).symm
  unfold Comparison.leftCoframe at e1 e2
  rw [e1, e2]
  have hx : (P.rotate.xi 0) = P.xi 0 := by
    rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last, sub_zero]
  have := coframeOf_update (betaDiagramOf P.rotate) (hMix L s) (P.xi 0).toNat t
    (fun i => by
      have h1 : P.rotate.xi i.succ < P.rotate.xi 0 := P.rotate.xi_strictAnti (Fin.succ_pos i)
      have h2 := P.rotate.xi_pos i.succ
      show P.rotate.xi i.succ < _
      rw [hx] at h1
      have := P.xi_pos 0
      omega) (profile_col_nonneg P.rotate)
  exact this

end Landing

section Adjugate

variable {K : Type*} [CommRing K] {n : ℕ}

theorem adjugate_last_eq_of_agree (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : ∀ r c, ¬ (r = 0 ∧ c = Fin.last n) → A r c = B r c) (r : Fin (n + 1)) :
    A.adjugate (Fin.last n) r = B.adjugate (Fin.last n) r := by
  rw [adjugate_fin_succ_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix]
  congr 2
  ext a b
  simp only [Matrix.submatrix_apply]
  exact h _ _ (fun hh => by
    have := hh.2
    rw [Fin.succAbove_last] at this
    exact absurd this (Fin.castSucc_lt_last b).ne)

theorem adjugate_zero_eq_of_agree (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : ∀ r c, ¬ (r = 0 ∧ c = Fin.last n) → A r c = B r c) (c : Fin (n + 1)) :
    A.adjugate c 0 = B.adjugate c 0 := by
  rw [adjugate_fin_succ_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix]
  congr 2
  ext a b
  simp only [Matrix.submatrix_apply]
  exact h _ _ (fun hh => by
    have := hh.1
    rw [Fin.succAbove_zero] at this
    exact absurd this (Fin.succ_ne_zero a))

end Adjugate

section LandingAdj

variable {L : LandingData} {n : ℕ}

theorem fullMatrixOf_update_agree (s : ℕ) (P : Profile n) (t : CoordField (LandingCoords L)) :
    ∀ r c, ¬ (r = 0 ∧ c = Fin.last n) →
      fullMatrixOf (Function.update (hMix L s) (P.xi 0).toNat t) (betaDiagramOf P) r c
        = fullMatrixOf (hMix L s) (betaDiagramOf P) r c := by
  intro r c hrc
  simp only [fullMatrixOf, Matrix.of_apply]
  refine letterOf_update_lt _ _ _ _ ?_
  show P.xi r - P.zeta c < (((P.xi 0).toNat : ℕ) : ℤ)
  have h1 := P.zeta_nonneg c
  have h2 := P.xi_pos 0
  by_cases hr : r = 0
  · subst hr
    have hc : c ≠ Fin.last n := fun hc => hrc ⟨rfl, hc⟩
    have : P.zeta (Fin.last n) < P.zeta c := P.zeta_strictAnti (lt_of_le_of_ne (Fin.le_last c) hc)
    rw [P.zeta_last] at this
    omega
  · have : P.xi r < P.xi 0 := P.xi_strictAnti (Fin.pos_iff_ne_zero.mpr hr)
    omega

theorem rowEntry_update (s : ℕ) (P : Profile n) (t : CoordField (LandingCoords L)) (D : ℤ) :
    rowEntry P (Function.update (hMix L s) (P.xi 0).toNat t) D = rowEntry P (hMix L s) D := by
  classical
  unfold rowEntry
  split_ifs with hx
  · exact adjugate_last_eq_of_agree _ _ (fullMatrixOf_update_agree s P t) _
  · rfl

theorem colEntry_update (s : ℕ) (P : Profile n) (t : CoordField (LandingCoords L)) (E : ℤ) :
    colEntry P (Function.update (hMix L s) (P.xi 0).toNat t) E = colEntry P (hMix L s) E := by
  classical
  unfold colEntry
  split_ifs with hy
  · exact adjugate_zero_eq_of_agree _ _ (fullMatrixOf_update_agree s P t) _
  · rfl

end LandingAdj

section KeyedNeutral

variable {L : LandingData} {n : ℕ}

/-- **The boundary entries of the keyed array, with neutrality at the neutral letters.**  The
`hdet` is at `hN = update (hMix L s) M t`; the entries and coframes are at `hMix`, and are the
same at `hN`. -/
theorem keyedBoundary_diff_neutral (s : ℕ) {P P' : Profile n} (hs : P.schur = P'.schur)
    (t : CoordField (LandingCoords L))
    (hdet : (fullMatrixOf (Function.update (hMix L s) (P.xi 0).toNat t) (betaDiagramOf P)).det = 0)
    (hM : P.xi 0 = P'.xi 0) {D : ℤ} (hD0 : 0 < D) (hDM : D < P.xi 0) :
    (evalOne (landingEvMix L s) (absAdj P D 0) - evalOne (landingEvMix L s) (absAdj P' D 0)
      = cornerOf (hMix L s) (betaDiagramOf P) *
        ((leftCoframeOf (hMix L s) (betaDiagramOf P)).coeff (P.xi 0 - D).toNat -
          (leftCoframeOf (hMix L s) (betaDiagramOf P')).coeff (P.xi 0 - D).toNat)) ∧
    (evalOne (landingEvMix L s) (absAdj P (P.xi 0) D)
        - evalOne (landingEvMix L s) (absAdj P' (P'.xi 0) D)
      = cornerOf (hMix L s) (betaDiagramOf P) *
        ((coframeOf (hMix L s) (betaDiagramOf P)).coeff D.toNat -
          (coframeOf (hMix L s) (betaDiagramOf P')).coeff D.toNat)) := by
  have hD := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P
  have hD' := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P'
  set hN := Function.update (hMix L s) (P.xi 0).toNat t with hNdef
  have hN' : Function.update (hMix L s) (P'.xi 0).toNat t = hN := by rw [hNdef, hM]
  have hT : IsUnit (properMatrixOf hN (betaDiagramOf P)).det := by
    rw [hNdef, properMatrixOf_update _ _ _ t (profile_row_lt P) (profile_col_nonneg P)]
    exact isUnit_iff_ne_zero.mpr (properDet_hMix_ne_zero s hD)
  have hT' : IsUnit (properMatrixOf hN (betaDiagramOf P')).det := by
    rw [← hN', properMatrixOf_update _ _ _ t (profile_row_lt P') (profile_col_nonneg P')]
    exact isUnit_iff_ne_zero.mpr (properDet_hMix_ne_zero s hD')
  have e1 := rowEntry_diff hs hN hT hT' hdet hM hD0 hDM
  have e2 := colEntry_diff hs hN hT hT' hdet hD0
  have c1 : cornerOf hN (betaDiagramOf P) = cornerOf (hMix L s) (betaDiagramOf P) :=
    cornerOf_hN_eq s P t
  have l1 := leftCoframeOf_hN_eq s P t hD
  have l1' : leftCoframeOf hN (betaDiagramOf P') = leftCoframeOf (hMix L s) (betaDiagramOf P') := by
    rw [← hN']; exact leftCoframeOf_hN_eq s P' t hD'
  have r1 := coframeOf_hN_eq s P t
  have r1' : coframeOf hN (betaDiagramOf P') = coframeOf (hMix L s) (betaDiagramOf P') := by
    rw [← hN']; exact coframeOf_hN_eq s P' t
  refine ⟨?_, ?_⟩
  · rw [evalOne_absAdj_zero_row s P D hDM, evalOne_absAdj_zero_row s P' D (hM ▸ hDM),
      ← rowEntry_update s P t, ← rowEntry_update s P' t, hN', e1, c1]
    rw [l1, l1']
  · rw [evalOne_absAdj_col_pos s P D hD0, evalOne_absAdj_col_pos s P' D hD0,
      ← colEntry_update s P t, ← colEntry_update s P' t, hN', e2, c1]
    rw [r1, r1']

end KeyedNeutral

end SkewRibbonRecognition.Comparison
