/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapDetBridge
import SkewRestorationBash.Exit.StraightHeadCapWindows
import SkewRestorationBash.Exit.BalancedMultiplicitySum

/-!
# The upper cap of a diagram is the lower cap of its half-turn

The determinant of the upper weak cap of a connected diagram `D` (the flags above `w'`, reflected
about the span) equals the determinant of the lower weak cap of the half-turn of `D` at precision
`w + 1 = span D - w'`.  The proper Jacobi–Trudi matrix of the rotated profile is the transpose of
that of the profile, reindexed by the reversal of the index set, and the slots of the lower cap of
the rotation are the reversed slots of the upper cap.  Hence the mapped actual cap of the
half-turn has the determinant of the upper weak cap.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast)

/-- **The principal minor of the profile matrix, for any slot set.** -/
theorem weakCapRestrict_profile_detA {r : ℕ} (P : Profile r) (s : Finset (Fin r)) :
    (weakCapRestrict (profileProperCap P) s).detA =
      ((profileJT P).submatrix (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det := by
  classical
  have hmat : SkewCofactorIndependence.betaBoard (weakCapRestrict (profileProperCap P) s).X
      (weakCapRestrict (profileProperCap P) s).Y =
      (profileJT P).submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl) := by
    ext a b
    simp only [SkewCofactorIndependence.betaBoard, Matrix.of_apply, Matrix.submatrix_apply,
      profileJT]
    rw [SkewRibbonRecognition.Endpoints.complete_eq_hh]
    rfl
  unfold WeakCap.detA
  rw [hmat]
  exact det_submatrix_range (profileJT P) s _ (RelEmbedding.injective _)
    (by simp [Finset.range_orderEmbOfFin])

/-- **The profile matrix of the rotation is the reversed transpose.** -/
theorem profileJT_rotate {r : ℕ} (P : Profile r) :
    profileJT P.rotate = (profileJT P).transpose.submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  simp only [profileJT, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    Fin.revPerm_apply]
  rw [Profile.xi_rotate, Profile.zeta_rotate, Fin.rev_succ, Fin.rev_castSucc]
  congr 1
  ring

/-- **The lower cap of the rotation has the determinant of the upper cap.** -/
theorem lowerRotate_detA_eq_restrict_upper {r : ℕ} (P : Profile r) (q w' : ℕ)
    (hT : P.xi 0 = ((q + w' : ℕ) : ℤ))
    (hcut : ∀ i : Fin r, P.rotate.xi i.succ < (q : ℤ) ↔ P.rotate.zeta i.castSucc < (q : ℤ)) :
    (lowerWeakCap (profileProperCap P.rotate) q).detA =
      (weakCapRestrict (profileProperCap P) (upperCapSlots (profileProperCap P) w')).detA := by
  classical
  unfold lowerWeakCap
  rw [weakCapRestrict_profile_detA, weakCapRestrict_profile_detA]
  have hmem : ∀ i : Fin r, i ∈ lowerCapSlots (profileProperCap P.rotate) q ↔
      i.rev ∈ upperCapSlots (profileProperCap P) w' := by
    intro i
    simp only [lowerCapSlots, upperCapSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : (profileProperCap P.rotate).X i < (q : ℤ) ↔ P.rotate.xi i.succ < (q : ℤ) := Iff.rfl
    rw [h1, hcut i]
    rw [Profile.zeta_rotate]
    have h2 : (profileProperCap P).X i.rev = P.xi i.rev.succ := rfl
    rw [h2, show (i.castSucc).rev = i.rev.succ from Fin.rev_castSucc i]
    omega
  let φ : ↥(upperCapSlots (profileProperCap P) w') ≃ ↥(lowerCapSlots (profileProperCap P.rotate) q) :=
    { toFun := fun u => ⟨u.val.rev, (hmem u.val.rev).mpr (by simpa using u.property)⟩
      invFun := fun v => ⟨v.val.rev, (hmem v.val).mp v.property⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp) }
  rw [← Matrix.det_submatrix_equiv_self φ]
  rw [← Matrix.det_transpose (Matrix.submatrix (profileJT P) Subtype.val Subtype.val)]
  congr 1
  ext u v
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, profileJT_rotate, φ,
    Equiv.coe_fn_mk, Fin.revPerm_apply, Fin.rev_rev]

-- TODO-COPIED: `proper_cap_top` of `StraightHeadCapPair.lean`, where it is private.
private theorem proper_cap_top' {D : Diagram} (hD : IsConnectedSkew D) (i : Fin (cellProfile D).1) :
    (profileProperCap (cellProfile D).2).X i < (span D : ℤ) := by
  rw [SkewRibbonPeriod.span_eq_xi_zero hD]
  exact (cellProfile D).2.xi_strictAnti (Fin.succ_pos i)

/-- **The mapped actual cap of the half-turn has the determinant of the upper weak cap.** -/
theorem ofCut_rotate_capRational_eq_upperWeakCap_detA {D : Diagram} (hD : IsConnectedSkew D)
    {w w' : ℕ} (hS : span D = w + 1 + w') (hc : HasPhysicalSquareCutBefore (rotate D) (w + 1))
    (hTop : ∀ i, (profileProperCap (cellProfile D).2).X i < ((w + 1 + w' : ℕ) : ℤ)) :
    capRational ((((OneTailActualCap.ofCut (rotate D) w hc).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      (upperWeakCap (profileProperCap (cellProfile D).2) (w + 1) w' hTop).detA := by
  classical
  rw [ofCut_capRational_eq_lowerWeakCap_detA hc]
  have e := cellProfile_rotate hD
  have hcut : ∀ i : Fin (cellProfile D).1,
      (cellProfile D).2.rotate.xi i.succ < ((w + 1 : ℕ) : ℤ) ↔
        (cellProfile D).2.rotate.zeta i.castSucc < ((w + 1 : ℕ) : ℤ) := by
    have hc' := hc
    unfold HasPhysicalSquareCutBefore at hc'
    rw [e] at hc'
    intro i
    have h := hc' i
    set P := (cellProfile D).2.rotate with hP
    have hr := rowPos_cast (profileBetaDiagram P) i
    have hcl := colPos_cast (profileBetaDiagram P) i
    change (rowPos (profileBetaDiagram P) i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hr
    change (colPos (profileBetaDiagram P) i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hcl
    rw [P.zeta_last, sub_zero] at hr hcl
    change rowPos (profileBetaDiagram P) i < w + 1 ↔ colPos (profileBetaDiagram P) i < w + 1 at h
    omega
  have hT : (cellProfile D).2.xi 0 = ((w + 1 + w' : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hD, hS]
  rw [e]
  change (lowerWeakCap (profileProperCap (cellProfile D).2.rotate) (w + 1)).detA = _
  rw [lowerRotate_detA_eq_restrict_upper _ (w + 1) w' hT hcut]
  unfold upperWeakCap
  exact (weak_cap_reflect_detA _ _ _).symm

/-- **The paired cap determinants of two coequal diagrams.**  For two connected diagrams with equal
cell functions and equal span `w + 1 + w'`, genuine cuts before `w + 1` in each and in its
half-turn, the product of the determinants of the mapped actual cap of the diagram and of its
half-turn is the same for both. -/
theorem ofCut_cap_product_eq {Y E : Diagram} (hY : IsConnectedSkew Y) (hE : IsConnectedSkew E)
    (hwhole : cellSchur Y = cellSchur E) {w w' : ℕ} (hYS : span Y = w + 1 + w')
    (hES : span E = w + 1 + w')
    (cY : HasPhysicalSquareCutBefore Y (w + 1)) (cE : HasPhysicalSquareCutBefore E (w + 1))
    (cYr : HasPhysicalSquareCutBefore (rotate Y) (w + 1))
    (cEr : HasPhysicalSquareCutBefore (rotate E) (w + 1)) :
    capRational ((((OneTailActualCap.ofCut Y w cY).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) *
      capRational ((((OneTailActualCap.ofCut (rotate Y) w cYr).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
    capRational ((((OneTailActualCap.ofCut E w cE).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) *
      capRational ((((OneTailActualCap.ofCut (rotate E) w cEr).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) := by
  rw [ofCut_capRational_eq_lowerWeakCap_detA cY, ofCut_capRational_eq_lowerWeakCap_detA cE,
    ofCut_rotate_capRational_eq_upperWeakCap_detA hY hYS cYr
      (fun i => by simpa only [hYS] using proper_cap_top' hY i),
    ofCut_rotate_capRational_eq_upperWeakCap_detA hE hES cEr
      (fun i => by simpa only [hES] using proper_cap_top' hE i)]
  exact (true_cap_pair_of_cuts hY hE hwhole (n := w) hYS hES cY cE cYr cEr).1

/-- **The multiplicities of a prime add over the paired caps of two coequal diagrams.**  If the
four mapped actual caps factor as `π^r * K'` with `π` prime to `K'`, the two multiplicity sums
agree. -/
theorem ofCut_cap_multiplicity_sum_eq {Y E : Diagram} (hY : IsConnectedSkew Y)
    (hE : IsConnectedSkew E) (hwhole : cellSchur Y = cellSchur E) {w w' : ℕ}
    (hYS : span Y = w + 1 + w') (hES : span E = w + 1 + w')
    (cY : HasPhysicalSquareCutBefore Y (w + 1)) (cE : HasPhysicalSquareCutBefore E (w + 1))
    (cYr : HasPhysicalSquareCutBefore (rotate Y) (w + 1))
    (cEr : HasPhysicalSquareCutBefore (rotate E) (w + 1))
    {π : Lambda} (hπ : Irreducible π) {r₁ r₂ s₁ s₂ : ℕ} {P₁' P₂' Q₁' Q₂' : Lambda}
    (h₁ : capRational ((((OneTailActualCap.ofCut Y w cY).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) = π ^ r₁ * P₁')
    (h₂ : capRational ((((OneTailActualCap.ofCut (rotate Y) w cYr).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) = π ^ r₂ * P₂')
    (h₃ : capRational ((((OneTailActualCap.ofCut E w cE).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) = π ^ s₁ * Q₁')
    (h₄ : capRational ((((OneTailActualCap.ofCut (rotate E) w cEr).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) = π ^ s₂ * Q₂')
    (n₁ : ¬ π ∣ P₁') (n₂ : ¬ π ∣ P₂') (n₃ : ¬ π ∣ Q₁') (n₄ : ¬ π ∣ Q₂') :
    r₁ + r₂ = s₁ + s₂ :=
  multiplicity_sum_eq hπ h₁ h₂ h₃ h₄ n₁ n₂ n₃ n₄
    (ofCut_cap_product_eq hY hE hwhole hYS hES cY cE cYr cEr)

end SkewRestorationBash
