/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveCapQmem
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkDecomp
import SkewRestorationBash.OrdinaryOneTailCalibration
import SkewRestorationBash.OrdinarySeatGeometry
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkEmbed
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# Shape, creation column and gauge of a live window

The window gauge of `ordinary_no_tail_gauge_lower` has the coefficients of the cap gauge series
`liveCapGaugeResidue` of the cap read off the same mate.
-/

open scoped Matrix
open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The coefficients of the lower window gauge are those of the cap gauge residue. -/
theorem noTailLowerGauge_eq_capGaugeResidue {w : ℕ} (D : Diagram) (A : OneTailActualCap D w)
    (α : markedCapLowerField w) (k : ℕ) (hk : k < w + 1) :
    noTailLowerGauge D w α k =
      PowerSeries.coeff k (liveCapGaugeResidue α A.lowerInverse A.no_zero :
        PowerSeries (markedCapLowerField w)) :=
  (ordinary_one_tail_cap_gauge_residue_eq_center A α ⟨k, hk⟩).symm

/-- The Toeplitz matrices of the two gauge sequences agree on the window. -/
theorem toeplitz_noTailLowerGauge_eq_capGaugeResidue {w : ℕ} (D : Diagram)
    (A : OneTailActualCap D w) (α : markedCapLowerField w) :
    Shields.toeplitzLower (noTailLowerGauge D w α) (w + 1) =
      Shields.toeplitzLower (fun k => PowerSeries.coeff k
        (liveCapGaugeResidue α A.lowerInverse A.no_zero :
          PowerSeries (markedCapLowerField w))) (w + 1) := by
  ext i j
  simp only [Shields.toeplitzLower_apply]
  split_ifs with h
  · exact_mod_cast noTailLowerGauge_eq_capGaugeResidue D A α (i.val - j.val)
      (by have := i.isLt; omega)
  · rfl

section Creation

variable {s : Type*} [Fintype s] [DecidableEq s] {w : ℕ}

/-- The pushforward of the pole column to the window coordinates is the creation column of the
embedded minor inverse: at each retained column flag it is minus the minor inverse applied to
the border column, at the deleted column flag it is one. -/
theorem pole_column_eq_creation (rows cols : s ↪ Fin (w + 1)) (top bot : s)
    (hbot : cols bot = 0) (N : Matrix {j // j ≠ bot} {i // i ≠ top} SkewCoframeRigidity.Coframe.CohField)
    (a : Fin (w + 1)) :
    (∑ j, if cols j = a then poleCol top bot
        ((physicalRawMatrix (w + 1)).submatrix rows cols) N j else 0) =
      creationColumn (embeddedNegativeInverse (rowsWithout rows top) (colsWithout cols bot) N)
        (physicalRawMatrix (w + 1)) (Pi.single 0 1) a := by
  classical
  set H := physicalRawMatrix (w + 1) with hH
  have hv : ∀ b, (H *ᵥ (Pi.single 0 1 : Fin (w + 1) → SkewCoframeRigidity.Coframe.CohField)) b =
      H b 0 := fun b => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hP : (embeddedNegativeInverse (rowsWithout rows top) (colsWithout cols bot) N *ᵥ
      (H *ᵥ (Pi.single 0 1 : Fin (w + 1) → SkewCoframeRigidity.Coframe.CohField))) a =
      -∑ j' : {j // j ≠ bot}, if cols j'.1 = a then
        ∑ i' : {i // i ≠ top}, N j' i' * H (rows i'.1) 0 else 0 := by
    rw [show H *ᵥ (Pi.single 0 1 : Fin (w + 1) → SkewCoframeRigidity.Coframe.CohField) =
      fun b => H b 0 from funext hv]
    simp only [Matrix.mulVec, dotProduct]
    simp only [embed_apply, neg_mul, Finset.sum_neg_distrib]
    congr 1
    have hb : ∀ b, (∑ j' : {j // j ≠ bot}, ∑ i' : {i // i ≠ top},
        if colsWithout cols bot j' = a then (if rowsWithout rows top i' = b then N j' i' else 0)
          else 0) * H b 0 =
        ∑ j' : {j // j ≠ bot}, ∑ i' : {i // i ≠ top},
        if colsWithout cols bot j' = a then
          (if rowsWithout rows top i' = b then N j' i' * H b 0 else 0) else 0 := by
      intro b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i' _ => ?_
      split_ifs <;> simp
    simp only [hb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hj : colsWithout cols bot j' = a
    · have hj' : cols j'.1 = a := hj
      simp only [hj, hj', if_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      simp
      exact Or.inl rfl
    · have hj' : ¬ cols j'.1 = a := hj
      simp [hj, hj']
  rw [Fintype.sum_eq_add_sum_subtype_ne _ bot]
  simp only [creationColumn, Pi.add_apply, hP, poleCol, dif_neg (not_not.mpr rfl)]
  have e1 : (if cols bot = a then (1 : SkewCoframeRigidity.Coframe.CohField) else 0) =
      (Pi.single 0 1 : Fin (w + 1) → SkewCoframeRigidity.Coframe.CohField) a := by
    rw [hbot, Pi.single_apply]
    by_cases h : a = 0
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [e1]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : cols ↑i = a
  · simp [hi, dif_pos i.2, Matrix.submatrix_apply, hbot]
  · simp [hi]

/-- A square cut of the window flags separates the corner: the corner entry of the embedded
inverse vanishes. -/
theorem corner_zero_of_square_cut (r c : s ↪ Fin (w + 1))
    (V : Matrix s s SkewCoframeRigidity.Coframe.CohField)
    (hVA : V * (physicalRawMatrix (w + 1)).submatrix r c = 1) (L : ℕ) (hL0 : 0 < L)
    (hLw : L ≤ w) (hcut : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) L) :
    embeddedNegativeInverse r c V 0 (Fin.last w) = 0 := by
  classical
  let e := Fintype.equivFin s
  let r' : Fin (Fintype.card s) ↪ Fin (w + 1) := e.symm.toEmbedding.trans r
  let c' : Fin (Fintype.card s) ↪ Fin (w + 1) := e.symm.toEmbedding.trans c
  let V' : Matrix (Fin (Fintype.card s)) (Fin (Fintype.card s))
    SkewCoframeRigidity.Coframe.CohField := V.submatrix e.symm e.symm
  have hVA' : V' * (physicalRawMatrix (w + 1)).submatrix r' c' = 1 := by
    have h := congrArg (fun M : Matrix s s SkewCoframeRigidity.Coframe.CohField =>
      M.submatrix e.symm e.symm) hVA
    rw [← Matrix.submatrix_mul_equiv V _ e.symm e.symm e.symm, Matrix.submatrix_one_equiv] at h
    simpa [V', r', c', Matrix.submatrix_submatrix] using h
  have hcut' : HasSquareCutBefore (fun i => (r' i).val) (fun i => (c' i).val) L := fun i =>
    hcut (e.symm i)
  have hseat := ordinary_raw_cut_of_square_flags r' c' V' hVA' L hcut'
  have heq : embeddedNegativeInverse r' c' V' = embeddedNegativeInverse r c V := by
    ext a b
    rw [embed_apply, embed_apply]
    congr 1
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp e.symm]
    rfl
  rw [← heq]
  exact hseat 0 (Fin.last w) hL0 hLw

/-- A live corner forbids every interior square cut of the window flags. -/
theorem no_square_cut_of_live_corner (r c : s ↪ Fin (w + 1))
    (V : Matrix s s SkewCoframeRigidity.Coframe.CohField)
    (hVA : V * (physicalRawMatrix (w + 1)).submatrix r c = 1) (top bot : s)
    (hbot : c bot = 0) (htop : r top = Fin.last w) (hcorner : V bot top ≠ 0) (L : ℕ)
    (hL0 : 0 < L) (hLw : L ≤ w) :
    ¬ HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) L := by
  intro hcut
  have h0 := corner_zero_of_square_cut r c V hVA L hL0 hLw hcut
  have h1 := embed_apply_flags r c V bot top
  rw [hbot, htop] at h1
  rw [h0] at h1
  exact hcorner (neg_eq_zero.mp h1.symm)

end Creation

end SkewRestorationBash
