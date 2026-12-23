/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedCalibration
import SkewRestorationBash.Exit.MateClearedLive
import SkewRestorationBash.OrdinaryOneTailPhysicalReference

/-!
# Transport of a balanced reading along a ring homomorphism of fields

A native balanced reading over `K` with raw matrix `H` maps to a balanced reading over `K'` with
raw matrix `H.map f` (or any `H'` equal to it) and pole `f χ`.  Every field of the reading is an
equation preserved by `f`, and the flag lists are unchanged.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing

variable {K K' : Type*} [Field K] [Field K'] {w : ℕ}

/-- The image of a weak board along a ring homomorphism. -/
def OrdinaryGapBoard.mapBy (f : K →+* K') {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K'} (hH : H.map f = H')
    (B : OrdinaryGapBoard H) : OrdinaryGapBoard H' where
  rows := B.rows
  cols := B.cols
  inverse := B.inverse.map f
  raw_mul_inverse := by
    have h := congrArg (fun M => M.map f) B.raw_mul_inverse
    simp only [Matrix.map_mul] at h
    rw [← hH]
    exact h.trans (Matrix.map_one _ (map_zero _) (map_one _))
  inverse_mul_raw := by
    have h := congrArg (fun M => M.map f) B.inverse_mul_raw
    simp only [Matrix.map_mul] at h
    rw [← hH]
    exact h.trans (Matrix.map_one _ (map_zero _) (map_one _))

theorem OrdinaryGapBoard.mapBy_physicalInverse (f : K →+* K')
    {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K'}
    (hH : H.map f = H') (B : OrdinaryGapBoard H) :
    (B.mapBy f hH).physicalInverse = B.physicalInverse.map f :=
  (embed_map_ring f (Function.Embedding.subtype (· ∈ B.rows))
    (Function.Embedding.subtype (· ∈ B.cols)) B.inverse).symm

theorem capSeriesGauge_map_val (f : K →+* K') (g : (PowerSeries K)ˣ) :
    (capSeriesGauge w (Units.map (PowerSeries.map f).toMonoidHom g) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) K') =
      (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) K).map f := by
  ext i j
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n (PowerSeries.map f (g : PowerSeries K)))
      (w + 1) i j = f (Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries K))
        (w + 1) i j)
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h, ite_eq_left h, PowerSeries.coeff_map]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem map_mulVec_fun (f : K →+* K') {m : Type*} [Fintype m]
    (M : Matrix m m K) (v : m → K) :
    (M.map f) *ᵥ (fun i => f (v i)) = fun i => f ((M *ᵥ v) i) :=
  funext fun i => (RingHom.map_mulVec f M v i).symm

theorem single_map (f : K →+* K') (i₀ : Fin (w + 1)) :
    (Pi.single i₀ (1 : K') : Fin (w + 1) → K') =
      fun i => f ((Pi.single i₀ (1 : K) : Fin (w + 1) → K) i) := by
  funext i
  by_cases h : i = i₀ <;> simp [Pi.single_apply, h]

/-- **A balanced reading maps along a ring homomorphism.** -/
noncomputable def OrdinaryBalancedReading.mapBy (f : K →+* K')
    {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K'}
    (hH : H.map f = H') {χ : K} (A : OrdinaryBalancedReading H χ) :
    OrdinaryBalancedReading H' (f χ) where
  proper := A.proper.mapBy f hH
  cap := A.cap.mapBy f hH
  live := A.live.mapBy f hH
  zero := A.zero.mapBy f hH
  s := A.s
  t := A.t
  omissions := ⟨A.omissions.cap_rows, A.omissions.cap_cols, A.omissions.zero_rows,
    A.omissions.zero_cols⟩
  proper_cols := A.proper_cols
  retained_rows := A.retained_rows
  gauge := Units.map (PowerSeries.map f).toMonoidHom A.gauge
  center := PowerSeries.map f A.center
  left := PowerSeries.map f A.left
  slope := PowerSeries.map f A.slope
  unit_gauge := by
    change PowerSeries.constantCoeff (PowerSeries.map f (A.gauge : PowerSeries K)) = 1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, A.unit_gauge, map_one]
  unit_center := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, A.unit_center, map_one]
  unit_left := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, A.unit_left, map_one]
  creation := by
    subst hH
    have hP := A.cap.mapBy_physicalInverse f rfl
    have h := congrArg (fun v : Fin (w + 1) → K => fun i => f (v i)) A.creation
    beta_reduce at h
    rw [capSeriesGauge_map_val f A.gauge, creationColumn, hP, single_map f 0,
      map_mulVec_fun, map_mulVec_fun]
    rw [h]
    funext i
    rw [creationColumn, Pi.add_apply, map_add]
    congr 1
    rw [RingHom.map_mulVec]
    congr 2
  terminal_col := by
    funext i
    have h := congrFun A.terminal_col i
    have hP := congrFun (congrFun (A.cap.mapBy_physicalInverse f hH) i) (Fin.last w)
    simp only [Matrix.map_apply] at hP
    change (A.cap.mapBy f hH).physicalInverse i (Fin.last w) = _
    rw [A.cap.mapBy_physicalInverse f hH, Matrix.map_apply]
    change f (A.cap.physicalInverse i (Fin.last w)) = _
    have h' : A.cap.physicalInverse i (Fin.last w) = coframeColumn w A.slope i := h
    rw [h']
    simp [coframeColumn, PowerSeries.coeff_map]
  residual_row := by
    subst hH
    funext j
    have h : (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (Fin.last w) j +
        (H * A.proper.physicalInverse) (Fin.last w) j = coframeRow w A.left j :=
      congrFun A.residual_row j
    have h' := congrArg f h
    have hone : f ((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (Fin.last w) j) =
        (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K') (Fin.last w) j := by
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    rw [map_add, hone] at h'
    change (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K') (Fin.last w) j +
        (H.map f * (A.proper.mapBy f rfl).physicalInverse) (Fin.last w) j = _
    rw [A.proper.mapBy_physicalInverse f rfl, ← Matrix.map_mul, Matrix.map_apply, h']
    simp [coframeRow, coframeColumn, PowerSeries.coeff_map]
  affine := by
    have h := congrArg (PowerSeries.map f) A.affine
    have e : ((Units.map (PowerSeries.map f).toMonoidHom A.gauge : (PowerSeries K')ˣ) :
        PowerSeries K') = PowerSeries.map f (A.gauge : PowerSeries K) := rfl
    rw [e]
    simpa only [map_add, map_mul, PowerSeries.map_C] using h
  connected_schur := by
    subst hH
    ext i k
    have h := congrArg f (congrFun (congrFun A.connected_schur i) k)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_sub, map_mul] at h
    have ht := congrFun (congrFun (mate_coframe_tensor_map f w A.center A.left) i) k
    simp only [Matrix.map_apply] at ht
    rw [A.live.mapBy_physicalInverse f rfl, A.proper.mapBy_physicalInverse f rfl]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.map_apply]
    rw [← ht]
    exact h
  raw_lower := by
    intro i j hij
    rw [← hH, Matrix.map_apply, A.raw_lower hij, map_zero]
  nonspanning := A.nonspanning

section Physical

open SkewAreaInduction (PhysicalCoframeField)
open SkewCoframeRigidity.Coframe (CohField)

/-- **The physical-letter reading of an actual cap.**  The native reading of
`ordinaryOneTailReadingOfNativeBorder`, over the coherent field with the physical raw matrix and the
pole `X - α` evaluated by the positive raw embedding. -/
noncomputable def oneTailReadingPhys {D : Diagram}
    (A : OneTailActualCap D w) (c : HasPhysicalSquareCutBefore D (w + 1))
    (α : markedCapLowerField w)
    (pr V Z : OrdinaryGapBoard (rawBeforePole w)) (s t : Fin (w + 1))
    (hflags : A.physicalBoard.IsLiteralOrdinaryCap V Z s t)
    (hcols : pr.cols = A.physicalBoard.cols)
    (hrows : ∀ i ∈ A.physicalBoard.rows, i ≠ Fin.last w → i ∈ pr.rows)
    (L : PowerSeries PhysicalCoframeField) (hL : PowerSeries.constantCoeff L = 1)
    (hres : (fun j => (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) (Fin.last w) j +
      (rawBeforePole w * pr.physicalInverse) (Fin.last w) j) = coframeRow w L)
    (hborder : ordinaryBalancedRaw w α • V.physicalInverse =
      ordinaryBalancedRaw w α • pr.physicalInverse -
        coframeTensor w (ordinaryMappedCapCenter D w α) L)
    (hzero : 0 ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut) :
    OrdinaryBalancedReading (physicalRawMatrix (w + 1))
      (positiveRawEmbedding (ordinaryBalancedRaw w α)) :=
  (ordinaryOneTailReadingOfNativeBorder A c α pr V Z s t hflags hcols hrows L hL hres hborder
    hzero).mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)

end Physical

end SkewRestorationBash
