/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonPairedTrace.lean (cited tensor)
import SkewRestorationTensor.RibbonBlockBridge

/-!
# The paired polarized trace on an empty-overlap ribbon mate

The observable in each reading of `lem:ribbon` is twice the shifted derivative trace minus the
traces of the two local low derivatives. Paired derivative equality transfers the sum of the
observables from the stationary source to its mate.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries
open scoped Matrix

private structure RibbonBands {n : ℕ} (P : Profile n) (p M : ℕ) : Prop where
  span_eq : Prof.span P = M * p
  cuts : ∀ k, k < M →
    heightB P.cells (k * p) = 1 ∧ heightB P.cells ((k + 1) * p - 1) = 1

private theorem ribbon_bands_of_mate {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    RibbonBands (cellProfile H).2 p (span χ.D) ∧
      RibbonBands (cellProfile H).2.rotate p (span χ.D) := by
  let P := (cellProfile H).2
  have hspan : Prof.span P = span χ.D * p := by
    rw [diagram_profile_operator_span H hH, ← span_eq_of_cellSchur_eq hF hH hS,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw, add_zero]
  refine ⟨⟨hspan, ribbon_mate_profile_band_cuts hF hH hS hχ hch hp hw ribbon⟩,
    ⟨(operator_span_rotate P).trans hspan, ?_⟩⟩
  intro k hk
  have h := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon k hk
  rw [hw, add_zero] at h
  have hr := isConnectedSkew_rotate hH
  have h₁ := (diagram_profile_height (rotate H) hr (k * p)).trans h.1.2
  have h₂ := (diagram_profile_height (rotate H) hr ((k + 1) * p - 1)).trans h.2.2
  rw [cellProfile_rotate hH] at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem private_end {p : ℕ} (hp : 0 < p) (k : ℕ) :
    k * p + 1 + (p - 1) = (k + 1) * p := by
  rw [Nat.add_mul, one_mul]
  omega

private theorem RibbonBands.window_fit {n p M k : ℕ} {P : Profile n}
    (bands : RibbonBands P p M) (hp : 0 < p) (hk : k < M) :
    k * p + 1 + (p - 1) ≤ Prof.span P := by
  rw [private_end hp, bands.span_eq]
  exact Nat.mul_le_mul_right p (by omega)

private theorem RibbonBands.window_cuts {n p M k : ℕ} {P : Profile n}
    (bands : RibbonBands P p M) (hp : 0 < p) (hk : k < M) :
    heightB P.cells (k * p + 1 - 1) = 1 ∧
      heightB P.cells (k * p + 1 + (p - 1) - 1) = 1 := by
  rw [Nat.add_sub_cancel, private_end hp]
  exact bands.cuts k hk

private theorem shift_band_start (p i d : ℕ) : i * p + 1 + d * p = (i + d) * p + 1 := by
  rw [Nat.add_mul]
  omega

private theorem RibbonBands.edge {n p M i d : ℕ} {P : Profile n}
    (bands : RibbonBands P p M) (hp : 2 ≤ p) (hd : 0 < d) (hid : i + d < M)
    (u : LambdaField⟦X⟧) :
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let Z := Zmat Q u (d * p) (p - 1)
    let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
    blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) =
      finiteEdge (actualPrivateBlock P p i) (actualPrivateBlock P p (i + d))
        (Tmat u (p - 1)) Z := by
  have hfit : i * p + 1 + d * p + (p - 1) ≤ Prof.span P + 1 := by
    rw [shift_band_start]
    exact (bands.window_fit (by omega) hid).trans (by omega)
  have hc : heightB P.cells (d * p - 1) = 1 := by
    have he := (bands.cuts (d - 1) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at he
  have h := proper_edge_motion P u (Nat.mul_pos hd (by omega)) (by omega : 0 < p - 1)
    hfit hc (Or.inr (bands.window_cuts (by omega) (by omega : i < M)).1)
    (fun _ ↦ by rw [shift_band_start]; exact (bands.window_cuts (by omega) hid).2)
  dsimp only at h ⊢
  simpa only [finiteEdge, actualPrivateBlock, ← shift_band_start p i d] using h

private noncomputable def readTrace {n ℓ : ℕ} (R : Profile n) (D : DerOn LambdaField)
    (T : Matrix (Fin ℓ) (Fin ℓ) LambdaField) (a b : ℕ) : LambdaField :=
  Matrix.trace (T * blk (matD D (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries)) a b ℓ)

private theorem paired_read_trace_eq {n n' ℓ : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (D : DerOn LambdaField)
    (T : Matrix (Fin ℓ) (Fin ℓ) LambdaField) (a b : ℕ) :
    readTrace P D T a b + readTrace P.rotate D T a b =
      readTrace Q D T a b + readTrace Q.rotate D T a b := by
  have h := paired_proper_derivative_blocks_eq P Q hs D a b ℓ
  have he := congrArg (fun X : Matrix (Fin ℓ) (Fin ℓ) LambdaField ↦ Matrix.trace (T * X)) h
  simpa only [Matrix.mul_add, Matrix.trace_add, readTrace] using he

private theorem ribbon_Tmat {p : ℕ} (hp : 2 ≤ p) (v : ℕ) :
    Tmat ((X : LambdaField⟦X⟧) ^ v) (p - 1) = finiteMonomialShift (K := LambdaField) (p - 1) v := by
  have h := Tmat_monomial (K := LambdaField) (p - 2) v
  rwa [show p - 2 + 1 = p - 1 by omega] at h

private theorem ribbon_polarized_as_traces {n p M i d v : ℕ} {R : Profile n}
    (bands : RibbonBands R p M) (hp : 2 ≤ p) (hid : i + d < M) :
    let m := Prof.span R
    let u := (X : LambdaField⟦X⟧) ^ v
    let T := finiteMonomialShift (K := LambdaField) (p - 1) v
    let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
    let a := i * p + 1
    let b := (i + d) * p + 1
    ribbonPolarizedTrace R p i d v =
      2 * readTrace R (properDirection m f) T (a + d * p) a -
        readTrace R (properDirection m u) T a a - readTrace R (properDirection m u) T b b := by
  let m := Prof.span R
  let Q := projOp m (Prof.properPaddedInverse R) jtSeries
  let u := (X : LambdaField⟦X⟧) ^ v
  let T := finiteMonomialShift (K := LambdaField) (p - 1) v
  let Z := Zmat Q u (d * p) (p - 1)
  have hlen : p - 2 + 1 = p - 1 := by omega
  have hT : Tmat u (p - 1) = T := ribbon_Tmat hp v
  have hc : Commute (Tmat u (p - 1)) Z := by
    have he := edge_input_response_commute Q u (d * p) (p - 2)
    rw [hlen] at he
    exact he
  have self (k : ℕ) (hk : k < M) :
      readTrace R (properDirection m u) T (k * p + 1) (k * p + 1) =
        Matrix.trace
          (T * finiteEdge (actualPrivateBlock R p k) (actualPrivateBlock R p k) T Z) := by
    have cuts := bands.window_cuts (by omega) hk
    have h := proper_block_self_trace R v (by omega : 0 < k * p + 1)
      (by omega : 0 < p - 1) (bands.window_fit (by omega) hk) cuts.1 cuts.2 Z hc
    change readTrace R (properDirection m u) (Tmat u (p - 1)) (k * p + 1) (k * p + 1) =
      Matrix.trace (Tmat u (p - 1) * finiteEdge (actualPrivateBlock R p k)
        (actualPrivateBlock R p k) (Tmat u (p - 1)) Z) at h
    rwa [hT] at h
  change Matrix.trace (T * ((2 : LambdaField) •
      blk (matD (properDirection m (X ^ (d * p) * u)) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
      finiteEdge (actualPrivateBlock R p i) (actualPrivateBlock R p i) T Z -
      finiteEdge (actualPrivateBlock R p (i + d)) (actualPrivateBlock R p (i + d)) T Z)) = _
  simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [← self i (by omega), ← self (i + d) hid]
  rfl

private theorem stationary_ribbon_polarized_zero {n p M i d v : ℕ} {R : Profile n}
    (bands : RibbonBands R p M) (hp : 2 ≤ p) (hd : 0 < d) (hid : i + d < M)
    (stationary : actualPrivateBlock R p i = actualPrivateBlock R p (i + d)) :
    ribbonPolarizedTrace R p i d v = 0 := by
  let m := Prof.span R
  let Q := projOp m (Prof.properPaddedInverse R) jtSeries
  let u := (X : LambdaField⟦X⟧) ^ v
  let T := finiteMonomialShift (K := LambdaField) (p - 1) v
  let Z := Zmat Q u (d * p) (p - 1)
  have hT : Tmat u (p - 1) = T := ribbon_Tmat hp v
  have hedge := bands.edge hp hd hid u
  dsimp only at hedge
  rw [hT] at hedge
  change blk (matD (properDirection m (X ^ (d * p) * u)) Q) (i * p + 1 + d * p) (i * p + 1)
      (p - 1) = finiteEdge (actualPrivateBlock R p i) (actualPrivateBlock R p (i + d)) T Z at hedge
  change Matrix.trace (T * ((2 : LambdaField) •
      blk (matD (properDirection m (X ^ (d * p) * u)) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
      finiteEdge (actualPrivateBlock R p i) (actualPrivateBlock R p i) T Z -
      finiteEdge (actualPrivateBlock R p (i + d)) (actualPrivateBlock R p (i + d)) T Z)) = 0
  rw [hedge, stationary]
  simp only [two_smul, add_sub_cancel_right, sub_self, Matrix.mul_zero, Matrix.trace_zero]

/-- The two mate readings have zero total polarized trace on every fitting private edge.
No stationarity of the mate's blocks is assumed. -/
theorem ribbon_mate_polarized_pair_zero {F H : Diagram} {χ : Chart} {p i d v : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hd : 0 < d) (hid : i + d < span χ.D) :
    ribbonPolarizedTrace (cellProfile H).2 p i d v +
      ribbonPolarizedTrace (cellProfile H).2.rotate p i d v = 0 := by
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  let M := span χ.D
  let m := M * p
  let u := (X : LambdaField⟦X⟧) ^ v
  let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
  let Dedge := properDirection m f
  let Dself := properDirection m u
  let T := finiteMonomialShift (K := LambdaField) (p - 1) v
  let a := i * p + 1
  let b := (i + d) * p + 1
  have hp2 := (chart_numerics hp.symm hχ).2.1
  have hs : P.schur = Q.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  obtain ⟨bp, bp'⟩ := ribbon_bands_of_mate hF hF rfl hχ hch hp hw ribbon
  obtain ⟨bq, bq'⟩ := ribbon_bands_of_mate hF hH hS hχ hch hp hw ribbon
  have hed := paired_read_trace_eq P Q hs Dedge T (a + d * p) a
  have hB := paired_read_trace_eq P Q hs Dself T a a
  have hC := paired_read_trace_eq P Q hs Dself T b b
  have rew {n : ℕ} {R : Profile n} (bands : RibbonBands R p M) :
      ribbonPolarizedTrace R p i d v =
        2 * readTrace R Dedge T (a + d * p) a - readTrace R Dself T a a -
          readTrace R Dself T b b := by
    have he := ribbon_polarized_as_traces (v := v) bands hp2 hid
    dsimp only at he
    rw [bands.span_eq] at he
    exact he
  change ribbonPolarizedTrace Q p i d v + ribbonPolarizedTrace Q.rotate p i d v = 0
  have hpair : ribbonPolarizedTrace P p i d v + ribbonPolarizedTrace P.rotate p i d v =
      ribbonPolarizedTrace Q p i d v + ribbonPolarizedTrace Q.rotate p i d v := by
    rw [rew bp, rew bp', rew bq, rew bq']
    linear_combination 2 * hed - hB - hC
  have hstat := ribbon_source_private_blocks hF hχ hch hp hw ribbon
  have hstat' := ribbon_source_turned_private_blocks hF hχ hch hp hw ribbon
  rw [cellProfile_rotate hF] at hstat'
  have hzero := stationary_ribbon_polarized_zero (v := v) bp hp2 hd hid
    ((hstat i (by omega)).trans (hstat (i + d) hid).symm)
  have hzero' := stationary_ribbon_polarized_zero (v := v) bp' hp2 hd hid
    ((hstat' i (by omega)).trans (hstat' (i + d) hid).symm)
  rw [← hpair, hzero, hzero', add_zero]

end SkewRestorationTensor
