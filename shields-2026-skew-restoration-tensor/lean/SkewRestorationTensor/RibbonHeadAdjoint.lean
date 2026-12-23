/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ClosedPath.lean (private `gram_det_unit`)
import SkewRestorationClock.Operators.HeadBorder
import SkewRestorationTensor.RibbonPairedEdge

/-!
# Reflection of the actual heads of a ribbon mate

Formalizes the reflection `B_{M-i}^- = (B_i^+)^*` of `sec:paths` on the actual heads of a ribbon
mate at every overlap width.  An internal head cut on both outer sides is the product of the padded
inverse block between two lower triangular Toeplitz gauges (`proper_cut_window_gauge`); the padded
inverse of the half-turn profile is the antidiagonal transpose of the original; and the two
readings' gauges are related through the weight `ω = V U'` (`headWeight`), which is the weight of
the pairing `ρ` of `ClosedPath`.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  Matrix

/-! ### Toeplitz blocks of power series -/

/-- The lower triangular Toeplitz block of a power series on a window of width `w + 1`. -/
noncomputable def toep {K : Type*} [CommRing K] (w : ℕ) (f : K⟦X⟧) : ClosedPath.Block K w :=
  ClosedPath.multiplication (fun k : Fin (w + 1) => coeff k f)

/-- The block of a multiplication matrix on the first window is the Toeplitz block. -/
theorem blk_mulMat_toep {K : Type*} [Field K] {m a w : ℕ} (g : K⟦X⟧) (h : a + (w + 1) ≤ m + 1) :
    blk (mulMat m g) a a (w + 1) = toep w g := by
  have := blk_mulMat_shift (s := 0) (a := a) (ℓ := w + 1) (m := m) g (by intro n hn; omega)
    (by omega)
  simp only [Nat.add_zero] at this
  rw [this]
  ext i j
  simp only [toep, ClosedPath.multiplication, Matrix.of_apply]
  by_cases hij : (j : ℕ) ≤ i
  · rw [if_pos hij, if_pos (Fin.le_def.mpr hij)]
  · rw [if_neg hij, if_neg (by rw [Fin.le_def]; exact hij)]

/-- Toeplitz blocks multiply as the series do. -/
theorem toep_mul {K : Type*} [Field K] (w : ℕ) (f g : K⟦X⟧) :
    toep w (f * g) = toep w f * toep w g := by
  rw [← blk_mulMat_toep (m := w) (a := 0) (f * g) (by omega), mulMat_mul,
    ← blk_mulMat_toep (m := w) (a := 0) f (by omega),
    ← blk_mulMat_toep (m := w) (a := 0) g (by omega)]
  apply block_mul (mulMat w f) (mulMat w g) 0 0 0 (w + 1) (by omega)
  intro i j k hk
  have hk' : w + 1 ≤ k := by omega
  rw [ext_of_ge_right (mulMat w f) hk', zero_mul]

/-! ### The adjoint of a gauged block -/

/-- The Gram matrix of the weight of `ω` is the row reversal of the Toeplitz block of `ω`. -/
theorem gram_eq_rev_toep {K : Type*} [CommRing K] (w : ℕ) (ω : K⟦X⟧) :
    ClosedPath.gram (fun k : Fin (w + 1) => coeff (w - (k : ℕ)) ω) =
      (toep w ω).submatrix Fin.revPerm id := by
  ext i j
  simp only [ClosedPath.gram, toep, ClosedPath.multiplication, Matrix.submatrix_apply,
    Fin.revPerm_apply, id_eq, Fin.val_rev, Fin.le_def]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : (i : ℕ) + j < w + 1
  · rw [dif_pos h, if_pos (by omega)]
    congr 2
    omega
  · rw [dif_neg h, if_neg (by omega)]

/-- The transpose of a Toeplitz block is its conjugate by the reversal. -/
theorem toep_transpose {K : Type*} [CommRing K] (w : ℕ) (f : K⟦X⟧) :
    (toep w f)ᵀ = (toep w f).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  simp only [Matrix.transpose_apply, toep, ClosedPath.multiplication, Matrix.submatrix_apply,
    Fin.revPerm_apply, Fin.val_rev, Fin.le_def]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : (i : ℕ) ≤ j
  · rw [if_pos h, if_pos (by omega)]
    congr 2
    omega
  · rw [if_neg h, if_neg (by omega)]

/-- The Gram matrix of a weight with unit last entry is invertible. -/
theorem gram_isUnit_det {K : Type*} [Field K] {w : ℕ} {weight : ClosedPath.Coeff K w}
    (hw : weight (Fin.last w) = 1) : IsUnit (ClosedPath.gram weight).det := by
  let T := (ClosedPath.gram weight).submatrix (Fin.revPerm : Equiv.Perm (Fin (w + 1))) id
  have htri : T.IsLowerTriangular := by
    intro i j hij
    have h : ¬ i.rev.val + j.val < w + 1 := by
      have hi := i.isLt
      have hij' : i.val < j.val := hij
      simp only [Fin.val_rev]
      omega
    simp only [T, submatrix_apply, Fin.revPerm_apply, id_eq, ClosedPath.gram, dite_eq_right h]
  have hdiag (i : Fin (w + 1)) : T i i = 1 := by
    have hi : i.rev.val + i.val = w := by simp only [Fin.val_rev]; omega
    have h : i.rev.val + i.val < w + 1 := by omega
    have he : (⟨i.rev.val + i.val, h⟩ : Fin (w + 1)) = Fin.last w := Fin.ext hi
    simp only [T, submatrix_apply, Fin.revPerm_apply, id_eq, ClosedPath.gram, dite_eq_left h,
      he, hw]
  have hT : T.det = 1 := by rw [Matrix.det_of_isLowerTriangular T htri]; simp [hdiag]
  rw [show T.det = _ from Matrix.det_permute Fin.revPerm (ClosedPath.gram weight)] at hT
  exact IsUnit.of_mul_eq_one _ ((mul_comm ..).trans hT)

/-- The adjoint of a block gauged by two Toeplitz factors is the antidiagonal transpose of the
core between the reflected gauges, when the weight is the reversed coefficient list of `ω` and the
four gauges satisfy `ω a' = b`, `a ω = b'`. -/
theorem adjoint_gauge_reflect {K : Type*} [Field K] (w : ℕ) (a b a' b' ω : K⟦X⟧)
    (hω : constantCoeff ω = 1) (Λ : ClosedPath.Block K w)
    (h1 : toep w ω * toep w a' = toep w b) (h2 : toep w a * toep w ω = toep w b') :
    ClosedPath.adjoint (fun k : Fin (w + 1) => coeff (w - (k : ℕ)) ω)
        (toep w a * Λ * toep w b) =
      toep w a' * antiT Λ * toep w b' := by
  have hw : (fun k : Fin (w + 1) => coeff (w - (k : ℕ)) ω) (Fin.last w) = 1 := by
    simp [hω]
  have key : ClosedPath.gram (fun k : Fin (w + 1) => coeff (w - (k : ℕ)) ω) *
      (toep w a' * antiT Λ * toep w b') = (toep w a * Λ * toep w b)ᵀ *
      ClosedPath.gram (fun k : Fin (w + 1) => coeff (w - (k : ℕ)) ω) := by
    rw [gram_eq_rev_toep]
    have hR (Y Z : ClosedPath.Block K w) :
        Y.submatrix Fin.revPerm Fin.revPerm * Z.submatrix Fin.revPerm id =
          (Y * Z).submatrix Fin.revPerm id :=
      Matrix.submatrix_mul_equiv Y Z Fin.revPerm Fin.revPerm id
    have hL (Y Z : ClosedPath.Block K w) :
        Y.submatrix Fin.revPerm id * Z = (Y * Z).submatrix Fin.revPerm id := by
      ext i j
      simp [Matrix.mul_apply]
    have hRR (Y Z : ClosedPath.Block K w) :
        Y.submatrix Fin.revPerm Fin.revPerm * Z.submatrix Fin.revPerm Fin.revPerm =
          (Y * Z).submatrix Fin.revPerm Fin.revPerm :=
      Matrix.submatrix_mul_equiv Y Z Fin.revPerm Fin.revPerm Fin.revPerm
    have hΛ : Λᵀ = (antiT Λ).submatrix Fin.revPerm Fin.revPerm := by
      ext i j
      simp [antiT, Fin.rev_rev]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, toep_transpose, toep_transpose, hΛ, hL,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR, hRR, hR]
    congr 1
    rw [h1, ← h2]
    simp only [Matrix.mul_assoc]
  rw [ClosedPath.adjoint, ← key, Matrix.nonsing_inv_mul_cancel_left _ _ (gram_isUnit_det hw)]

/-! ### The gauge factorization of an isolated head -/

/-- The padded inverse has no entry crossing a cut from the upper triangle. -/
theorem ext_inverse_crossing {n k : ℕ} (P : Profile n) (hk : k < Prof.span P)
    (hcut : heightB P.cells k = 1) {l c : ℕ} (hl : l ≤ k) (hc : k < c) :
    ext (Prof.properPaddedInverse P) l c = 0 := by
  by_cases h : c < Prof.span P + 1
  · rw [ext_fin _ ⟨l, by omega⟩ ⟨c, h⟩]
    exact proper_inverse_crossing P hk hcut _ _ hl hc
  · exact ext_of_ge_right _ (by omega) l

/-- A head window of width `w + 1` cut on both outer sides is its padded-inverse block between
the two lower triangular Toeplitz gauges of the projection. -/
theorem proper_cut_window_gauge {n a w : ℕ} (P : Profile n) (ha : 0 < a)
    (hb : a + w < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells (a + w) = 1) :
    let m := Prof.span P
    let L := Prof.properPaddedInverse P
    blk (projOp m L jtSeries) a a (w + 1) =
      toep w (unitU m L jtSeries)⁻¹ * blk L a a (w + 1) * toep w (valueV m L jtSeries) := by
  intro m L
  rw [projOp_eq]
  have hc : a + (w + 1) ≤ m + 1 := by omega
  have step1 := block_mul (mulMat m (unitU m L jtSeries)⁻¹ * L) (mulMat m (valueV m L jtSeries))
    a a a (w + 1) hc (by
      intro i j k hk
      have hi := i.isLt
      rcases hk with hk | hk
      · rw [ext_mulMat (valueV m L jtSeries) k (a + j), if_neg (by omega), mul_zero]
      · rw [ext_mul, Finset.sum_eq_zero, zero_mul]
        intro l _
        by_cases hl : l ≤ a + i
        · rw [ext_inverse_crossing P (k := a + w) hb hright (by omega) (by omega), mul_zero]
        · rw [ext_mulMat, if_neg (by omega), zero_mul])
  have step2 := block_mul (mulMat m (unitU m L jtSeries)⁻¹) L a a a (w + 1) hc (by
      intro i j k hk
      have hi := i.isLt
      rcases hk with hk | hk
      · rw [ext_inverse_crossing P (k := a - 1) (by omega) hleft (by omega) (by omega), mul_zero]
      · rw [ext_mulMat, if_neg (by omega), zero_mul])
  rw [step1, step2, blk_mulMat_toep _ hc, blk_mulMat_toep _ hc]

/-- A cast of the matrix size does not change a block. -/
theorem blk_cast {K : Type*} [Field K] {u v : ℕ} (e : u = v)
    (X : Matrix (Fin (u + 1)) (Fin (u + 1)) K) (a b ℓ : ℕ) :
    blk (e ▸ X) a b ℓ = blk X a b ℓ := by
  subst e
  rfl

/-- The padded-inverse window of the half-turn profile at the reflected position is the
antidiagonal transpose of the window of the original profile. -/
theorem proper_window_inverse_reflect {n a w : ℕ} (P : Profile n)
    (h : a + (w + 1) ≤ Prof.span P + 1) :
    blk (Prof.properPaddedInverse P.rotate) (Prof.span P - w - a) (Prof.span P - w - a) (w + 1) =
      antiT (blk (Prof.properPaddedInverse P) a a (w + 1)) := by
  have hm : Prof.span P.rotate = Prof.span P := operator_span_rotate P
  have h1 := blk_antiT (Prof.properPaddedInverse P) (a := a) (a' := Prof.span P - w - a)
    (ℓ := w + 1) (by omega)
  rw [← blk_cast hm (Prof.properPaddedInverse P.rotate), proper_padded_inverse_rotate P]
  exact h1

/-- The weight of the pairing on a head window: the reversed coefficient list of `V U'`, the
product of the value series of the forward reading and the unit series of the half-turn reading. -/
noncomputable def headWeight {n : ℕ} (P : Profile n) (w : ℕ) : ClosedPath.Coeff LambdaField w :=
  fun k => coeff (w - (k : ℕ))
    (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
      unitU (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries)

/-- The gauge series of both readings satisfy the relations that make reflection an adjoint. -/
theorem head_gauge_relations {n : ℕ} (P : Profile n) (w : ℕ) :
    let m := Prof.span P
    let L := Prof.properPaddedInverse P
    let m' := Prof.span P.rotate
    let L' := Prof.properPaddedInverse P.rotate
    let ω := valueV m L jtSeries * unitU m' L' jtSeries
    constantCoeff ω = 1 ∧
    toep w ω * toep w (unitU m' L' jtSeries)⁻¹ = toep w (valueV m L jtSeries) ∧
    toep w (unitU m L jtSeries)⁻¹ * toep w ω = toep w (valueV m' L' jtSeries) := by
  intro m L m' L' ω
  have hU : constantCoeff (unitU m L jtSeries) = 1 := constantCoeff_unitU _ _
    ((Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0
      (Prof.properPadded_zero_notMem P))
  have hU' : constantCoeff (unitU m' L' jtSeries) = 1 := constantCoeff_unitU _ _
    ((Prof.isPaddedInverse_properPaddedInverse P.rotate).row_eq_zero 0
      (Prof.properPadded_zero_notMem P.rotate))
  have hV : constantCoeff (valueV m L jtSeries) = 1 := by
    change constantCoeff (jtSeries * unitU m L jtSeries) = 1
    rw [map_mul, hU, constantCoeff_jtSeries, one_mul]
  refine ⟨by simp only [ω, map_mul, hV, hU', one_mul], ?_, ?_⟩
  · rw [← toep_mul]
    congr 1
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [hU']; exact one_ne_zero), mul_one]
  · rw [← toep_mul]
    congr 1
    change (unitU m L jtSeries)⁻¹ * (jtSeries * unitU m L jtSeries * unitU m' L' jtSeries) =
      jtSeries * unitU m' L' jtSeries
    calc (unitU m L jtSeries)⁻¹ * (jtSeries * unitU m L jtSeries * unitU m' L' jtSeries)
        = ((unitU m L jtSeries)⁻¹ * unitU m L jtSeries) * jtSeries * unitU m' L' jtSeries := by
          ring
      _ = _ := by
          rw [PowerSeries.inv_mul_cancel _ (by rw [hU]; exact one_ne_zero), one_mul]

/-- **Reflection of the actual heads** (`B_{M-i}^- = (B_i^+)^*`): head `M - i` of the half-turn
reading of a ribbon mate is the adjoint, for the pairing of the weight `headWeight`, of head `i` of
the forward reading, for every internal index and every overlap width. -/
theorem ribbon_mate_head_reflection {F H : Diagram} {χ : Chart} {p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = w) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D) :
    ribbonActualHead (cellProfile (rotate H)).2 p w (span χ.D - i) =
      ClosedPath.adjoint (headWeight (cellProfile H).2 w)
        (ribbonActualHead (cellProfile H).2 p w i) := by
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hspan : Prof.span (cellProfile H).2 = span χ.D * p + w := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hrot : Prof.span (cellProfile H).2.rotate = Prof.span (cellProfile H).2 :=
    operator_span_rotate _
  have hip : i * p < span χ.D * p := Nat.mul_lt_mul_of_pos_right hi hp0
  have hj : span χ.D - i < span χ.D := by omega
  have hjp : (span χ.D - i) * p < span χ.D * p :=
    Nat.mul_lt_mul_of_pos_right hj hp0
  -- cuts of the forward reading around head `i`
  have cl := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i - 1) (by omega)
  have cr := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
  rw [show i - 1 + 1 = i by omega] at cl
  rw [hw] at cr
  -- cuts of the half-turn reading around head `M - i`
  have dl := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (span χ.D - i - 1) (by omega)
  have dr := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (span χ.D - i) hj
  rw [show span χ.D - i - 1 + 1 = span χ.D - i by omega] at dl
  rw [hw] at dr
  have g1 := proper_cut_window_gauge (a := i * p) (w := w) (cellProfile H).2
    (Nat.mul_pos hi0 hp0) (by omega)
    (by rw [diagram_profile_height H hH]; exact cl.2.1)
    (by rw [diagram_profile_height H hH]; exact cr.1.1)
  have hl' : heightB (cellProfile H).2.rotate.cells ((span χ.D - i) * p - 1) = 1 := by
    have h := diagram_profile_height (rotate H) (isConnectedSkew_rotate hH)
      ((span χ.D - i) * p - 1)
    rw [dl.2.2, cellProfile_rotate hH] at h
    exact h
  have hr' : heightB (cellProfile H).2.rotate.cells ((span χ.D - i) * p + w) = 1 := by
    have h := diagram_profile_height (rotate H) (isConnectedSkew_rotate hH)
      ((span χ.D - i) * p + w)
    rw [dr.1.2, cellProfile_rotate hH] at h
    exact h
  have g2 := proper_cut_window_gauge (a := (span χ.D - i) * p) (w := w) (cellProfile H).2.rotate
    (Nat.mul_pos (by omega) hp0) (by omega) hl' hr'
  have hrefl := proper_window_inverse_reflect (a := i * p) (w := w) (cellProfile H).2
    (by omega)
  have e : Prof.span (cellProfile H).2 - w - i * p = (span χ.D - i) * p := by
    rw [Nat.sub_mul]
    omega
  rw [e] at hrefl
  obtain ⟨hω, h1, h2⟩ := head_gauge_relations (cellProfile H).2 w
  rw [cellProfile_rotate hH]
  dsimp only
  simp only [ribbonActualHead]
  rw [g1, g2, hrefl]
  exact (adjoint_gauge_reflect w _ _ _ _ _ hω _ h1 h2).symm

end SkewRestorationTensor
