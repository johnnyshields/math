/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.SourceHeadStationary
import SkewRestorationTensor.PairedProper

/-!
# References and the two-axis decomposition of the mate heads

Formalizes the head decomposition of `lem:ribbon` ("take `A`, `B = A^*` ... then
`B_i^+ = A + λ_i^+ Π_0 + X_i`, `B_i^- = B + λ_i^- Π_0 - X_i`, `X_{M-i} = -X_i^*`") on the actual
heads of a ribbon mate, with the reference `A` taken from the source: `A = B_1^{F+} - λ_1^{F+} Π_0`.
The source stationarity (`ribbon_source_head_sub`), the reflection of the heads
(`ribbon_mate_head_reflection`), the paired head identity and the equality of the paired weights of
Schur-equal profiles supply every step.  The reference `A` is not asserted to be a projection.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries Matrix

/-! ### Algebra of the adjoint -/

theorem adjoint_add' {K : Type*} [Field K] {w : ℕ} (weight : ClosedPath.Coeff K w)
    (A B : ClosedPath.Block K w) :
    ClosedPath.adjoint weight (A + B) = ClosedPath.adjoint weight A + ClosedPath.adjoint weight B := by
  simp [ClosedPath.adjoint, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]

theorem adjoint_sub' {K : Type*} [Field K] {w : ℕ} (weight : ClosedPath.Coeff K w)
    (A B : ClosedPath.Block K w) :
    ClosedPath.adjoint weight (A - B) = ClosedPath.adjoint weight A - ClosedPath.adjoint weight B := by
  simp [ClosedPath.adjoint, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]

theorem adjoint_smul' {K : Type*} [Field K] {w : ℕ} (weight : ClosedPath.Coeff K w) (c : K)
    (A : ClosedPath.Block K w) :
    ClosedPath.adjoint weight (c • A) = c • ClosedPath.adjoint weight A := by
  simp [ClosedPath.adjoint, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul]

/-- The scalar-output matrix is its own adjoint. -/
theorem adjoint_scalarOutput' {K : Type*} [Field K] {w : ℕ} {weight : ClosedPath.Coeff K w}
    (hw : weight (Fin.last w) = 1) :
    ClosedPath.adjoint weight (ClosedPath.scalarOutput weight) = ClosedPath.scalarOutput weight := by
  have hcol : ClosedPath.gram weight *ᵥ (Pi.single 0 1 : Fin (w + 1) → K) = weight := by
    rw [Matrix.mulVec_single_one]
    funext i
    simp [Matrix.col, ClosedPath.gram, i.isLt]
  have hsym : (ClosedPath.gram weight)ᵀ = ClosedPath.gram weight := by
    ext i j
    simp [ClosedPath.gram, Nat.add_comm]
  have hrow : (Pi.single 0 1 : Fin (w + 1) → K) ᵥ* ClosedPath.gram weight = weight := by
    rw [← Matrix.mulVec_transpose, hsym, hcol]
  have hu := gram_isUnit_det hw
  have hinv : (ClosedPath.gram weight)⁻¹ *ᵥ weight = (Pi.single 0 1 : Fin (w + 1) → K) := by
    have := congrArg (fun v => (ClosedPath.gram weight)⁻¹ *ᵥ v) hcol
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at this
    exact this.symm
  unfold ClosedPath.adjoint ClosedPath.scalarOutput
  rw [Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul, hrow, Matrix.mul_vecMulVec, hinv]

/-! ### Weights of Schur-equal profiles -/

/-- The weight of the pairing is the same for Schur-equal profiles, up to the overlap width. -/
theorem headWeight_eq_of_schur {n n' : ℕ} (P : Profile n) (Q : Profile n') (w : ℕ)
    (hs : P.schur = Q.schur) (hw : w ≤ Prof.span P) :
    headWeight P w = headWeight Q w := by
  obtain ⟨hG, -⟩ := schur_eq_actual_paired_proper P Q hs
  have hc : ∀ {u v : ℕ} (e : u = v) (L : Matrix (Fin (u + 1)) (Fin (u + 1)) LambdaField),
      unitU v (e ▸ L) jtSeries = unitU u L jtSeries := by
    intro u v e L
    subst e
    rfl
  have hcQ : unitU (Prof.span P) (((operator_span_rotate Q).trans
      (operator_span_eq_of_schur_eq P Q hs).symm) ▸ Prof.properPaddedInverse Q.rotate) jtSeries =
      unitU (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries := hc _ _
  have hcP : unitU (Prof.span P) ((operator_span_rotate P) ▸ Prof.properPaddedInverse P.rotate)
      jtSeries = unitU (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries := hc _ _
  have hQ : unitU (Prof.span P) ((operator_span_eq_of_schur_eq P Q hs).symm ▸
      Prof.properPaddedInverse Q) jtSeries = unitU (Prof.span Q) (Prof.properPaddedInverse Q)
      jtSeries := hc _ _
  funext k
  have := hG (w - (k : ℕ)) (by omega)
  rw [hcQ, hcP, hQ] at this
  unfold headWeight
  have e1 : valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
      unitU (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries =
      jtSeries * (unitU (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries *
        unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) := by
    change jtSeries * unitU _ _ jtSeries * unitU _ _ jtSeries = _
    ring
  have e2 : valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries *
      unitU (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries =
      jtSeries * (unitU (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries *
        unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) := by
    change jtSeries * unitU _ _ jtSeries * unitU _ _ jtSeries = _
    ring
  rw [e1, e2]
  exact this

/-- The last entry of the weight is one. -/
theorem headWeight_last {n : ℕ} (P : Profile n) (w : ℕ) : headWeight P w (Fin.last w) = 1 := by
  obtain ⟨hω, -, -⟩ := head_gauge_relations P w
  unfold headWeight
  simpa [Fin.val_last, coeff_zero_eq_constantCoeff_apply] using hω

/-! ### Corner reflection at every internal index -/

/-- The corner of head `M - i` of the half-turn reading is the corner of head `i`. -/
theorem ribbon_mate_corner_reflect_at {F H : Diagram} {χ : Chart} {p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : χ.ω.width = w)
    {i : ℕ} (hi0 : 0 < i) (hi : i < span χ.D) :
    ribbonActualHead (cellProfile (rotate H)).2 p w (span χ.D - i) 0 (Fin.last w) =
      ribbonActualHead (cellProfile H).2 p w i 0 (Fin.last w) := by
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hspan : Prof.span (cellProfile H).2 = span χ.D * p + w := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hj : span χ.D - i < span χ.D := by omega
  have hmid : (span χ.D - i) * p + i * p = span χ.D * p := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hip : i * p < span χ.D * p := Nat.mul_lt_mul_of_pos_right hi hp0
  have cl := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i - 1) (by omega)
  have cr := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
  rw [show i - 1 + 1 = i by omega] at cl
  rw [hw] at cr
  have dl := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (span χ.D - i - 1) (by omega)
  have dr := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (span χ.D - i) hj
  rw [show span χ.D - i - 1 + 1 = span χ.D - i by omega] at dl
  rw [hw] at dr
  have hl' : heightB (cellProfile H).2.rotate.cells (Prof.span (cellProfile H).2 - i * p - w - 1)
      = 1 := by
    rw [show Prof.span (cellProfile H).2 - i * p - w - 1 = (span χ.D - i) * p - 1 by omega]
    have h := diagram_profile_height (rotate H) (isConnectedSkew_rotate hH)
      ((span χ.D - i) * p - 1)
    rw [dl.2.2, cellProfile_rotate hH] at h
    exact h
  have hr' : heightB (cellProfile H).2.rotate.cells (Prof.span (cellProfile H).2 - i * p) = 1 := by
    rw [show Prof.span (cellProfile H).2 - i * p = (span χ.D - i) * p + w by omega]
    have h := diagram_profile_height (rotate H) (isConnectedSkew_rotate hH)
      ((span χ.D - i) * p + w)
    rw [dr.1.2, cellProfile_rotate hH] at h
    exact h
  have h := proper_cut_window_corner_reflect (a := i * p) (w := w) (cellProfile H).2
    (Nat.mul_pos hi0 hp0) (by omega)
    (by rw [diagram_profile_height H hH]; exact cl.2.1)
    (by rw [diagram_profile_height H hH]; exact cr.1.1) hl' hr'
  rw [cellProfile_rotate hH]
  simp only [ribbonActualHead, SkewRestorationClock.Operators.blk, Matrix.of_apply, Fin.val_last,
    Fin.val_zero, add_zero]
  rw [show Prof.span (cellProfile H).2 - i * p - w = (span χ.D - i) * p by omega,
    show Prof.span (cellProfile H).2 - i * p = (span χ.D - i) * p + w by omega] at h
  exact h.symm

/-! ### The references and the two-axis decomposition -/

/-- **The two-axis decomposition of the mate heads.**  With the weight `W` common to the source and
the mate, `Π_0 = e ρ`, the reference `A = B_1^{F+} - λ_1^{F+} Π_0` of the source and the deviations
`X_i = B_i^{H+} - A - λ_i^{H+} Π_0`, every internal pair of mate heads satisfies: the deviation has
zero corner, `B_i^{H-} = A^* + λ_i^{H-} Π_0 - X_i`, and `X_{M-i} = -X_i^*`.  The reference `A` is not
asserted to be a projection. -/
theorem ribbon_mate_two_axis {F H : Diagram} {χ : Chart} {p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : χ.ω.width = w) :
    let P0 := ClosedPath.scalarOutput (headWeight (cellProfile F).2 w)
    let adj := ClosedPath.adjoint (headWeight (cellProfile F).2 w)
    let A := ribbonActualHead (cellProfile F).2 p w 1 -
      ribbonActualHead (cellProfile F).2 p w 1 0 (Fin.last w) • P0
    let X := fun i => ribbonActualHead (cellProfile H).2 p w i - A -
      ribbonActualHead (cellProfile H).2 p w i 0 (Fin.last w) • P0
    (∀ i, 1 ≤ i → i < span χ.D → X i 0 (Fin.last w) = 0) ∧
    (∀ i, 1 ≤ i → i < span χ.D →
      ribbonActualHead (cellProfile (rotate H)).2 p w i =
        adj A + ribbonActualHead (cellProfile (rotate H)).2 p w i 0 (Fin.last w) • P0 - X i) ∧
    (∀ i, 1 ≤ i → i < span χ.D → X (span χ.D - i) = -adj (X i)) := by
  intro P0 adj A X
  have hM : 2 ≤ span χ.D := (chart_numerics hp.symm hχ).2.2.1
  have hspan : Prof.span (cellProfile F).2 = span χ.D * p + w := by
    rw [diagram_profile_operator_span F hF,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hs : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  have hwt : headWeight (cellProfile H).2 w = headWeight (cellProfile F).2 w :=
    (headWeight_eq_of_schur _ _ w hs (by omega)).symm
  have hwtR : headWeight (cellProfile (rotate H)).2 w = headWeight (cellProfile F).2 w := by
    rw [cellProfile_rotate hH]
    dsimp only
    rw [headWeight_rotate, hwt]
  have hlast := headWeight_last (cellProfile F).2 w
  have hpR : χ.rotate.period = p := chart_turn_period hp
  have hwR : χ.rotate.ω.width = w := (MarkedInner.width_rotate χ.ω).trans hw
  have spanR : span χ.rotate.D = span χ.D := span_rotate
  have ribbonR (j : ℕ) (hj : j < span χ.rotate.D) : heightB χ.rotate.D j = 1 := by
    rw [spanR] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    exact ribbon _ (by omega)
  have hSR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  -- reflections
  have reflF (i : ℕ) (h0 : 0 < i) (hi : i < span χ.D) :
      ribbonActualHead (cellProfile (rotate F)).2 p w (span χ.D - i) = adj
        (ribbonActualHead (cellProfile F).2 p w i) :=
    ribbon_mate_head_reflection hF hF rfl hχ hch hp ribbon hw i h0 hi
  have reflH (i : ℕ) (h0 : 0 < i) (hi : i < span χ.D) :
      ribbonActualHead (cellProfile (rotate H)).2 p w (span χ.D - i) = adj
        (ribbonActualHead (cellProfile H).2 p w i) := by
    have h := ribbon_mate_head_reflection hF hH hS hχ hch hp ribbon hw i h0 hi
    rwa [hwt] at h
  have reflH' (i : ℕ) (h0 : 0 < i) (hi : i < span χ.D) :
      ribbonActualHead (cellProfile H).2 p w (span χ.D - i) = adj
        (ribbonActualHead (cellProfile (rotate H)).2 p w i) := by
    have h := ribbon_mate_head_reflection (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH)
      hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR i h0 (by rw [spanR]; exact hi)
    rw [rotate_rotate, spanR, hwtR] at h
    exact h
  have cornF (i : ℕ) (h0 : 0 < i) (hi : i < span χ.D) :=
    ribbon_mate_corner_reflect_at hF hF rfl hχ hch hp ribbon hw h0 hi
  have cornH' (i : ℕ) (h0 : 0 < i) (hi : i < span χ.D) :
      ribbonActualHead (cellProfile H).2 p w (span χ.D - i) 0 (Fin.last w) =
        ribbonActualHead (cellProfile (rotate H)).2 p w i 0 (Fin.last w) := by
    have h := ribbon_mate_corner_reflect_at (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH)
      hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR h0 (by rw [spanR]; exact hi)
    rw [rotate_rotate, spanR] at h
    exact h
  -- source stationarity
  have s1p (i : ℕ) (h0 : 1 ≤ i) (hi : i < span χ.D) :
      ribbonActualHead (cellProfile F).2 p w i =
        A + ribbonActualHead (cellProfile F).2 p w i 0 (Fin.last w) • P0 := by
    have h := ribbon_source_head_sub hF hχ hch hp ribbon hw h0 hi (le_refl 1) (by omega)
    calc ribbonActualHead (cellProfile F).2 p w i
        = ribbonActualHead (cellProfile F).2 p w 1 +
          (ribbonActualHead (cellProfile F).2 p w i 0 (Fin.last w) -
            ribbonActualHead (cellProfile F).2 p w 1 0 (Fin.last w)) • P0 :=
          sub_eq_iff_eq_add'.mp h
      _ = _ := by simp only [A, sub_smul]; abel
  have s1m (i : ℕ) (h0 : 1 ≤ i) (hi : i < span χ.D) :
      ribbonActualHead (cellProfile (rotate F)).2 p w i =
        (ribbonActualHead (cellProfile (rotate F)).2 p w 1 -
          ribbonActualHead (cellProfile (rotate F)).2 p w 1 0 (Fin.last w) • P0) +
        ribbonActualHead (cellProfile (rotate F)).2 p w i 0 (Fin.last w) • P0 := by
    have h := ribbon_source_head_sub_rotate hF hχ hch hp ribbon hw h0 hi (le_refl 1) (by omega)
    calc ribbonActualHead (cellProfile (rotate F)).2 p w i
        = ribbonActualHead (cellProfile (rotate F)).2 p w 1 +
          (ribbonActualHead (cellProfile (rotate F)).2 p w i 0 (Fin.last w) -
            ribbonActualHead (cellProfile (rotate F)).2 p w 1 0 (Fin.last w)) • P0 :=
          sub_eq_iff_eq_add'.mp h
      _ = _ := by simp only [sub_smul]; abel
  have adjP0 : adj P0 = P0 := adjoint_scalarOutput' hlast
  have adj_add : ∀ B C, adj (B + C) = adj B + adj C := fun B C => adjoint_add' _ B C
  have adj_sub : ∀ B C, adj (B - C) = adj B - adj C := fun B C => adjoint_sub' _ B C
  have adj_smul : ∀ (c : LambdaField) B, adj (c • B) = c • adj B :=
    fun c B => adjoint_smul' _ c B
  have adjadj : ∀ B, adj (adj B) = B := fun B => ClosedPath.adjoint_adjoint hlast B
  have refB : ribbonActualHead (cellProfile (rotate F)).2 p w 1 -
      ribbonActualHead (cellProfile (rotate F)).2 p w 1 0 (Fin.last w) • P0 = adj A := by
    have h1 := reflF 1 (by omega) (by omega)
    have h2 := s1m (span χ.D - 1) (by omega) (by omega)
    have h3 := cornF 1 (by omega) (by omega)
    have e : ribbonActualHead (cellProfile F).2 p w 1 =
        A + ribbonActualHead (cellProfile F).2 p w 1 0 (Fin.last w) • P0 := by
      simp only [A]; abel
    have h4 : adj (ribbonActualHead (cellProfile F).2 p w 1) =
        adj A + ribbonActualHead (cellProfile F).2 p w 1 0 (Fin.last w) • P0 := by
      have := congrArg adj e
      rw [adj_add, adj_smul, adjP0] at this
      exact this
    rw [h3] at h2
    rw [h1, h4] at h2
    exact (add_right_cancel h2).symm
  have part2 : ∀ i, 1 ≤ i → i < span χ.D →
      ribbonActualHead (cellProfile (rotate H)).2 p w i =
        adj A + ribbonActualHead (cellProfile (rotate H)).2 p w i 0 (Fin.last w) • P0 - X i := by
    intro i h0 hi
    have e1 := s1p i h0 hi
    have e2 := s1m i h0 hi
    rw [refB] at e2
    have hpair := ribbon_mate_paired_heads (p := p) (w := w) hF hH hS i
    have hcor := ribbon_mate_paired_head_corners (p := p) (w := w) hF hH hS i
    have hm : ribbonActualHead (cellProfile (rotate H)).2 p w i =
        ribbonActualHead (cellProfile F).2 p w i +
          ribbonActualHead (cellProfile (rotate F)).2 p w i -
          ribbonActualHead (cellProfile H).2 p w i := by
      rw [hpair]; abel
    simp only [X]
    generalize ribbonActualHead (cellProfile F).2 p w i 0 (Fin.last w) = a at e1 hcor
    generalize ribbonActualHead (cellProfile (rotate F)).2 p w i 0 (Fin.last w) = b at e2 hcor
    generalize ribbonActualHead (cellProfile H).2 p w i 0 (Fin.last w) = c at hcor ⊢
    generalize ribbonActualHead (cellProfile (rotate H)).2 p w i 0 (Fin.last w) = d at hcor ⊢
    have hb : b = c + d - a := by linear_combination hcor
    rw [hm, e1, e2, hb]
    simp only [sub_smul, add_smul]
    abel
  refine ⟨?_, part2, ?_⟩
  · intro i h0 hi
    have hP : P0 0 (Fin.last w) = 1 := by
      change ClosedPath.scalarOutput _ 0 (Fin.last w) = 1
      simp [ClosedPath.scalarOutput, Matrix.vecMulVec_apply, hlast]
    simp only [X, A, Matrix.sub_apply, Matrix.smul_apply, hP, smul_eq_mul, mul_one, sub_self,
      sub_zero]
  · intro i h0 hi
    have h1 := reflH' i h0 hi
    have h2 := cornH' i h0 hi
    have h3 := part2 i h0 hi
    change ribbonActualHead (cellProfile H).2 p w (span χ.D - i) - A -
      ribbonActualHead (cellProfile H).2 p w (span χ.D - i) 0 (Fin.last w) • P0 = -adj (X i)
    rw [h2]
    generalize ribbonActualHead (cellProfile (rotate H)).2 p w i 0 (Fin.last w) = d at h3 ⊢
    rw [h1, h3, adj_sub, adj_add, adj_smul, adjP0, adjadj]
    abel

end SkewRestorationTensor
