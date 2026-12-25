/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonEnergyJoin.lean (cited tensor)
import SkewRestorationTensor.RibbonObservations
import SkewRestorationTensor.RibbonBlockBridge

/-!
# Joining paired ribbon energy observations

The common paired proper projection, stationary source blocks, and polarized
trace observations give the finite mate diagonal-energy equations.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
open scoped Matrix

/-- If the source blocks are stationary in both readings, the increments of
the two actual mate readings are negatives of one another. -/
theorem paired_private_increments {n n' : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (p i j : ℕ)
    (source : actualPrivateBlock P p i = actualPrivateBlock P p j)
    (sourceR : actualPrivateBlock P.rotate p i = actualPrivateBlock P.rotate p j) :
    actualPrivateBlock Q.rotate p i - actualPrivateBlock Q.rotate p j =
      -(actualPrivateBlock Q p i - actualPrivateBlock Q p j) := by
  have h1 : actualPrivateBlock P p i + actualPrivateBlock P.rotate p i =
      actualPrivateBlock Q p i + actualPrivateBlock Q.rotate p i :=
    paired_proper_blocks_eq P Q hs (i * p + 1) (i * p + 1) (p - 1)
  have h2 : actualPrivateBlock P p j + actualPrivateBlock P.rotate p j =
      actualPrivateBlock Q p j + actualPrivateBlock Q.rotate p j :=
    paired_proper_blocks_eq P Q hs (j * p + 1) (j * p + 1) (p - 1)
  rw [source, sourceR] at h1
  have he : actualPrivateBlock Q p i + actualPrivateBlock Q.rotate p i =
      actualPrivateBlock Q p j + actualPrivateBlock Q.rotate p j := h1.symm.trans h2
  calc
    _ = (actualPrivateBlock Q p i + actualPrivateBlock Q.rotate p i) -
        (actualPrivateBlock Q p j + actualPrivateBlock Q.rotate p j) -
        (actualPrivateBlock Q p i - actualPrivateBlock Q p j) := by abel
    _ = _ := by rw [he, sub_self, zero_sub]

/-- Upper diagonal extraction preserves subtraction. -/
theorem finiteUpperDiagonal_sub {K : Type*} [Ring K] {ℓ : ℕ}
    (A B : Matrix (Fin ℓ) (Fin ℓ) K) (v : ℕ) :
    finiteUpperDiagonal (A - B) v = finiteUpperDiagonal A v - finiteUpperDiagonal B v := by
  funext j
  by_cases h : j.val + v < ℓ
  · simp [finiteUpperDiagonal, h]
  · simp [finiteUpperDiagonal, h]

/-- Upper diagonal extraction preserves negation. -/
theorem finiteUpperDiagonal_neg {K : Type*} [Ring K] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) K) (v : ℕ) :
    finiteUpperDiagonal (-A) v = -finiteUpperDiagonal A v := by
  funext j
  by_cases h : j.val + v < ℓ
  · simp [finiteUpperDiagonal, h]
  · simp [finiteUpperDiagonal, h]

/-- Opposite actual block increments have opposite actual diagonal vectors. -/
theorem paired_private_diagonal_increments {n n' : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (p i j v : ℕ)
    (source : actualPrivateBlock P p i = actualPrivateBlock P p j)
    (sourceR : actualPrivateBlock P.rotate p i = actualPrivateBlock P.rotate p j) :
    (actualPrivateDiagonal Q.rotate p v i - actualPrivateDiagonal Q.rotate p v j) =
      -(actualPrivateDiagonal Q p v i - actualPrivateDiagonal Q p v j) := by
  have h := congrArg (fun A => finiteUpperDiagonal A v)
    (paired_private_increments P Q hs p i j source sourceR)
  rw [finiteUpperDiagonal_sub, finiteUpperDiagonal_neg, finiteUpperDiagonal_sub,
    actual_private_block_diagonal, actual_private_block_diagonal,
    actual_private_block_diagonal, actual_private_block_diagonal] at h
  exact h

/-- Equal Schur parents with a width-zero ribbon source give opposite
private-diagonal increments in the two actual mate readings. -/
theorem ribbon_mate_opposite_diagonal_increments {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (i j v : ℕ) (hi : i < span χ.D) (hj : j < span χ.D) :
    let Q := (cellProfile H).2
    (actualPrivateDiagonal Q.rotate p v i - actualPrivateDiagonal Q.rotate p v j) =
      -(actualPrivateDiagonal Q p v i - actualPrivateDiagonal Q p v j) := by
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  have hs : P.schur = Q.schur := by
    change (cellProfile F).2.schur = (cellProfile H).2.schur
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  have hsource : actualPrivateBlock P p i = actualPrivateBlock P p j :=
    (ribbon_source_private_blocks hF hχ hch hp hw ribbon i hi).trans
      (ribbon_source_private_blocks hF hχ hch hp hw ribbon j hj).symm
  have hr1 := ribbon_source_turned_private_blocks hF hχ hch hp hw ribbon i hi
  have hr2 := ribbon_source_turned_private_blocks hF hχ hch hp hw ribbon j hj
  rw [cellProfile_rotate hF] at hr1 hr2
  exact paired_private_diagonal_increments P Q hs p i j v hsource (hr1.trans hr2.symm)

/-- Higher-diagonal stationarity transfers to the opposite actual mate reading. -/
theorem ribbon_mate_turned_higher {F H : Diagram} {χ : Chart} {p v : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (higher : ∀ q, v < q → q < p - 1 → ∀ j, j < span χ.D →
      actualPrivateDiagonal (cellProfile H).2 p q j =
        actualPrivateDiagonal (cellProfile H).2 p q 0) :
    ∀ q, v < q → q < p - 1 → ∀ j, j < span χ.D →
      actualPrivateDiagonal (cellProfile H).2.rotate p q j =
        actualPrivateDiagonal (cellProfile H).2.rotate p q 0 := by
  intro q hvq hq j hj
  have hM : 2 ≤ span χ.D := (chart_numerics hp.symm hχ).2.2.1
  have he := ribbon_mate_opposite_diagonal_increments hF hH hS hχ hch hp hw ribbon
    j 0 q hj (by omega)
  dsimp only at he
  rw [higher q hvq hq j hj, sub_self, neg_zero] at he
  exact sub_eq_zero.mp he

/-- The upper diagonal of an actual private-block increment is the increment
of the corresponding actual diagonal vectors. -/
theorem actual_private_increment_diagonal {n : ℕ} (P : Profile n) (p i j v : ℕ) :
    finiteUpperDiagonal (actualPrivateBlock P p i - actualPrivateBlock P p j) v =
      actualPrivateDiagonal P p v i - actualPrivateDiagonal P p v j := by
  rw [finiteUpperDiagonal_sub, actual_private_block_diagonal, actual_private_block_diagonal]

/-- The zero monomial shift is the identity on every finite window. -/
theorem finiteMonomialShift_zero {K : Type*} [Field K] (ℓ : ℕ) :
    finiteMonomialShift (K := K) ℓ 0 = 1 := by
  ext i j
  simp [finiteMonomialShift, Matrix.one_apply, Fin.ext_iff]

/-- The actual polarized trace equals the diagonal energy plus its explicit
linear response term, at a greatest disputed displacement. -/
theorem ribbon_polarized_trace_formula {F H : Diagram} {χ : Chart} {p i d v : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hd : 0 < d) (hid : i + d < span χ.D)
    (higher : ∀ q, v < q → q < p - 1 → ∀ j, j < span χ.D →
      actualPrivateDiagonal (cellProfile H).2 p q j =
        actualPrivateDiagonal (cellProfile H).2 p q 0) :
    let P := (cellProfile H).2
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let u := (X : LambdaField⟦X⟧) ^ v
    let x := fun r => actualPrivateDiagonal P p v (i + d) r - actualPrivateDiagonal P p v i r
    ribbonPolarizedTrace P p i d v =
      (if v = 0 then 1 else 0) * ribbonCoordinateSum x + ribbonEnergy x -
        2 * coeff (d * p) (drive Q u (d * p)) * ribbonCoordinateSum x := by
  let P := (cellProfile H).2
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let u := (X : LambdaField⟦X⟧) ^ v
  let B := actualPrivateBlock P p i
  let C := actualPrivateBlock P p (i + d)
  let T := finiteMonomialShift (K := LambdaField) (p - 1) v
  let Z := Zmat Q u (d * p) (p - 1)
  let Δ := C - B
  let x : Fin (p - 1) → LambdaField := fun r =>
    actualPrivateDiagonal P p v (i + d) r - actualPrivateDiagonal P p v i r
  have hband := actual_private_difference_band P higher hid (by omega : i < span χ.D)
  have hdiag : finiteUpperDiagonal Δ v = x := by
    exact actual_private_increment_diagonal P p (i + d) i v
  have hsum : (∑ r : Fin (p - 1), finiteUpperDiagonal Δ v r) = ribbonCoordinateSum x := by
    rw [hdiag]
    rfl
  have hlin : Matrix.trace (T * T * Δ) =
      (if v = 0 then 1 else 0) * ribbonCoordinateSum x := by
    by_cases hv : v = 0
    · subst v
      dsimp only [T]
      rw [finiteMonomialShift_zero, Matrix.one_mul]
      have ht := trace_shift_eq_diagonal_sum (v := 0) Δ
      rw [finiteMonomialShift_zero, Matrix.one_mul, hsum] at ht
      simpa using ht
    · have hvp : 0 < v := Nat.pos_of_ne_zero hv
      rw [trace_double_shift_vanish_any hvp Δ hband]
      simp [hv]
  have hresp : Matrix.trace (T * Z * Δ) =
      coeff (d * p) (drive Q u (d * p)) * ribbonCoordinateSum x := by
    rw [trace_shift_Zmat_eq_constant Q u Δ hband, hsum]
  have ht := ribbon_mate_polarized_diagonal hF hH hS hχ hch hp hw ribbon hd hid higher
  change ribbonPolarizedTrace P p i d v =
    Matrix.trace (T * T * Δ) + ribbonEnergy x - 2 * Matrix.trace (T * Z * Δ) at ht
  change ribbonPolarizedTrace P p i d v =
    (if v = 0 then 1 else 0) * ribbonCoordinateSum x + ribbonEnergy x -
      2 * coeff (d * p) (drive Q u (d * p)) * ribbonCoordinateSum x
  rw [hlin, hresp] at ht
  simpa only [mul_assoc] using ht

/-- The same actual polarized trace formula in the turned mate reading. -/
theorem ribbon_turned_polarized_trace_formula {F H : Diagram} {χ : Chart} {p i d v : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hd : 0 < d) (hid : i + d < span χ.D)
    (higher : ∀ q, v < q → q < p - 1 → ∀ j, j < span χ.D →
      actualPrivateDiagonal (cellProfile H).2 p q j =
        actualPrivateDiagonal (cellProfile H).2 p q 0) :
    let P := (cellProfile H).2.rotate
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let u := (X : LambdaField⟦X⟧) ^ v
    let x := fun r => actualPrivateDiagonal P p v (i + d) r - actualPrivateDiagonal P p v i r
    ribbonPolarizedTrace P p i d v =
      (if v = 0 then 1 else 0) * ribbonCoordinateSum x + ribbonEnergy x -
        2 * coeff (d * p) (drive Q u (d * p)) * ribbonCoordinateSum x := by
  have hSr : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have hpr : χ.rotate.period = p := chart_turn_period hp
  have hwr : χ.rotate.ω.width = 0 := by
    change χ.ω.rotate.width = 0
    rw [MarkedInner.width_rotate]
    exact hw
  have hrr : ∀ j, j < span χ.rotate.D → heightB χ.rotate.D j = 1 := by
    intro j hj
    change j < span (rotate χ.D) at hj
    rw [span_rotate] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    apply ribbon
    omega
  have hhigh := ribbon_mate_turned_higher hF hH hS hχ hch hp hw ribbon higher
  have hhigh' : ∀ q, v < q → q < p - 1 → ∀ j, j < span χ.rotate.D →
      actualPrivateDiagonal (cellProfile (rotate H)).2 p q j =
        actualPrivateDiagonal (cellProfile (rotate H)).2 p q 0 := by
    rw [cellProfile_rotate hH]
    change ∀ q, v < q → q < p - 1 → ∀ j, j < span (rotate χ.D) → _
    rw [span_rotate]
    exact hhigh
  have hi' : i + d < span χ.rotate.D := by
    change i + d < span (rotate χ.D)
    rwa [span_rotate]
  have ht := ribbon_polarized_trace_formula (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) hSr hχ.rotate (TwoRoots.chart_rotate hχ hch)
    hpr hwr hrr hd hi' hhigh'
  rw [cellProfile_rotate hH] at ht
  exact ht

/-- The local constant response at a cut is the head diagonal for a constant
driver, and zero for every positive monomial driver. -/
theorem proper_drive_coefficient_of_cut {n s v : ℕ} (P : Profile n)
    (hs : s < Prof.span P) (hcut : heightB P.cells s = 1) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    coeff s (drive Q ((X : LambdaField⟦X⟧) ^ v) s) =
      if v = 0 then ext Q s s else 0 := by
  let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  by_cases hv : v = 0
  · subst v
    have he := proper_constant_drive_eq_head P hs.le
    change coeff s (drive Q 1 s) = Q ⟨s, by omega⟩ ⟨s, by omega⟩ at he
    have hh : ext Q s s = Q ⟨s, by omega⟩ ⟨s, by omega⟩ :=
      ext_fin Q ⟨s, by omega⟩ ⟨s, by omega⟩
    change coeff s (drive Q ((X : LambdaField⟦X⟧) ^ 0) s) = if 0 = 0 then ext Q s s else 0
    simpa only [pow_zero, ite_true, hh] using he
  · have hvpos : 0 < v := Nat.pos_of_ne_zero hv
    have he := proper_positive_drive_constant_zero P hs hcut hvpos
    change coeff s (drive Q ((X : LambdaField⟦X⟧) ^ v) s) = if v = 0 then ext Q s s else 0
    simpa only [hv, ite_false] using he

/-- The paired readings give opposite coordinate sums and identical energies
for actual private-diagonal increments. -/
theorem ribbon_mate_opposite_increment_sums {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (i j v : ℕ) (hi : i < span χ.D) (hj : j < span χ.D) :
    let P := (cellProfile H).2
    let x := actualPrivateDiagonal P p v i - actualPrivateDiagonal P p v j
    let y := actualPrivateDiagonal P.rotate p v i - actualPrivateDiagonal P.rotate p v j
    ribbonCoordinateSum y = -ribbonCoordinateSum x ∧ ribbonEnergy y = ribbonEnergy x := by
  let P := (cellProfile H).2
  let x := actualPrivateDiagonal P p v i - actualPrivateDiagonal P p v j
  let y := actualPrivateDiagonal P.rotate p v i - actualPrivateDiagonal P.rotate p v j
  have he : y = -x :=
    ribbon_mate_opposite_diagonal_increments hF hH hS hχ hch hp hw ribbon i j v hi hj
  change ribbonCoordinateSum y = -ribbonCoordinateSum x ∧ ribbonEnergy y = ribbonEnergy x
  rw [he]
  constructor
  · simp [ribbonCoordinateSum]
  · simp [ribbonEnergy]

/-- The actual isolated head value at a block separation. -/
noncomputable def ribbonHeadValue {n : ℕ} (P : Profile n) (p d : ℕ) : LambdaField :=
  ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) (d * p) (d * p)

/-- The zero sum of the two actual polarized observations yields the printed
diagonal-energy equation at any positive block separation. -/
theorem ribbon_mate_diagonal_energy_of_pair_zero {F H : Diagram} {χ : Chart} {p i d v : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hd : 0 < d) (hid : i + d < span χ.D)
    (higher : ∀ q, v < q → q < p - 1 → ∀ j, j < span χ.D →
      actualPrivateDiagonal (cellProfile H).2 p q j =
        actualPrivateDiagonal (cellProfile H).2 p q 0)
    (pairZero : let P := (cellProfile H).2
      ribbonPolarizedTrace P p i d v + ribbonPolarizedTrace P.rotate p i d v = 0) :
    let P := (cellProfile H).2
    let x := fun r => actualPrivateDiagonal P p v (i + d) r - actualPrivateDiagonal P p v i r
    ribbonEnergy x =
      (if v = 0 then ribbonHeadValue P p d - ribbonHeadValue P.rotate p d else 0) *
        ribbonCoordinateSum x := by
  let P := (cellProfile H).2
  let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  let R := projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries
  let x : Fin (p - 1) → LambdaField := fun r =>
    actualPrivateDiagonal P p v (i + d) r - actualPrivateDiagonal P p v i r
  let y : Fin (p - 1) → LambdaField := fun r =>
    actualPrivateDiagonal P.rotate p v (i + d) r - actualPrivateDiagonal P.rotate p v i r
  let e := ribbonHeadValue P p d
  let e' := ribbonHeadValue P.rotate p d
  have hp2 : 2 ≤ p := (chart_numerics hp.symm hχ).2.1
  have hspanH : span H = span χ.D * p := by
    have he := (span_eq_of_cellSchur_eq hF hH hS).symm.trans
      (chart_numerics_of_isChartOf hp.symm hχ hch).1
    simpa [hw] using he
  have hspan : Prof.span P = span χ.D * p :=
    (diagram_profile_operator_span H hH).trans hspanH
  have hs : d * p < Prof.span P := by
    rw [hspan]
    exact Nat.mul_lt_mul_of_pos_right (by omega : d < span χ.D) (by omega)
  have hsr : d * p < Prof.span P.rotate := by rw [operator_span_rotate]; exact hs
  have hcut : heightB P.cells (d * p) = 1 :=
    (ribbon_mate_profile_band_cuts hF hH hS hχ hch hp hw ribbon d (by omega)).1
  have hcutR : heightB P.rotate.cells (d * p) = 1 := by
    have h := (ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon d (by omega)).1.2
    rw [hw, add_zero] at h
    have hh := diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) (d * p)
    rw [cellProfile_rotate hH] at hh
    exact hh.trans h
  have hf := ribbon_polarized_trace_formula hF hH hS hχ hch hp hw ribbon hd hid higher
  have hr := ribbon_turned_polarized_trace_formula hF hH hS hχ hch hp hw ribbon hd hid higher
  have heP := proper_drive_coefficient_of_cut (v := v) P hs hcut
  have heR := proper_drive_coefficient_of_cut (v := v) P.rotate hsr hcutR
  change coeff (d * p) (drive Q ((X : LambdaField⟦X⟧) ^ v) (d * p)) =
    if v = 0 then e else 0 at heP
  change coeff (d * p) (drive R ((X : LambdaField⟦X⟧) ^ v) (d * p)) =
    if v = 0 then e' else 0 at heR
  change ribbonPolarizedTrace P p i d v =
    (if v = 0 then 1 else 0) * ribbonCoordinateSum x + ribbonEnergy x -
      2 * coeff (d * p) (drive Q ((X : LambdaField⟦X⟧) ^ v) (d * p)) *
        ribbonCoordinateSum x at hf
  change ribbonPolarizedTrace P.rotate p i d v =
    (if v = 0 then 1 else 0) * ribbonCoordinateSum y + ribbonEnergy y -
      2 * coeff (d * p) (drive R ((X : LambdaField⟦X⟧) ^ v) (d * p)) *
        ribbonCoordinateSum y at hr
  rw [heP] at hf
  rw [heR] at hr
  have hxy := ribbon_mate_opposite_increment_sums hF hH hS hχ hch hp hw ribbon
    (i + d) i v hid (by omega : i < span χ.D)
  change ribbonCoordinateSum y = -ribbonCoordinateSum x ∧ ribbonEnergy y = ribbonEnergy x at hxy
  rw [hxy.1, hxy.2] at hr
  change ribbonPolarizedTrace P p i d v + ribbonPolarizedTrace P.rotate p i d v = 0 at pairZero
  change ribbonEnergy x =
    (if v = 0 then e - e' else 0) * ribbonCoordinateSum x
  have htwo : (2 : LambdaField) ≠ 0 := by norm_num
  by_cases hv : v = 0
  · simp only [hv] at pairZero
    simp only [hv, ite_true, one_mul] at hf hr ⊢
    have hz : (2 : LambdaField) * (ribbonEnergy x - (e - e') * ribbonCoordinateSum x) = 0 := by
      linear_combination pairZero - hf - hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left htwo)
  · simp only [hv, ite_false, zero_mul, zero_add] at hf hr ⊢
    have hz : (2 : LambdaField) * ribbonEnergy x = 0 := by
      linear_combination pairZero - hf - hr
    exact (mul_eq_zero.mp hz).resolve_left htwo

/-- Paired polarized observations give the adjacent and long-edge hypotheses
of the greatest-disputed-diagonal elimination. -/
theorem ribbon_actual_energy_of_paired_zero {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (observed : let P := (cellProfile H).2
      ∀ i d v, 0 < d → i + d < span χ.D →
        ribbonPolarizedTrace P p i d v + ribbonPolarizedTrace P.rotate p i d v = 0) :
    ActualRibbonDiagonalEnergy (cellProfile H).2 p (span χ.D) := by
  let P := (cellProfile H).2
  let M := span χ.D
  have hM : 2 ≤ M := (chart_numerics hp.symm hχ).2.2.1
  have href : ribbonHeadValue P p (M - 1) - ribbonHeadValue P.rotate p (M - 1) =
      -(ribbonHeadValue P p 1 - ribbonHeadValue P.rotate p 1) := by
    have hh := ribbon_mate_head_contrast hF hH hS hχ hch hp hw ribbon
    simpa only [ribbonHeadValue, one_mul] using hh
  intro v hv disputed higher
  refine ⟨ribbonHeadValue P p 1 - ribbonHeadValue P.rotate p 1, ?_, ?_⟩
  · intro i hi
    have he := ribbon_mate_diagonal_energy_of_pair_zero
      (i := i) (d := 1) (v := v) hF hH hS hχ hch hp hw ribbon (by omega)
      (by omega) higher (observed i 1 v (by omega) (by omega))
    simpa only [one_mul] using he
  · have he := ribbon_mate_diagonal_energy_of_pair_zero
      (i := 0) (d := M - 1) (v := v) hF hH hS hχ hch hp hw ribbon (by omega)
      (by omega) higher (observed 0 (M - 1) v (by omega) (by omega))
    dsimp only at he
    simp only [zero_add] at he
    change ribbonEnergy (fun r => actualPrivateDiagonal P p v (M - 1) r -
      actualPrivateDiagonal P p v 0 r) =
      (if v = 0 then ribbonHeadValue P p (M - 1) -
        ribbonHeadValue P.rotate p (M - 1) else 0) *
        ribbonCoordinateSum (fun r => actualPrivateDiagonal P p v (M - 1) r -
          actualPrivateDiagonal P p v 0 r) at he
    rw [href] at he
    by_cases hv0 : v = 0
    · simpa only [hv0, ite_true] using he
    · simpa only [hv0, ite_false, neg_zero] using he

/-- Zero paired polarized traces on the actual mate restore the zero-overlap
ribbon chart. -/
theorem restore_empty_overlap_ribbon_of_paired_trace_zero
    {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (observed : let P := (cellProfile H).2
      ∀ i d v, 0 < d → i + d < span χ.D →
        ribbonPolarizedTrace P p i d v + ribbonPolarizedTrace P.rotate p i d v = 0) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧ ψ.ω.width = 0 := by
  apply restore_empty_overlap_ribbon_of_maximal_energy hF hH hS hχ hch hp hw ribbon
  exact ribbon_actual_energy_of_paired_zero hF hH hS hχ hch hp hw ribbon observed

end SkewRestorationTensor
