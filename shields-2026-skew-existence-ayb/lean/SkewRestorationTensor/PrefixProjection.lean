/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PrefixProjection.lean (cited tensor)
import SkewRestorationTensor.ProjectionFlags
import SkewRestorationClock.Operators.ChiDet
import SkewRestorationTensor.PositiveComponent
import SkewRestorationTensor.PairedProper
import SkewRestorationTensor.ProperSquare

/-!
# Proper-square prefixes at a cut

Cropping the genuine padded inverse at a square cut retains the inverse of the
selected prefix, with its original row and column labels.
-/

open scoped BigOperators Matrix

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Words PowerSeries

/-- Include the prefix of a finite board. -/
def prefixSeat {k m : ℕ} (hk : k ≤ m) : Fin (k + 1) ↪ Fin (m + 1) where
  toFun i := ⟨i, by have := i.isLt; omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)

/-- Keep the genuine selected seats that lie in the prefix. -/
def prefixSelection {k m : ℕ} (hk : k ≤ m) (S : Finset (Fin (m + 1))) :
    Finset (Fin (k + 1)) := Finset.univ.filter fun i => prefixSeat hk i ∈ S

/-- Crop both indices of a board to the prefix. -/
def prefixBoard {K : Type*} {k m : ℕ} (hk : k ≤ m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  L.submatrix (prefixSeat hk) (prefixSeat hk)

private theorem sum_prefix_selection {K : Type*} [AddCommMonoid K] {k m : ℕ}
    (hk : k ≤ m) (S : Finset (Fin (m + 1))) (f : Fin (m + 1) → K) :
    (∑ i ∈ prefixSelection hk S, f (prefixSeat hk i)) =
      ∑ i ∈ S.filter (fun i : Fin (m + 1) => (i : ℕ) ≤ k), f i := by
  classical
  apply Finset.sum_bij (fun i _ => prefixSeat hk i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, by
      have := i.isLt
      change (i : ℕ) ≤ k
      omega⟩
  · intro i _ j _ he
    exact (prefixSeat hk).injective he
  · intro i hi
    have hs := (Finset.mem_filter.mp hi).1
    have hle := (Finset.mem_filter.mp hi).2
    let j : Fin (k + 1) := ⟨i, by omega⟩
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hj : prefixSeat hk j = i := Fin.ext rfl
      rwa [hj]
    · exact Fin.ext rfl
  · intro i _
    rfl

/-- A lower-triangular padded inverse restricts to the selected prefix at a cut. -/
theorem padded_inverse_prefix {K : Type*} [Field K] {k m : ℕ} (hk : k ≤ m)
    (M L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (C I : Finset (Fin (m + 1))) (hL : IsPaddedInverse M L C I)
    (lower : ∀ i j : Fin (m + 1), (i : ℕ) < j → M i j = 0)
    (cut : (I.filter fun i : Fin (m + 1) => (i : ℕ) ≤ k).card =
      (C.filter fun i : Fin (m + 1) => (i : ℕ) ≤ k).card) :
    IsPaddedInverse (prefixBoard hk M) (prefixBoard hk L)
      (prefixSelection hk C) (prefixSelection hk I) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    have hc' : prefixSeat hk c ∉ C := by simpa [prefixSelection] using hc
    exact hL.row_eq_zero _ hc' _
  · intro c i hi
    have hi' : prefixSeat hk i ∉ I := by simpa [prefixSelection] using hi
    exact hL.col_eq_zero _ _ hi'
  · intro c hc c' hc'
    have hc0 : prefixSeat hk c ∈ C := (Finset.mem_filter.mp hc).2
    have hc0' : prefixSeat hk c' ∈ C := (Finset.mem_filter.mp hc').2
    change (∑ i ∈ prefixSelection hk I, L (prefixSeat hk c) (prefixSeat hk i) *
      M (prefixSeat hk i) (prefixSeat hk c')) = if c = c' then 1 else 0
    rw [sum_prefix_selection hk I
      (fun z => L (prefixSeat hk c) z * M z (prefixSeat hk c'))]
    have hsum : (∑ i ∈ I.filter (fun i : Fin (m + 1) => (i : ℕ) ≤ k),
        L (prefixSeat hk c) i * M i (prefixSeat hk c')) =
        ∑ i ∈ I, L (prefixSeat hk c) i * M i (prefixSeat hk c') := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hnot
      have hi' : k < (i : ℕ) := by
        have : ¬ (i : ℕ) ≤ k := fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
        omega
      have hcval : (prefixSeat hk c : ℕ) ≤ k := by have := c.isLt; change (c : ℕ) ≤ k; omega
      rw [padded_inverse_cut hL lower cut hc0 hcval hi hi', zero_mul]
    rw [hsum, hL.left _ hc0 _ hc0']
    congr 1
    exact propext (prefixSeat hk).injective.eq_iff
  · intro i hi i' hi'
    have hi0 : prefixSeat hk i ∈ I := (Finset.mem_filter.mp hi).2
    have hi0' : prefixSeat hk i' ∈ I := (Finset.mem_filter.mp hi').2
    change (∑ c ∈ prefixSelection hk C, M (prefixSeat hk i) (prefixSeat hk c) *
      L (prefixSeat hk c) (prefixSeat hk i')) = if i = i' then 1 else 0
    rw [sum_prefix_selection hk C
      (fun z => M (prefixSeat hk i) z * L z (prefixSeat hk i'))]
    have hsum : (∑ c ∈ C.filter (fun c : Fin (m + 1) => (c : ℕ) ≤ k),
        M (prefixSeat hk i) c * L c (prefixSeat hk i')) =
        ∑ c ∈ C, M (prefixSeat hk i) c * L c (prefixSeat hk i') := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c hc hnot
      have hc' : k < (c : ℕ) := by
        have : ¬ (c : ℕ) ≤ k := fun h => hnot (Finset.mem_filter.mpr ⟨hc, h⟩)
        omega
      have hival : (prefixSeat hk i : ℕ) ≤ k := by have := i.isLt; change (i : ℕ) ≤ k; omega
      rw [lower _ _ (by omega), zero_mul]
    rw [hsum, hL.right _ hi0 _ hi0']
    congr 1
    exact propext (prefixSeat hk).injective.eq_iff

/-- The prefix of a truncated multiplication matrix is the smaller matrix. -/
theorem prefix_mulMat {K : Type*} [Field K] {k m : ℕ} (hk : k ≤ m) (H : K⟦X⟧) :
    prefixBoard hk (mulMat m H) = mulMat k H := by
  ext i j
  simp only [prefixBoard, Matrix.submatrix_apply, mulMat_apply]
  change (if (j : ℕ) ≤ i then coeff ((i : ℕ) - j) H else 0) =
    if (j : ℕ) ≤ i then coeff ((i : ℕ) - j) H else 0
  rfl

/-- The actual proper inverse restricts to the actual selected prefix at a
height-one cut. -/
theorem proper_inverse_prefix {n k : ℕ} (P : Profile n)
    (hk : k < Prof.span P) (hcut : heightB P.cells k = 1) :
    IsPaddedInverse (mulMat k jtSeries) (prefixBoard (Nat.le_of_lt hk) (Prof.properPaddedInverse P))
      (prefixSelection (Nat.le_of_lt hk) (Finset.univ.image (Prof.properCol P)))
      (prefixSelection (Nat.le_of_lt hk) (Finset.univ.image (Prof.properRow P))) := by
  have hlower : ∀ i j : Fin (Prof.span P + 1), (i : ℕ) < j →
      mulMat (Prof.span P) jtSeries i j = 0 := by
    intro i j hij
    rw [mulMat_apply, ite_eq_right (by omega)]
  have h := padded_inverse_prefix (Nat.le_of_lt hk)
    (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P)
    (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
    (Prof.isPaddedInverse_properPaddedInverse P) hlower ((cut_iff_heightB P hk).mpr hcut)
  rw [prefix_mulMat] at h
  exact h

/-- Actual inverses agree on a common cut prefix when both selected prefix
lists agree, even when the two full board sizes differ. -/
theorem proper_inverse_prefix_eq {n n' k : ℕ} (P : Profile n) (Q : Profile n')
    (hp : k < Prof.span P) (hq : k < Prof.span Q)
    (hcutP : heightB P.cells k = 1) (hcutQ : heightB Q.cells k = 1)
    (hC : prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properCol P)) =
      prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properCol Q)))
    (hI : prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properRow P)) =
      prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properRow Q))) :
    prefixBoard (Nat.le_of_lt hp) (Prof.properPaddedInverse P) =
      prefixBoard (Nat.le_of_lt hq) (Prof.properPaddedInverse Q) := by
  have hP := proper_inverse_prefix P hp hcutP
  have hQ := proper_inverse_prefix Q hq hcutQ
  rw [hC, hI] at hP
  exact hP.unique hQ

/-- A cut gives an upper-right zero block of the entire padded inverse,
including unselected rows and columns. -/
theorem padded_inverse_crossing_zero {K : Type*} [Field K] {k m : ℕ}
    (M L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (C I : Finset (Fin (m + 1))) (hL : IsPaddedInverse M L C I)
    (lower : ∀ i j : Fin (m + 1), (i : ℕ) < j → M i j = 0)
    (cut : (I.filter fun i : Fin (m + 1) => (i : ℕ) ≤ k).card =
      (C.filter fun i : Fin (m + 1) => (i : ℕ) ≤ k).card)
    (i j : Fin (m + 1)) (hi : (i : ℕ) ≤ k) (hj : k < (j : ℕ)) : L i j = 0 := by
  by_cases hc : i ∈ C
  · by_cases hr : j ∈ I
    · exact padded_inverse_cut hL lower cut hc hi hr hj
    · exact hL.col_eq_zero i j hr
  · exact hL.row_eq_zero i hc j

/-- If the left factor has no upper-right crossing, the prefix of a product
is the product of the prefixes. -/
theorem prefixBoard_mul {K : Type*} [Field K] {k m : ℕ} (hk : k ≤ m)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (crossing : ∀ i j : Fin (m + 1), (i : ℕ) ≤ k → k < (j : ℕ) → A i j = 0) :
    prefixBoard hk (A * B) = prefixBoard hk A * prefixBoard hk B := by
  classical
  ext i j
  simp only [prefixBoard, Matrix.submatrix_apply, Matrix.mul_apply]
  have hh : prefixSelection hk (Finset.univ : Finset (Fin (m + 1))) = Finset.univ := by
    simp [prefixSelection]
  have hsum := sum_prefix_selection hk (Finset.univ : Finset (Fin (m + 1)))
    (fun z => A (prefixSeat hk i) z * B z (prefixSeat hk j))
  rw [hh] at hsum
  have hfull : (∑ z ∈ (Finset.univ : Finset (Fin (m + 1))).filter
      (fun z : Fin (m + 1) => (z : ℕ) ≤ k), A (prefixSeat hk i) z * B z (prefixSeat hk j)) =
      ∑ z : Fin (m + 1), A (prefixSeat hk i) z * B z (prefixSeat hk j) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z _ hz
    have hz' : k < (z : ℕ) := by
      have : ¬ (z : ℕ) ≤ k := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hi : (prefixSeat hk i : ℕ) ≤ k := by have := i.isLt; change (i : ℕ) ≤ k; omega
    rw [crossing _ _ hi hz', zero_mul]
  rw [hfull] at hsum
  exact hsum.symm

/-- The first coefficients of `L H` depend only on the cut prefix of `L`. -/
theorem prefix_inverse_mulVec {K : Type*} [Field K] {k m : ℕ} (hk : k ≤ m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧)
    (crossing : ∀ i j : Fin (m + 1), (i : ℕ) ≤ k → k < (j : ℕ) → L i j = 0)
    (i : Fin (k + 1)) :
    (L *ᵥ coeffVec m H) (prefixSeat hk i) =
      (prefixBoard hk L *ᵥ coeffVec k H) i := by
  classical
  simp only [Matrix.mulVec, dotProduct, prefixBoard, Matrix.submatrix_apply, coeffVec_apply]
  have hh : prefixSelection hk (Finset.univ : Finset (Fin (m + 1))) = Finset.univ := by
    simp [prefixSelection]
  have hsum := sum_prefix_selection hk (Finset.univ : Finset (Fin (m + 1)))
    (fun z => L (prefixSeat hk i) z * coeff (z : ℕ) H)
  rw [hh] at hsum
  have hfull : (∑ z ∈ (Finset.univ : Finset (Fin (m + 1))).filter
      (fun z : Fin (m + 1) => (z : ℕ) ≤ k), L (prefixSeat hk i) z * coeff (z : ℕ) H) =
      ∑ z : Fin (m + 1), L (prefixSeat hk i) z * coeff (z : ℕ) H := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z _ hz
    have hz' : k < (z : ℕ) := by
      have : ¬ (z : ℕ) ≤ k := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hi : (prefixSeat hk i : ℕ) ≤ k := by have := i.isLt; change (i : ℕ) ≤ k; omega
    rw [crossing _ _ hi hz', zero_mul]
  rw [hfull] at hsum
  exact hsum.symm

/-- The full and prefix `U` gauges have the same coefficients through the cut. -/
theorem prefix_unitU_coeff {K : Type*} [Field K] {k m : ℕ} (hk : k ≤ m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧)
    (crossing : ∀ i j : Fin (m + 1), (i : ℕ) ≤ k → k < (j : ℕ) → L i j = 0)
    (a : ℕ) (ha : a ≤ k) :
    coeff a (unitU m L H) = coeff a (unitU k (prefixBoard hk L) H) := by
  let i : Fin (k + 1) := ⟨a, by omega⟩
  have h := prefix_inverse_mulVec hk L H crossing i
  rw [unitU, unitU, map_sub, map_sub,
    coeff_ofVec_of_lt _ (show a < m + 1 by omega),
    coeff_ofVec_of_lt _ (show a < k + 1 by omega)]
  exact congrArg (fun z => coeff a (1 : K⟦X⟧) - z) h

/-- Cropping at an upper-right zero block commutes with both gauges and the
projection formed from the padded inverse. -/
theorem prefix_projection {K : Type*} [Field K] {k m : ℕ} (hk : k ≤ m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧)
    (crossing : ∀ i j : Fin (m + 1), (i : ℕ) ≤ k → k < (j : ℕ) → L i j = 0)
    (zero_row : ∀ j, L 0 j = 0) :
    prefixBoard hk (projOp m L H) = projOp k (prefixBoard hk L) H := by
  let U := unitU m L H
  let U' := unitU k (prefixBoard hk L) H
  let V := valueV m L H
  let V' := valueV k (prefixBoard hk L) H
  have hU : mulMat k U = mulMat k U' :=
    mulMat_congr (fun a ha => prefix_unitU_coeff hk L H crossing a ha)
  have hV : mulMat k V = mulMat k V' := by
    change mulMat k (H * U) = mulMat k (H * U')
    rw [mulMat_mul, mulMat_mul, hU]
  have h0 : constantCoeff U ≠ 0 := by
    change constantCoeff (unitU m L H) ≠ 0
    rw [constantCoeff_unitU L H zero_row]
    exact one_ne_zero
  have h0' : constantCoeff U' ≠ 0 := by
    change constantCoeff (unitU k (prefixBoard hk L) H) ≠ 0
    rw [constantCoeff_unitU]
    · exact one_ne_zero
    · intro j
      change L (prefixSeat hk 0) (prefixSeat hk j) = 0
      have hz : prefixSeat hk 0 = 0 := Fin.ext rfl
      rw [hz]
      exact zero_row _
  have hInv : mulMat k U⁻¹ = mulMat k U'⁻¹ := by
    calc
      mulMat k U⁻¹ = mulMat k U⁻¹ * (mulMat k U' * mulMat k U'⁻¹) := by
        rw [mulMat_mul_inv h0', Matrix.mul_one]
      _ = (mulMat k U⁻¹ * mulMat k U) * mulMat k U'⁻¹ := by rw [hU, Matrix.mul_assoc]
      _ = mulMat k U'⁻¹ := by rw [mulMat_inv_mul h0, Matrix.one_mul]
  have htri : ∀ i j : Fin (m + 1), (i : ℕ) ≤ k → k < (j : ℕ) →
      mulMat m U⁻¹ i j = 0 := by
    intro i j hi hj
    rw [mulMat_apply, ite_eq_right (by omega)]
  change prefixBoard hk (mulMat m U⁻¹ * L * mulMat m V) =
    mulMat k U'⁻¹ * prefixBoard hk L * mulMat k V'
  rw [Matrix.mul_assoc, prefixBoard_mul hk _ _ htri, prefixBoard_mul hk L _ crossing,
    prefix_mulMat, prefix_mulMat, hInv, hV, ← Matrix.mul_assoc]

/-- A proper height-one cut gives the required inverse crossing zero. -/
theorem proper_inverse_crossing {n k : ℕ} (P : Profile n)
    (hk : k < Prof.span P) (hcut : heightB P.cells k = 1)
    (i j : Fin (Prof.span P + 1)) (hi : (i : ℕ) ≤ k) (hj : k < (j : ℕ)) :
    Prof.properPaddedInverse P i j = 0 := by
  apply padded_inverse_crossing_zero (mulMat (Prof.span P) jtSeries)
    (Prof.properPaddedInverse P) (Finset.univ.image (Prof.properCol P))
    (Finset.univ.image (Prof.properRow P)) (Prof.isPaddedInverse_properPaddedInverse P)
  · intro a b hab
    rw [mulMat_apply, ite_eq_right (by omega)]
  · exact (cut_iff_heightB P hk).mpr hcut
  · exact hi
  · exact hj

/-- The actual gauged projection restricts to the projection of its actual
proper inverse prefix. -/
theorem proper_projection_prefix {n k : ℕ} (P : Profile n)
    (hk : k < Prof.span P) (hcut : heightB P.cells k = 1) :
    prefixBoard (Nat.le_of_lt hk)
      (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      projOp k (prefixBoard (Nat.le_of_lt hk) (Prof.properPaddedInverse P)) jtSeries := by
  apply prefix_projection (Nat.le_of_lt hk) (Prof.properPaddedInverse P) jtSeries
  · exact proper_inverse_crossing P hk hcut
  · exact (Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0
      (Prof.properPadded_zero_notMem P)

/-- Two actual projections have equal prefixes at their common height-one cut
if both selected prefix lists agree. -/
theorem proper_projection_prefix_eq {n n' k : ℕ} (P : Profile n) (Q : Profile n')
    (hp : k < Prof.span P) (hq : k < Prof.span Q)
    (hcutP : heightB P.cells k = 1) (hcutQ : heightB Q.cells k = 1)
    (hC : prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properCol P)) =
      prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properCol Q)))
    (hI : prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properRow P)) =
      prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properRow Q))) :
    prefixBoard (Nat.le_of_lt hp)
        (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      prefixBoard (Nat.le_of_lt hq)
        (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) := by
  rw [proper_projection_prefix P hp hcutP, proper_projection_prefix Q hq hcutQ,
    proper_inverse_prefix_eq P Q hp hq hcutP hcutQ hC hI]

/-- Under the same hypotheses, the actual `U` gauges agree coefficientwise
through the common cut. -/
theorem proper_unitU_prefix_eq {n n' k : ℕ} (P : Profile n) (Q : Profile n')
    (hp : k < Prof.span P) (hq : k < Prof.span Q)
    (hcutP : heightB P.cells k = 1) (hcutQ : heightB Q.cells k = 1)
    (hC : prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properCol P)) =
      prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properCol Q)))
    (hI : prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properRow P)) =
      prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properRow Q)))
    (a : ℕ) (ha : a ≤ k) :
    coeff a (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      coeff a (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) := by
  rw [prefix_unitU_coeff (Nat.le_of_lt hp) _ _ (proper_inverse_crossing P hp hcutP) a ha,
    prefix_unitU_coeff (Nat.le_of_lt hq) _ _ (proper_inverse_crossing Q hq hcutQ) a ha,
    proper_inverse_prefix_eq P Q hp hq hcutP hcutQ hC hI]

/-- The truncated `V` multiplication gauges also agree through the cut. -/
theorem proper_valueV_prefix_eq {n n' k : ℕ} (P : Profile n) (Q : Profile n')
    (hp : k < Prof.span P) (hq : k < Prof.span Q)
    (hcutP : heightB P.cells k = 1) (hcutQ : heightB Q.cells k = 1)
    (hC : prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properCol P)) =
      prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properCol Q)))
    (hI : prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properRow P)) =
      prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properRow Q))) :
    mulMat k (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      mulMat k (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) := by
  change mulMat k (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
    mulMat k (jtSeries * unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)
  rw [mulMat_mul, mulMat_mul]
  congr 1
  exact mulMat_congr (proper_unitU_prefix_eq P Q hp hq hcutP hcutQ hC hI)

/-- Matching actual boundary words through an interior prefix matches the
proper selected columns and rows on that prefix. -/
theorem proper_prefix_flags_eq_of_words {n n' k : ℕ} (P : Profile n) (Q : Profile n')
    (hp : k < Prof.span P) (hq : k < Prof.span Q)
    (hX : ∀ a ≤ k, wordX P.cells a = wordX Q.cells a)
    (hY : ∀ a ≤ k, wordY P.cells a = wordY Q.cells a) :
    prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properCol P)) =
        prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properCol Q)) ∧
      prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properRow P)) =
        prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properRow Q)) := by
  classical
  constructor <;> ext i
  · simp only [prefixSelection, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_properCol_iff]
    have hi : (i : ℕ) ≤ k := by have := i.isLt; omega
    have he : ((prefixSeat (Nat.le_of_lt hp) i : Fin (Prof.span P + 1)) : ℕ) = i := rfl
    have he' : ((prefixSeat (Nat.le_of_lt hq) i : Fin (Prof.span Q + 1)) : ℕ) = i := rfl
    rw [he, he', hY i hi]
    have hz : prefixSeat (Nat.le_of_lt hp) i = 0 ↔
        prefixSeat (Nat.le_of_lt hq) i = 0 := by
      constructor
      · intro h
        apply Fin.ext
        have hv := congrArg (fun z : Fin (Prof.span P + 1) => z.val) h
        simpa only [he, he', Fin.val_zero] using hv
      · intro h
        apply Fin.ext
        have hv := congrArg (fun z : Fin (Prof.span Q + 1) => z.val) h
        simpa only [he, he', Fin.val_zero] using hv
    exact and_congr_right (fun _ => not_congr hz)
  · simp only [prefixSelection, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_properRow_iff]
    have hi : (i : ℕ) ≤ k := by have := i.isLt; omega
    have he : ((prefixSeat (Nat.le_of_lt hp) i : Fin (Prof.span P + 1)) : ℕ) = i := rfl
    have he' : ((prefixSeat (Nat.le_of_lt hq) i : Fin (Prof.span Q + 1)) : ℕ) = i := rfl
    rw [he, he', hX i hi]
    have hpne : prefixSeat (Nat.le_of_lt hp) i ≠ Fin.last (Prof.span P) := by
      intro h
      have heq := congrArg Fin.val h
      simp only [Fin.val_last] at heq
      omega
    have hqne : prefixSeat (Nat.le_of_lt hq) i ≠ Fin.last (Prof.span Q) := by
      intro h
      have heq := congrArg Fin.val h
      simp only [Fin.val_last] at heq
      omega
    simp [hpne, hqne]

/-- Include the finite interval `[a,b]` in an operator board. -/
def intervalSeat {a b m : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    Fin (b - a + 1) ↪ Fin (m + 1) where
  toFun i := ⟨a + i, by have := i.isLt; omega⟩
  inj' := fun _ _ h => by
    apply Fin.ext
    have hh := congrArg (fun z : Fin (m + 1) => z.val) h
    change a + _ = a + _ at hh
    omega

/-- The selected seats of the interval crop. -/
def intervalSelection {a b m : ℕ} (hab : a ≤ b) (hbm : b ≤ m)
    (S : Finset (Fin (m + 1))) : Finset (Fin (b - a + 1)) :=
  Finset.univ.filter fun i => intervalSeat hab hbm i ∈ S

/-- The actual square block on `[a,b]`. -/
def intervalBoard {K : Type*} {a b m : ℕ} (hab : a ≤ b) (hbm : b ≤ m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (b - a + 1)) (Fin (b - a + 1)) K :=
  L.submatrix (intervalSeat hab hbm) (intervalSeat hab hbm)

private theorem sum_interval_selection {K : Type*} [AddCommMonoid K] {a b m : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) (S : Finset (Fin (m + 1))) (f : Fin (m + 1) → K) :
    (∑ i ∈ intervalSelection hab hbm S, f (intervalSeat hab hbm i)) =
      ∑ i ∈ S.filter (fun i : Fin (m + 1) => a ≤ (i : ℕ) ∧ (i : ℕ) ≤ b), f i := by
  classical
  apply Finset.sum_bij (fun i _ => intervalSeat hab hbm i)
  · intro i hi
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ?_⟩
    have := i.isLt
    change a ≤ a + (i : ℕ) ∧ a + (i : ℕ) ≤ b
    omega
  · intro i _ j _ he
    exact (intervalSeat hab hbm).injective he
  · intro i hi
    obtain ⟨hs, hlo, hhi⟩ := Finset.mem_filter.mp hi
    let j : Fin (b - a + 1) := ⟨(i : ℕ) - a, by omega⟩
    have hj : intervalSeat hab hbm j = i := by
      apply Fin.ext
      change a + ((i : ℕ) - a) = i
      omega
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
    rwa [hj]
  · intro i _
    rfl

/-- A padded inverse restricted between two upper-right cuts is the padded
inverse of the interval square, retaining its original selected flags. -/
theorem padded_inverse_interval {K : Type*} [Field K] {a b m : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ m)
    (M L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (C I : Finset (Fin (m + 1))) (hL : IsPaddedInverse M L C I)
    (lower : ∀ i j : Fin (m + 1), (i : ℕ) < j → M i j = 0)
    (leftCut : (I.filter fun i : Fin (m + 1) => (i : ℕ) ≤ a - 1).card =
      (C.filter fun i : Fin (m + 1) => (i : ℕ) ≤ a - 1).card)
    (rightCut : (I.filter fun i : Fin (m + 1) => (i : ℕ) ≤ b).card =
      (C.filter fun i : Fin (m + 1) => (i : ℕ) ≤ b).card) :
    IsPaddedInverse (intervalBoard hab hbm M) (intervalBoard hab hbm L)
      (intervalSelection hab hbm C) (intervalSelection hab hbm I) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    have hc' : intervalSeat hab hbm c ∉ C := by simpa [intervalSelection] using hc
    exact hL.row_eq_zero _ hc' _
  · intro c i hi
    have hi' : intervalSeat hab hbm i ∉ I := by simpa [intervalSelection] using hi
    exact hL.col_eq_zero _ _ hi'
  · intro c hc c' hc'
    have hc0 : intervalSeat hab hbm c ∈ C := (Finset.mem_filter.mp hc).2
    have hc0' : intervalSeat hab hbm c' ∈ C := (Finset.mem_filter.mp hc').2
    change (∑ i ∈ intervalSelection hab hbm I, L (intervalSeat hab hbm c)
      (intervalSeat hab hbm i) * M (intervalSeat hab hbm i) (intervalSeat hab hbm c')) =
      if c = c' then 1 else 0
    rw [sum_interval_selection hab hbm I
      (fun z => L (intervalSeat hab hbm c) z * M z (intervalSeat hab hbm c'))]
    have hsum : (∑ i ∈ I.filter (fun i : Fin (m + 1) => a ≤ (i : ℕ) ∧ (i : ℕ) ≤ b),
        L (intervalSeat hab hbm c) i * M i (intervalSeat hab hbm c')) =
        ∑ i ∈ I, L (intervalSeat hab hbm c) i * M i (intervalSeat hab hbm c') := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hnot
      have hout : (i : ℕ) < a ∨ b < (i : ℕ) := by
        have : ¬ (a ≤ (i : ℕ) ∧ (i : ℕ) ≤ b) :=
          fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
        omega
      rcases hout with hlo | hhi
      · rw [lower _ _ (by change (i : ℕ) < a + (c' : ℕ); omega), mul_zero]
      · have hcval : (intervalSeat hab hbm c : ℕ) ≤ b := by
          change a + (c : ℕ) ≤ b
          have := c.isLt
          omega
        rw [padded_inverse_cut hL lower rightCut hc0 hcval hi hhi, zero_mul]
    rw [hsum, hL.left _ hc0 _ hc0']
    congr 1
    exact propext (intervalSeat hab hbm).injective.eq_iff
  · intro i hi i' hi'
    have hi0 : intervalSeat hab hbm i ∈ I := (Finset.mem_filter.mp hi).2
    have hi0' : intervalSeat hab hbm i' ∈ I := (Finset.mem_filter.mp hi').2
    change (∑ c ∈ intervalSelection hab hbm C, M (intervalSeat hab hbm i)
      (intervalSeat hab hbm c) * L (intervalSeat hab hbm c) (intervalSeat hab hbm i')) =
      if i = i' then 1 else 0
    rw [sum_interval_selection hab hbm C
      (fun z => M (intervalSeat hab hbm i) z * L z (intervalSeat hab hbm i'))]
    have hsum : (∑ c ∈ C.filter (fun c : Fin (m + 1) => a ≤ (c : ℕ) ∧ (c : ℕ) ≤ b),
        M (intervalSeat hab hbm i) c * L c (intervalSeat hab hbm i')) =
        ∑ c ∈ C, M (intervalSeat hab hbm i) c * L c (intervalSeat hab hbm i') := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c hc hnot
      have hout : (c : ℕ) < a ∨ b < (c : ℕ) := by
        have : ¬ (a ≤ (c : ℕ) ∧ (c : ℕ) ≤ b) :=
          fun h => hnot (Finset.mem_filter.mpr ⟨hc, h⟩)
        omega
      rcases hout with hlo | hhi
      · have hi'val : a - 1 < (intervalSeat hab hbm i' : ℕ) := by
          change a - 1 < a + (i' : ℕ)
          omega
        rw [padded_inverse_cut hL lower leftCut hc (by omega) hi0' hi'val, mul_zero]
      · rw [lower _ _ (by
          have := i.isLt
          change a + (i : ℕ) < (c : ℕ)
          omega), zero_mul]
    rw [hsum, hL.right _ hi0 _ hi0']
    congr 1
    exact propext (intervalSeat hab hbm).injective.eq_iff

/-- A Toeplitz multiplication matrix restricted to an interval is the
multiplication matrix on its relative coordinates. -/
theorem interval_mulMat {K : Type*} [Field K] {a b m : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) (H : K⟦X⟧) :
    intervalBoard hab hbm (mulMat m H) = mulMat (b - a) H := by
  ext i j
  simp only [intervalBoard, Matrix.submatrix_apply, mulMat_apply]
  change (if a + (j : ℕ) ≤ a + i then coeff ((a + (i : ℕ)) - (a + j)) H else 0) =
    if (j : ℕ) ≤ i then coeff ((i : ℕ) - j) H else 0
  have he : a + (i : ℕ) - (a + (j : ℕ)) = (i : ℕ) - j := by omega
  simp [he]

/-- The actual proper inverse restricts to the interval between two
height-one cuts. -/
theorem proper_inverse_interval {n a b : ℕ} (P : Profile n)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells b = 1) :
    IsPaddedInverse (mulMat (b - a) jtSeries)
      (intervalBoard hab (Nat.le_of_lt hb) (Prof.properPaddedInverse P))
      (intervalSelection hab (Nat.le_of_lt hb) (Finset.univ.image (Prof.properCol P)))
      (intervalSelection hab (Nat.le_of_lt hb) (Finset.univ.image (Prof.properRow P))) := by
  have hlower : ∀ i j : Fin (Prof.span P + 1), (i : ℕ) < j →
      mulMat (Prof.span P) jtSeries i j = 0 := by
    intro i j hij
    rw [mulMat_apply, ite_eq_right (by omega)]
  have h := padded_inverse_interval ha hab (Nat.le_of_lt hb)
    (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P)
    (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
    (Prof.isPaddedInverse_properPaddedInverse P) hlower
    ((cut_iff_heightB P (by omega)).mpr hleft)
    ((cut_iff_heightB P hb).mpr hright)
  rw [interval_mulMat] at h
  exact h

/-- A local profile with the same interval words has exactly the full flags
selected by the interval of the global proper square. -/
theorem interval_flags_eq_local_full {n n' a b : ℕ} (P : Profile n) (Q : Profile n')
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Prof.span P)
    (hspan : Prof.span Q = b - a)
    (hX : ∀ t ≤ b - a, wordX Q.cells t = wordX P.cells (a + t))
    (hY : ∀ t ≤ b - a, wordY Q.cells t = wordY P.cells (a + t)) :
    (∀ i : Fin (b - a + 1),
      i ∈ intervalSelection hab (Nat.le_of_lt hb) (Finset.univ.image (Prof.properCol P)) ↔
        Fin.cast (congrArg (· + 1) hspan.symm) i ∈ Finset.univ.image (Prof.colIdx Q)) ∧
    (∀ i : Fin (b - a + 1),
      i ∈ intervalSelection hab (Nat.le_of_lt hb) (Finset.univ.image (Prof.properRow P)) ↔
        Fin.cast (congrArg (· + 1) hspan.symm) i ∈ Finset.univ.image (Prof.rowIdx Q)) := by
  classical
  constructor
  · intro i
    rw [Prof.image_colIdx_eq_wordY]
    simp only [intervalSelection, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_properCol_iff, Fin.val_cast]
    have hi : (i : ℕ) ≤ b - a := by have := i.isLt; omega
    have he : ((intervalSeat hab (Nat.le_of_lt hb) i : Fin (Prof.span P + 1)) : ℕ) =
        a + (i : ℕ) := rfl
    have hn : intervalSeat hab (Nat.le_of_lt hb) i ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero, he] at hv
      omega
    rw [he, ← hY i hi]
    simp [hn]
  · intro i
    rw [Prof.image_rowIdx_eq_wordX]
    simp only [intervalSelection, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_properRow_iff, Fin.val_cast]
    have hi : (i : ℕ) ≤ b - a := by have := i.isLt; omega
    have he : ((intervalSeat hab (Nat.le_of_lt hb) i : Fin (Prof.span P + 1)) : ℕ) =
        a + (i : ℕ) := rfl
    have hn : intervalSeat hab (Nat.le_of_lt hb) i ≠ Fin.last (Prof.span P) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_last, he] at hv
      omega
    rw [he, ← hX i hi]
    simp [hn]

/-- Uniqueness compares padded inverses even when their matrix sizes are
presented by propositionally equal natural numbers. -/
private theorem interval_inverse_transport_unique {d e : ℕ} (he : e = d)
    (L : Matrix (Fin (d + 1)) (Fin (d + 1)) LambdaField)
    (L' : Matrix (Fin (e + 1)) (Fin (e + 1)) LambdaField)
    (C I : Finset (Fin (d + 1))) (C' I' : Finset (Fin (e + 1)))
    (hL : IsPaddedInverse (mulMat d jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat e jtSeries) L' C' I')
    (hc : ∀ i : Fin (d + 1), i ∈ C ↔ Fin.cast (congrArg (· + 1) he.symm) i ∈ C')
    (hi : ∀ i : Fin (d + 1), i ∈ I ↔ Fin.cast (congrArg (· + 1) he.symm) i ∈ I') :
    L = he ▸ L' := by
  subst e
  have hC : C = C' := Finset.ext fun i => by simpa using hc i
  have hI : I = I' := Finset.ext fun i => by simpa using hi i
  subst C
  subst I
  exact hL.unique hL'

/-- The actual proper interval inverse is the full padded inverse of the
connected local profile with the corresponding closed words. -/
theorem proper_interval_eq_local_full {n n' a b : ℕ} (P : Profile n) (Q : Profile n')
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells b = 1)
    (hspan : Prof.span Q = b - a)
    (hX : ∀ t ≤ b - a, wordX Q.cells t = wordX P.cells (a + t))
    (hY : ∀ t ≤ b - a, wordY Q.cells t = wordY P.cells (a + t)) :
    intervalBoard hab (Nat.le_of_lt hb) (Prof.properPaddedInverse P) =
      hspan ▸ Prof.fullPaddedInverse Q := by
  have h := Prof.isPaddedInverse_fullPaddedInverse Q
  rw [← Prof.image_colIdx Q, ← Prof.image_rowIdx Q] at h
  obtain ⟨hc, hi⟩ := interval_flags_eq_local_full P Q ha hab hb hspan hX hY
  exact interval_inverse_transport_unique hspan _ _ _ _ _ _
    (proper_inverse_interval P ha hab hb hleft hright) h hc hi

private theorem cast_full_corner {m m' : ℕ} (h : m = m')
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    (h ▸ L) 0 (Fin.last m') = L 0 (Fin.last m) := by
  subst m'
  rfl

/-- The endpoint entry of a positive-component interval is the reciprocal
terminal monic of that actual connected component. -/
theorem proper_interval_terminal_corner {n a b : ℕ} (P : Profile n)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells b = 1)
    (B : Diagram) (hB : IsConnectedSkew B) (hspanB : span B = b - a)
    (hword : ∀ t, t ≤ b - a →
      wordX B t = wordX P.cells (a + t) ∧ wordY B t = wordY P.cells (a + t)) :
    IsTerminalCorner (b - a)
      (Prof.properPaddedInverse P ⟨a, by omega⟩ ⟨b, by omega⟩) := by
  let Q := (cellProfile B).2
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  have hsCells : span Q.cells = span B := by
    simpa only [SkewGluing.span_translate] using (congrArg span hv).symm
  have hsQ : Prof.span Q = span Q.cells := by
    simpa [Prof.span] using (congrArg Int.toNat Q.span_cells).symm
  have hs : Prof.span Q = b - a := hsQ.trans (hsCells.trans hspanB)
  have hx : ∀ t ≤ b - a, wordX Q.cells t = wordX P.cells (a + t) := by
    intro t ht
    have hw := (hword t ht).1
    rw [hv, SkewRestorationClock.Operators.wordX_translate v Q.isConnectedSkew_cells] at hw
    exact hw
  have hy : ∀ t ≤ b - a, wordY Q.cells t = wordY P.cells (a + t) := by
    intro t ht
    have hw := (hword t ht).2
    rw [hv, SkewRestorationClock.Operators.wordY_translate v Q.isConnectedSkew_cells] at hw
    exact hw
  refine ⟨(cellProfile B).1, Q, hs, ?_⟩
  have he := congrArg (fun L : Matrix (Fin (b - a + 1)) (Fin (b - a + 1)) LambdaField =>
    L 0 (Fin.last (b - a))) (proper_interval_eq_local_full P Q ha hab hb hleft hright hs hx hy)
  rw [cast_full_corner, full_inverse_extreme_entry] at he
  have ha0 : intervalSeat hab (Nat.le_of_lt hb) 0 = (⟨a, by omega⟩ : Fin (Prof.span P + 1)) :=
    Fin.ext (by change a + 0 = a; simp)
  have hb0 : intervalSeat hab (Nat.le_of_lt hb) (Fin.last (b - a)) =
      (⟨b, by omega⟩ : Fin (Prof.span P + 1)) := Fin.ext (by
    change a + (b - a) = b
    omega)
  change Prof.properPaddedInverse P (intervalSeat hab (Nat.le_of_lt hb) 0)
    (intervalSeat hab (Nat.le_of_lt hb) (Fin.last (b - a))) = _ at he
  rw [ha0, hb0] at he
  exact he

/-- Every nonzero upper crossing has an enclosing positive component whose
endpoint is the reciprocal terminal monic of a connected profile. -/
theorem proper_entry_enclosed_by_terminal_corner {n : ℕ} (P : Profile n)
    {r c : Fin (Prof.span P + 1)} (hr : 0 < (r : ℕ)) (hrc : r < c)
    (hc : (c : ℕ) < Prof.span P)
    (hne : projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries r c ≠ 0) :
    ∃ a b, ∃ (hab : a ≤ b), ∃ (hb : b < Prof.span P),
      0 < a ∧ a ≤ (r : ℕ) ∧ (c : ℕ) ≤ b ∧
      IsTerminalCorner (b - a)
        (Prof.properPaddedInverse P ⟨a, by omega⟩ ⟨b, by omega⟩) := by
  obtain ⟨a, b, ha, har, hcb, hb, hleft, hright, _, B, hB, hspan, hword⟩ :=
    proper_entry_positive_component P hr hrc hc hne
  have hab : a ≤ b := by have := Fin.lt_def.mp hrc; omega
  exact ⟨a, b, hab, hb, ha, har, hcb,
    proper_interval_terminal_corner P ha hab hb hleft hright B hB hspan hword⟩

/-- The interval of the product of two matrices with the requisite upper cuts is the product
of their intervals. -/
private theorem intervalBoard_mul {K : Type*} [Field K] {a b m : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (right : ∀ i j : Fin (m + 1), i.val ≤ b → b < j.val → X i j = 0)
    (left : ∀ i j : Fin (m + 1), i.val < a → a ≤ j.val → Y i j = 0) :
    intervalBoard hab hbm (X * Y) = intervalBoard hab hbm X * intervalBoard hab hbm Y := by
  classical
  ext i j
  let x := intervalSeat hab hbm i
  let y := intervalSeat hab hbm j
  have hx : x.val ≤ b := by change a + i.val ≤ b; omega
  have hy : a ≤ y.val := by change a ≤ a + j.val; omega
  let f := fun k => X x k * Y k y
  have hr : intervalSelection hab hbm (Finset.univ : Finset (Fin (m + 1))) = Finset.univ := by
    simp [intervalSelection]
  change (∑ k : Fin (m + 1), f k) = ∑ k : Fin (b - a + 1), f (intervalSeat hab hbm k)
  have he := sum_interval_selection hab hbm (Finset.univ : Finset (Fin (m + 1))) f
  rw [hr] at he
  rw [he]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hn
  have hout : k.val < a ∨ b < k.val := by
    by_contra! h
    exact hn (Finset.mem_filter.mpr ⟨hk, h⟩)
  rcases hout with hlo | hhi
  · exact mul_eq_zero.mpr (Or.inr (left k y hlo hy))
  · exact mul_eq_zero.mpr (Or.inl (right x k hx hhi))

/-- Crop the actual gauged projection between two cuts. The gauges remain those of the whole
reading, so the same Toeplitz factors apply to any interval of this length. -/
theorem proper_interval_projection {n a b : ℕ} (P : Profile n) (ha : 0 < a) (hab : a ≤ b)
    (hb : b < Prof.span P) (hleft : heightB P.cells (a - 1) = 1)
    (hright : heightB P.cells b = 1) :
    let m := Prof.span P
    let L := Prof.properPaddedInverse P
    let U := unitU m L jtSeries
    let V := valueV m L jtSeries
    intervalBoard hab hb.le (projOp m L jtSeries) =
      mulMat (b - a) U⁻¹ * intervalBoard hab hb.le L * mulMat (b - a) V := by
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let U := unitU m L jtSeries
  let V := valueV m L jtSeries
  let A := mulMat m U⁻¹
  have lower (H : LambdaField⟦X⟧) (i j : Fin (m + 1)) (hij : i.val < j.val) :
      mulMat m H i j = 0 := by rw [mulMat_apply, ite_eq_right (by omega)]
  have hAL (i j : Fin (m + 1)) (hi : i.val ≤ b) (hj : b < j.val) : (A * L) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val ≤ b
    · have hz : L k j = 0 := proper_inverse_crossing P hb hright k j hk hj
      rw [hz, mul_zero]
    · rw [show A i k = 0 from lower _ _ _ (by omega), zero_mul]
  change intervalBoard hab hb.le (projOp m L jtSeries) =
    mulMat (b - a) U⁻¹ * intervalBoard hab hb.le L * mulMat (b - a) V
  rw [projOp_eq, intervalBoard_mul hab hb.le _ _ hAL (fun i j hi hj => lower _ _ _ (by omega)),
    intervalBoard_mul hab hb.le A L (fun i j hi hj => lower _ _ _ (by omega))
      (fun i j hi hj => proper_inverse_crossing P (by omega) hleft i j (by omega) (by omega)),
    interval_mulMat, interval_mulMat]

private theorem proper_interval_projection_congr {n a b c d : ℕ} (P : Profile n)
    (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b) (hcd : c ≤ d)
    (hb : b < Prof.span P) (hd : d < Prof.span P)
    (ha' : heightB P.cells (a - 1) = 1) (hb' : heightB P.cells b = 1)
    (hc' : heightB P.cells (c - 1) = 1) (hd' : heightB P.cells d = 1)
    (hlen : d - c = b - a)
    (words : ∀ j ≤ b - a, wordX P.cells (a + j) = wordX P.cells (c + j) ∧
      wordY P.cells (a + j) = wordY P.cells (c + j)) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    intervalBoard hab hb.le Q = hlen ▸ intervalBoard hcd hd.le Q := by
  let L := Prof.properPaddedInverse P
  have hcMatch (j : Fin (b - a + 1)) :
      j ∈ intervalSelection hab hb.le (Finset.univ.image (Prof.properCol P)) ↔
        Fin.cast (congrArg (· + 1) hlen.symm) j ∈
          intervalSelection hcd hd.le (Finset.univ.image (Prof.properCol P)) := by
    simp only [intervalSelection, Finset.mem_filter, Finset.mem_univ, true_and, mem_properCol_iff]
    have ha0 : intervalSeat hab hb.le j ≠ 0 := fun e => by
      have he := congrArg Fin.val e
      change a + j.val = 0 at he
      omega
    have hc0 : intervalSeat hcd hd.le (Fin.cast (congrArg (· + 1) hlen.symm) j) ≠ 0 := fun e => by
      have he := congrArg Fin.val e
      change c + j.val = 0 at he
      omega
    have he : wordY P.cells (a + j.val) = 1 ↔ wordY P.cells (c + j.val) = 1 := by
      rw [(words j.val (by omega)).2]
    exact and_congr he (iff_of_true ha0 hc0)
  have hrMatch (j : Fin (b - a + 1)) :
      j ∈ intervalSelection hab hb.le (Finset.univ.image (Prof.properRow P)) ↔
        Fin.cast (congrArg (· + 1) hlen.symm) j ∈
          intervalSelection hcd hd.le (Finset.univ.image (Prof.properRow P)) := by
    simp only [intervalSelection, Finset.mem_filter, Finset.mem_univ, true_and, mem_properRow_iff]
    have hab' : intervalSeat hab hb.le j ≠ Fin.last (Prof.span P) := fun e => by
      have he := congrArg Fin.val e
      change a + j.val = Prof.span P at he
      omega
    have hcd' : intervalSeat hcd hd.le (Fin.cast (congrArg (· + 1) hlen.symm) j) ≠
        Fin.last (Prof.span P) := fun e => by
      have he := congrArg Fin.val e
      change c + j.val = Prof.span P at he
      omega
    have he : wordX P.cells (a + j.val) = 1 ↔ wordX P.cells (c + j.val) = 1 := by
      rw [(words j.val (by omega)).1]
    exact and_congr he (iff_of_true hab' hcd')
  have hL : intervalBoard hab hb.le L = hlen ▸ intervalBoard hcd hd.le L :=
    interval_inverse_transport_unique hlen _ _ _ _ _ _
      (proper_inverse_interval P ha hab hb ha' hb')
      (proper_inverse_interval P hc hcd hd hc' hd') hcMatch hrMatch
  have cast_mul {r s : ℕ} (e : s = r) (A : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (U V : LambdaField⟦X⟧) :
      (e ▸ (mulMat s U * A * mulMat s V)) = mulMat r U * (e ▸ A) * mulMat r V := by
    subst s
    rfl
  dsimp only
  rw [proper_interval_projection P ha hab hb ha' hb',
    proper_interval_projection P hc hcd hd hc' hd', cast_mul, hL]

/-- Equal boundary words on two height-one cut intervals in the same directed reading give
equal actual gauged projection blocks. -/
theorem proper_cut_blocks_eq_of_words {n a c ℓ : ℕ} (P : Profile n)
    (ha : 0 < a) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hb : a + ℓ ≤ Prof.span P) (hd : c + ℓ ≤ Prof.span P)
    (ha' : heightB P.cells (a - 1) = 1) (hb' : heightB P.cells (a + ℓ - 1) = 1)
    (hc' : heightB P.cells (c - 1) = 1) (hd' : heightB P.cells (c + ℓ - 1) = 1)
    (words : ∀ j < ℓ, wordX P.cells (a + j) = wordX P.cells (c + j) ∧
      wordY P.cells (a + j) = wordY P.cells (c + j)) :
    ∀ i j : Fin ℓ, projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
      ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩ =
        projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
          ⟨c + i.val, by omega⟩ ⟨c + j.val, by omega⟩ := by
  have hr : c + ℓ - 1 - c = a + ℓ - 1 - a := by omega
  have h := proper_interval_projection_congr P ha hc (by omega : a ≤ a + ℓ - 1)
    (by omega : c ≤ c + ℓ - 1) (by omega) (by omega) ha' hb' hc' hd' hr
    (fun j hj => words j (by omega))
  intro i j
  have he := congrArg (fun X : Matrix (Fin (a + ℓ - 1 - a + 1)) _ LambdaField =>
    X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) h
  simp only [intervalBoard, Matrix.submatrix_apply, intervalSeat] at he
  have cast_apply {r s : ℕ} (e : s = r) (X : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (i j : Fin (r + 1)) :
      (e ▸ X) i j = X (Fin.cast (congrArg (· + 1) e.symm) i)
        (Fin.cast (congrArg (· + 1) e.symm) j) := by
    subst s
    rfl
  rw [cast_apply] at he
  exact he

/-- The actual self variation on a cut interval is the compression of the proper motion.
The driver is the full projected input, not a truncated input on the interval. -/
theorem proper_interval_motion {n a b : ℕ} (P : Profile n) (f : LambdaField⟦X⟧)
    (hf : coeff 0 f = 0) (ha : 0 < a) (hab : a ≤ b) (hb : b < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells b = 1) :
    let m := Prof.span P
    let L := Prof.properPaddedInverse P
    let Q := projOp m L jtSeries
    let B := intervalBoard hab hb.le Q
    let A := mulMat (b - a) (projSeries m L jtSeries f)
    intervalBoard hab hb.le (matD (properDirection m f) Q) =
      A * B - B * A + B * mulMat (b - a) f * (1 - B) := by
  classical
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let Q := projOp m L jtSeries
  let u := projSeries m L jtSeries f
  let A := mulMat m u
  let F := mulMat m f
  let B := intervalBoard hab hb.le Q
  have lower (H : LambdaField⟦X⟧) (i j : Fin (m + 1)) (h : i.val < j.val) :
      mulMat m H i j = 0 := by rw [mulMat_apply, ite_eq_right (by omega)]
  have qL (i j : Fin (m + 1)) (hi : i.val < a) (hj : a ≤ j.val) : Q i j = 0 :=
    proper_proj_crossing_zero P (p := a - 1) (by omega) hleft (by omega) (by omega)
  have qR (i j : Fin (m + 1)) (hi : i.val ≤ b) (hj : b < j.val) : Q i j = 0 :=
    proper_proj_crossing_zero P hb hright hi hj
  have qfR (i j : Fin (m + 1)) (hi : i.val ≤ b) (hj : b < j.val) : (Q * F) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val ≤ b
    · rw [show F k j = 0 from lower _ _ _ (by omega), mul_zero]
    · rw [qR i k hi (by omega), zero_mul]
  have qCompL (i j : Fin (m + 1)) (hi : i.val < a) (hj : a ≤ j.val) : (1 - Q) i j = 0 := by
    have hne : i ≠ j := fun h => by rw [h] at hi; omega
    simp [Matrix.sub_apply, hne, qL i j hi hj]
  have hComp : intervalBoard hab hb.le (1 - Q) = 1 - B := by
    ext i j
    have hdiag : intervalSeat hab hb.le i = intervalSeat hab hb.le j ↔ i = j :=
      (intervalSeat hab hb.le).injective.eq_iff
    simp only [intervalBoard, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, hdiag, B]
  have h := (proper_motion_of_positive_direction P f hf).2
  change matD (properDirection m f) Q = A * Q - Q * A + Q * F * (1 - Q) at h
  change intervalBoard hab hb.le (matD (properDirection m f) Q) =
    mulMat (b - a) u * B - B * mulMat (b - a) u + B * mulMat (b - a) f * (1 - B)
  rw [h]
  change (intervalBoard hab hb.le (A * Q) - intervalBoard hab hb.le (Q * A) +
      intervalBoard hab hb.le ((Q * F) * (1 - Q))) = _
  rw [intervalBoard_mul hab hb.le A Q (fun i j hi hj => lower _ _ _ (by omega)) qL,
    intervalBoard_mul hab hb.le Q A qR (fun i j hi hj => lower _ _ _ (by omega)),
    intervalBoard_mul hab hb.le (Q * F) (1 - Q) qfR qCompL,
    intervalBoard_mul hab hb.le Q F qR (fun i j hi hj => lower _ _ _ (by omega)), hComp]
  unfold A F B
  rw [interval_mulMat, interval_mulMat]

/-- Compression at both cuts preserves the idempotence of the proper projection. -/
theorem proper_interval_projection_idempotent {n a b : ℕ} (P : Profile n)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells b = 1) :
    let B := intervalBoard hab hb.le (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    B * B = B := by
  let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  change intervalBoard hab hb.le Q * intervalBoard hab hb.le Q = intervalBoard hab hb.le Q
  rw [← intervalBoard_mul hab hb.le Q Q
    (fun i j hi hj => proper_proj_crossing_zero P hb hright hi hj)
    (fun i j hi hj => proper_proj_crossing_zero P (by omega) hleft (by omega) (by omega))]
  exact congrArg (intervalBoard hab hb.le) (proper_projection_idempotent P)

end SkewRestorationTensor
