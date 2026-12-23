/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildGauge
import SkewRestorationBash.SameChildMatrix

/-!
# Whole-scale native stencil through the shared actual child

The original and auxiliary readings have one shared complete residue
inverse. Both true outer cuts are kept, and the relative gauge is obtained
from their native factorizations. Only the tested reference actions are
used; the child is not assumed cut at the internal stencil boundaries.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

/-- The certified occurrence of the same full child in a residue reading.
The local flag lists include the actual initial column and terminal row;
the two cut predicates concern the complete ambient flag lists. -/
structure ResidueChildWindow {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (N d : ℕ) (I J : Type*)
    [Fintype I] [Fintype J] [DecidableEq I]
    (childRows childCols : J ↪ Fin d) where
  start : ℕ
  fits : start + d ≤ N
  rows : I ↪ Fin N
  cols : I ↪ Fin N
  inverse : Matrix I I (OtherField c.top)
  raw_mul_inverse : (residuePhysicalRawMatrix c N).submatrix rows cols * inverse = 1
  inverse_mul_raw : inverse * (residuePhysicalRawMatrix c N).submatrix rows cols = 1
  first_cut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) start
  last_cut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (start + d)
  index : J ↪ I
  index_range : ∀ i, (start ≤ (rows i).val ∧ (rows i).val < start + d) ↔ i ∈ Set.range index
  row_at : ∀ j, strideWindow fits (childRows j) = rows (index j)
  col_at : ∀ j, strideWindow fits (childCols j) = cols (index j)

namespace ResidueChildWindow

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
variable {c : SelectedCoordinate Y hY} {N d : ℕ} {I J : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] {r s : J ↪ Fin d}

/-- The entire ambient embedded negative inverse. -/
noncomputable def negative (W : ResidueChildWindow c N d I J r s) :
    Matrix (Fin N) (Fin N) (OtherField c.top) :=
  embeddedNegativeInverse W.rows W.cols W.inverse

/-- The inverse on the actual original child labels in this occurrence. -/
noncomputable def childInverse (W : ResidueChildWindow c N d I J r s) :
    Matrix J J (OtherField c.top) := W.inverse.submatrix W.index W.index

/-- The two genuine exterior cuts survive on the embedded inverse. -/
theorem negative_cuts (W : ResidueChildWindow c N d I J r s) :
    HasPhysicalInverseCut W.negative W.start ∧ HasPhysicalInverseCut W.negative (W.start + d) :=
  ⟨residue_embedded_inverse_has_cut c W.rows W.cols W.inverse _ W.first_cut
    W.raw_mul_inverse W.inverse_mul_raw,
   residue_embedded_inverse_has_cut c W.rows W.cols W.inverse _ W.last_cut
    W.raw_mul_inverse W.inverse_mul_raw⟩

/-- The entire window is the actual full embedded child and has both inverse
laws in the same selected residue. -/
theorem child_receipt [DecidableEq J] (W : ResidueChildWindow c N d I J r s) :
    let H := (residuePhysicalRawMatrix c d).submatrix r s
    H * W.childInverse = 1 ∧ W.childInverse * H = 1 ∧
      W.negative.submatrix (strideWindow W.fits) (strideWindow W.fits) =
        embeddedNegativeInverse r s W.childInverse :=
  residue_actual_full_child_inverse_window c W.fits W.rows W.cols r s W.index W.inverse
    W.raw_mul_inverse W.inverse_mul_raw W.first_cut W.last_cut W.index_range W.row_at W.col_at

end ResidueChildWindow

/-- The full ambient action in the original residue agrees with the native
row probe through the tested band. The original and auxiliary readings use
the same full embedded child inverse by their certified literal windows.
The only tests on the reference are its action on the actual input and on
positive grid shifts of it; the auxiliary's internal bands need not be cut. -/
theorem whole_same_child_native_stencil
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {N M d p lo driver cut : ℕ} {I I₀ J : Type*}
    [Fintype I] [Fintype I₀] [Fintype J] [DecidableEq I] [DecidableEq I₀] [DecidableEq J]
    (r s : J ↪ Fin (d + 1))
    (W : ResidueChildWindow c N (d + 1) I J r s)
    (Wref : ResidueChildWindow c M (d + 1) I₀ J r s)
    (G : (Matrix (Fin N) (Fin N) (OtherField c.top))ˣ)
    (Gref : (Matrix (Fin M) (Fin M) (OtherField c.top))ˣ)
    (hG : (↑G : Matrix (Fin N) (Fin N) (OtherField c.top)).IsLowerTriangular)
    (hR : (↑Gref : Matrix (Fin M) (Fin M) (OtherField c.top)).IsLowerTriangular)
    (Gprobe : (Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top))ˣ)
    (a b : ℕ → OtherField c.top) (ha : a 0 = 1) (hb : b 0 = 1)
    (hag : NativeGridSupported p a) (hbg : NativeGridSupported p b)
    (hGa : regularWindowGauge W.fits G hG = Gprobe * toeplitzGaugeUnit (d + 1) ha)
    (hGb : regularWindowGauge Wref.fits Gref hR = Gprobe * toeplitzGaugeUnit (d + 1) hb)
    (Qprobe : Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top))
    (v : Fin N → OtherField c.top) (hinput : ∀ j, j.val < W.start → v j = 0)
    (hwidth : cut ≤ lo + p) (hlo : lo ≤ driver) (hlo' : lo ≤ cut)
    (hleft : HasPhysicalInverseCut Qprobe lo) (hright : HasPhysicalInverseCut Qprobe cut)
    (hv : ∀ j : Fin (d + 1), j.val < driver → (v ∘ strideWindow W.fits) j = 0) :
    let localInput := v ∘ strideWindow W.fits
    let Qref := (normalizedInverse Gref Wref.negative).submatrix
      (strideWindow Wref.fits) (strideWindow Wref.fits)
    (∀ i : Fin (d + 1), i.val < cut → (Qref *ᵥ localInput) i = (Qprobe *ᵥ localInput) i) →
    (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val < cut →
      (Qref *ᵥ (ordinaryStrideShift (OtherField c.top) (d + 1) q *ᵥ localInput)) i =
        (Qprobe *ᵥ (ordinaryStrideShift (OtherField c.top) (d + 1) q *ᵥ localInput)) i) →
    (∀ i : Fin N, i.val < W.start → (normalizedInverse G W.negative *ᵥ v) i = 0) ∧
      ∀ i : Fin (d + 1), i.val < cut →
        (normalizedInverse G W.negative *ᵥ v) (strideWindow W.fits i) = (Qprobe *ᵥ localInput) i := by
  intro localInput Qref hbase hshift
  let H := (residuePhysicalRawMatrix c (d + 1)).submatrix r s
  have hA : H * W.childInverse = 1 := W.child_receipt.1
  have hA' : W.childInverse * H = 1 := W.child_receipt.2.1
  have href : H * Wref.childInverse = 1 := Wref.child_receipt.1
  have hSame : W.childInverse = Wref.childInverse := by
    calc
      _ = W.childInverse * (H * Wref.childInverse) := by rw [href, Matrix.mul_one]
      _ = (W.childInverse * H) * Wref.childInverse := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hA', Matrix.one_mul]
  have hw := W.child_receipt.2.2
  have hwref := Wref.child_receipt.2.2
  have hP₁ := W.negative_cuts.1
  have hP₂ := W.negative_cuts.2
  have hQ₁ := normalized_physical_cut G hG W.negative hP₁
  have hQ₂ := normalized_physical_cut G hG W.negative hP₂
  have hQref : Qref = normalizedInverse (regularWindowGauge Wref.fits Gref hR)
      (embeddedNegativeInverse r s W.childInverse) := by
    change (normalizedInverse Gref Wref.negative).submatrix
      (strideWindow Wref.fits) (strideWindow Wref.fits) = _
    rw [normalized_regular_window Wref.fits Gref Wref.negative hR
      Wref.negative_cuts.1 Wref.negative_cuts.2, hwref, ← hSame]
  have hInv : H⁻¹ = W.childInverse := Matrix.inv_eq_right_inv hA
  have hbase' : ∀ i : Fin (d + 1), i.val < cut →
      (normalizedInverse (regularWindowGauge Wref.fits Gref hR)
        (embeddedNegativeInverse r s H⁻¹) *ᵥ localInput) i = (Qprobe *ᵥ localInput) i := by
    rw [hInv, ← hQref]
    exact hbase
  have hshift' : ∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val < cut →
      (normalizedInverse (regularWindowGauge Wref.fits Gref hR) (embeddedNegativeInverse r s H⁻¹) *ᵥ
        (ordinaryStrideShift (OtherField c.top) (d + 1) q *ᵥ localInput)) i =
        (Qprobe *ᵥ (ordinaryStrideShift (OtherField c.top) (d + 1) q *ᵥ localInput)) i := by
    rw [hInv, ← hQref]
    exact hshift
  constructor
  · intro i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < W.start
    · rw [hinput j hj, mul_zero]
    · rw [hQ₁ i j hi (le_of_not_gt hj), zero_mul]
  · intro i hi
    rw [regular_window_spectator_action W.fits _ hQ₂ v hinput,
      normalized_regular_window W.fits G W.negative hG hP₁ hP₂, hw]
    exact same_child_stencil_from_native_gauge_factors
      (residuePhysicalRawMatrix c (d + 1)) r s W.childInverse
      (regularWindowGauge W.fits G hG) (regularWindowGauge Wref.fits Gref hR) Gprobe
      a b ha hb hag hbg hGa hGb hA Qprobe localInput hwidth hlo hlo' hleft hright hv
      hbase' hshift' i hi

end SkewRestorationBash
