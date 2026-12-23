/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.PureCellGridCuts
import SkewRestorationClock.PrefixSquare
import SkewCoframeRigidity.Unshifted.Endpoints

/-!
# One physical monic scalar for coequal actual cells

The complete coframe sends the retained whole matrix to its top quotient.
The physical comparison factors through normalized letters: it never sets
the coherent variable `h₀` to one in an arbitrary fraction.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock

open SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField cohLetters coframe coframeOf coframeVecOf topQuotient
  topQuotientOf topVecOf properMatrixOf fullMatrixOf seriesOf)
open SkewCoframeRigidity.UnitCase (normLetters normLetters_eq coframeOf_normLetters coframeOf_map)
open SkewCoframeRigidity.Unshifted (fullMatrixOf_mulVec_coframe map_seriesOf)
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters physicalEmbed)

/-- The scalar of the actual matched border is the top quotient in the fixed
unit alphabet. The original least column and terminal row are retained. -/
theorem central_anchor_eq_physical_top {m S : ℕ} (E : BetaDiagram (m + 1))
    (rows cols : (Fin m ⊕ Unit) ↪ Fin (S + 1))
    (hr : ∀ i, ((rows (Sum.inl i)).val : ℤ) = E.row i.succ)
    (hc : ∀ i, ((cols (Sum.inl i)).val : ℤ) = E.col i.castSucc)
    (hrow : ((rows (Sum.inr ())).val : ℤ) = E.row 0)
    (hcol : ((cols (Sum.inr ())).val : ℤ) = E.col (Fin.last m))
    (B : Matrix (Fin m) (Fin m) CohField)
    (hAB : (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1) :
    let H := physicalRawMatrix (S + 1)
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
    anchorSchur B b v (H (rows (Sum.inr ())) (cols (Sum.inr ()))) =
      topQuotientOf physicalLetters E := by
  classical
  let H := physicalRawMatrix (S + 1)
  let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
  let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
  let h := H (rows (Sum.inr ())) (cols (Sum.inr ()))
  let A := properMatrixOf physicalLetters E
  have hA : H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) = A := by
    apply Matrix.ext
    intro i j
    change physicalRawMatrix (S + 1) (rows (Sum.inl i)) (cols (Sum.inl j)) = _
    rw [physical_raw_matrix_apply, hr i, hc j]
    rfl
  have hAB' : A * B = 1 := by
    rw [← hA]
    exact hAB
  have hdet : A.det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hAB'
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at hh
    exact zero_ne_one hh
  have hB : A⁻¹ = B := Matrix.inv_eq_right_inv hAB'
  have hb : topVecOf physicalLetters E = b := by
    funext i
    change _ = physicalRawMatrix (S + 1) (rows (Sum.inl i)) (cols (Sum.inr ()))
    rw [physical_raw_matrix_apply, hr i, hcol]
    rfl
  have hv (j : Fin m) : fullMatrixOf physicalLetters E 0 j.castSucc = v j := by
    change _ = physicalRawMatrix (S + 1) (rows (Sum.inr ())) (cols (Sum.inl j))
    rw [physical_raw_matrix_apply, hrow, hc j]
    rfl
  have htop : fullMatrixOf physicalLetters E 0 (Fin.last m) = h := by
    change _ = physicalRawMatrix (S + 1) (rows (Sum.inr ())) (cols (Sum.inr ()))
    rw [physical_raw_matrix_apply, hrow, hcol]
    rfl
  have hco : coframeVecOf physicalLetters E = -(B *ᵥ b) := by
    change -(A⁻¹ *ᵥ topVecOf physicalLetters E) = _
    rw [hB, hb]
  have hread := congrFun (fullMatrixOf_mulVec_coframe physicalLetters E hdet) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Pi.single_eq_same, hv, htop, mul_one] at hread
  change anchorSchur B b v h = _
  rw [anchorSchur, ← hread]
  change h - (v ⬝ᵥ (B *ᵥ b)) = (v ⬝ᵥ (coframeVecOf physicalLetters E)) + h
  rw [hco, dotProduct_neg, sub_eq_add_neg, add_comm]

private theorem central_topQuotient_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {m : ℕ} (h : ℕ → K) (E : BetaDiagram (m + 1)) :
    f (topQuotientOf h E) = topQuotientOf (fun k => f (h k)) E := by
  unfold topQuotientOf
  rw [← PowerSeries.coeff_map, map_mul (PowerSeries.map f), map_seriesOf,
    ← Polynomial.polynomial_map_coe, ← coframeOf_map]

private theorem central_topQuotient_normalized {m : ℕ} (E : BetaDiagram (m + 1)) :
    topQuotientOf normLetters E = (cohLetters 0)⁻¹ * topQuotient E := by
  have hseries : seriesOf normLetters = PowerSeries.C (cohLetters 0)⁻¹ * seriesOf cohLetters := by
    ext k
    rw [PowerSeries.coeff_C_mul]
    simp only [seriesOf, PowerSeries.coeff_mk, normLetters_eq]
  change PowerSeries.coeff _
      (seriesOf normLetters * (coframeOf normLetters E : PowerSeries CohField)) =
    (cohLetters 0)⁻¹ *
      PowerSeries.coeff _ (seriesOf cohLetters * (coframe E : PowerSeries CohField))
  rw [coframeOf_normLetters, hseries, mul_assoc, PowerSeries.coeff_C_mul]

/-- Coequal connected actual children have the same monic scalar in the
physical alphabet with fixed zeroth letter. No specialization of the
coherent rational field is involved. -/
theorem actual_physical_top_quotient_eq {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (hXY : cellSchur X = cellSchur Y) :
    topQuotientOf physicalLetters (chartBeta X) = topQuotientOf physicalLetters (chartBeta Y) := by
  have hco := actual_cell_top_quotient_of_whole hX hY hXY
  have hfield : topQuotientOf physicalCoframeLetters (chartBeta X) =
      topQuotientOf physicalCoframeLetters (chartBeta Y) := by
    apply physicalEmbed.injective
    rw [central_topQuotient_map, central_topQuotient_map]
    have hh : (fun k => physicalEmbed (physicalCoframeLetters k)) = normLetters :=
      funext SkewAreaInduction.physicalEmbed_letter
    rw [hh, central_topQuotient_normalized, central_topQuotient_normalized, hco]
  have h := congrArg positiveRawEmbedding hfield
  rw [central_topQuotient_map, central_topQuotient_map] at h
  have hh : (fun k => positiveRawEmbedding (physicalCoframeLetters k)) = physicalLetters :=
    funext positive_map_letter
  rwa [hh] at h

end SkewRestorationClock
