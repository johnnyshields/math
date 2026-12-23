/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.RowOne
import SkewRestorationClock.Words.PropTwoSlots
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Upper periodicity need not extend to the lower row

The pitch-eighteen example in «One-sided periods of a neutral strip» (`sec:private-period`).
The inverse and the gauge are taken over the Jacobi–Trudi letter field.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Operators PowerSeries Matrix

private def privateMask (i : ℕ) : Bool := [0, 1, 3, 6, 7, 9, 12, 13].contains (i % 18)

private def seats18 : Finset (Fin 18) := Finset.univ.filter fun i => privateMask i

private noncomputable def neutral18 : Matrix (Fin 18) (Fin 18) LambdaField :=
  paddedInv (mulMat 17 jtSeries) (Equiv.refl (↥seats18))

private theorem mul_band_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) LambdaField}
    (ha : A.IsLowerTriangular) (hb : B.IsLowerTriangular) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hb h, mul_zero]
    · rw [ha h, zero_mul]
  · simp

private theorem mul_band_next {n : ℕ} {A B : Matrix (Fin n) (Fin n) LambdaField}
    (ha : A.IsLowerTriangular) (hb : B.IsLowerTriangular) {i j : Fin n}
    (hij : (i : ℕ) = j + 1) :
    (A * B) i j = A i i * B i j + A i j * B j j := by
  classical
  have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  rw [Matrix.mul_apply, ← Finset.sum_pair (f := fun k => A i k * B k j) hne]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have ki : (k : ℕ) ≠ i := fun h => hk.1 (Fin.ext h)
  have kj : (k : ℕ) ≠ j := fun h => hk.2 (Fin.ext h)
  by_cases h : k < j
  · rw [hb h, mul_zero]
  · have hi : i < k := show (i : ℕ) < k from by have : ¬ (k : ℕ) < j := h; omega
    rw [ha hi, zero_mul]

private theorem triangle_toep {m : ℕ} (u : LambdaField⟦X⟧) :
    (mulMat m u).IsLowerTriangular := by
  intro i j hij
  have h : (i : ℕ) < j := hij
  rw [mulMat_apply, ite_eq_right (not_le.mpr h)]

private theorem mulMat_band {m : ℕ} (u : LambdaField⟦X⟧) (i : Fin (m + 1)) :
    mulMat m u i i = constantCoeff u := by
  simp [mulMat_apply, coeff_zero_eq_constantCoeff_apply]

private theorem mulMat_next {m : ℕ} (u : LambdaField⟦X⟧) {i j : Fin (m + 1)}
    (hij : (i : ℕ) = j + 1) : mulMat m u i j = coeff 1 u := by
  simp [mulMat_apply, show (j : ℕ) ≤ i by omega, show (i : ℕ) - j = 1 by omega]

private theorem selected18_lower :
    (squareOf (mulMat 17 jtSeries) (Equiv.refl (↥seats18))).IsLowerTriangular :=
  fun _ _ hij => triangle_toep jtSeries hij

private theorem selected18_det :
    (squareOf (mulMat 17 jtSeries) (Equiv.refl (↥seats18))).det = 1 := by
  classical
  have htri := selected18_lower
  rw [Matrix.det_of_isLowerTriangular _ htri]
  have h (i : ↥seats18) : squareOf (mulMat 17 jtSeries) (Equiv.refl (↥seats18)) i i = 1 := by
    change mulMat 17 jtSeries i i = _
    rw [mulMat_band, constantCoeff_jtSeries]
  simp [h]

private theorem neutral18_board : IsPaddedInverse (mulMat 17 jtSeries) neutral18 seats18 seats18 :=
  isPaddedInverse_paddedInv _ _ (by rw [selected18_det]; exact one_ne_zero)

private theorem neutral18_lower : neutral18.IsLowerTriangular := by
  classical
  have : Invertible (squareOf (mulMat 17 jtSeries) (Equiv.refl (↥seats18))) :=
    Matrix.invertibleOfIsUnitDet _ (by rw [selected18_det]; exact isUnit_one)
  have hbi := Matrix.blockTriangular_inv_of_blockTriangular selected18_lower
  intro i j hij
  by_cases hi : i ∈ seats18
  · by_cases hj : j ∈ seats18
    · simpa [neutral18, paddedInv, hi, hj] using
        hbi (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij
    · exact neutral18_board.col_eq_zero i j hj
  · exact neutral18_board.row_eq_zero i hi j

private theorem neutral18_diag (i : Fin 18) : neutral18 i i = if privateMask i then 1 else 0 := by
  have h := neutral18_board.flags_left i
  rw [mul_band_diag neutral18_lower (triangle_toep jtSeries), mulMat_band,
    constantCoeff_jtSeries, mul_one] at h
  simpa [seats18] using h

private theorem neutral18_at_10 : neutral18 1 0 = -coeff 1 jtSeries := by
  have h := neutral18_board.left 1 (by decide) 0 (by decide)
  rw [← neutral18_board.mul_apply_left,
    mul_band_next neutral18_lower (triangle_toep jtSeries) (by decide),
    mulMat_next jtSeries (by decide), mulMat_band, constantCoeff_jtSeries, mul_one,
    neutral18_diag] at h
  change 1 * coeff 1 jtSeries + neutral18 1 0 = 0 at h
  linear_combination h

private noncomputable def restored18 : LambdaField⟦X⟧ := ofVec 17 (fun i => neutral18 i 0)

/-- The pitch-eighteen equal-selection neutral projection with the output restored at zero. -/
noncomputable def privatePeriodProjection : Matrix (Fin 18) (Fin 18) LambdaField :=
  projOpOf neutral18 jtSeries restored18

/-- On the private rows the actual neutral projection is upper-periodic by six but not
periodic at the first lower reach. The disagreement is symbolic, at the letter `h₁`. -/
theorem private_period18 :
    (∀ i : Fin 18, (i : ℕ) % 3 ≠ 0 →
      privatePeriodProjection i i = privatePeriodProjection (i + 6) (i + 6)) ∧
    (∀ i j : Fin 18, i < j → privatePeriodProjection i j = 0) ∧
    privatePeriodProjection 4 3 = coeff 1 jtSeries ∧ privatePeriodProjection 16 15 = 0 ∧
      privatePeriodProjection 4 3 ≠ privatePeriodProjection 16 15 := by
  have u0 : constantCoeff restored18 = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, restored18, coeff_ofVec_of_lt _ (by decide)]
    change neutral18 0 0 = 1
    rw [neutral18_diag]
    rfl
  have u1 : coeff 1 restored18 = -coeff 1 jtSeries := by
    rw [restored18, coeff_ofVec_of_lt _ (by decide)]
    exact neutral18_at_10
  have v0 : constantCoeff (jtSeries * restored18) = 1 := by simp [u0, constantCoeff_jtSeries]
  have v1 : coeff 1 (jtSeries * restored18) = 0 := by
    rw [Domino.coeff_one_mul, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, u0, u1, constantCoeff_jtSeries]
    ring
  have i0 : constantCoeff restored18⁻¹ = 1 := by rw [PowerSeries.constantCoeff_inv, u0, inv_one]
  have i1 : coeff 1 restored18⁻¹ = coeff 1 jtSeries := by
    have h := congrArg (coeff 1) (PowerSeries.inv_mul_cancel restored18 (by simp [u0]))
    rw [Domino.coeff_one_mul, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, i0, u0, u1] at h
    simp at h
    linear_combination h
  have hT := triangle_toep (m := 17) restored18⁻¹
  have hV := triangle_toep (m := 17) (jtSeries * restored18)
  have diag (i : Fin 18) : privatePeriodProjection i i = if privateMask i then 1 else 0 := by
    unfold privatePeriodProjection projOpOf
    rw [mul_band_diag (hT.mul neutral18_lower) hV, mul_band_diag hT neutral18_lower,
      mulMat_band, mulMat_band, i0, v0, one_mul, mul_one, neutral18_diag]
  have next {i j : Fin 18} (hij : (i : ℕ) = j + 1) :
      privatePeriodProjection i j = neutral18 i j + coeff 1 jtSeries * neutral18 j j := by
    unfold privatePeriodProjection projOpOf
    rw [mul_band_next (hT.mul neutral18_lower) hV hij, mul_band_next hT neutral18_lower hij,
      mulMat_next _ hij, mulMat_next _ hij, mulMat_band, mulMat_band, i0, i1, v0, v1]
    ring
  have h4 : privatePeriodProjection 4 3 = coeff 1 jtSeries := by
    rw [next (by decide), neutral18_board.row_eq_zero 4 (by decide), neutral18_diag,
      show privateMask ((3 : Fin 18) : ℕ) = true by decide]
    simp
  have h16 : privatePeriodProjection 16 15 = 0 := by
    rw [next (by decide), neutral18_board.row_eq_zero 16 (by decide), neutral18_diag,
      show privateMask ((15 : Fin 18) : ℕ) = false by decide]
    simp
  refine ⟨?_, fun _ _ hij => ((hT.mul neutral18_lower).mul hV) hij, h4, h16, ?_⟩
  · intro i hi
    rw [diag, diag]
    have h : ∀ i : Fin 18, (i : ℕ) % 3 ≠ 0 → privateMask i = privateMask ((i + 6 : Fin 18) : ℕ) :=
      by decide +kernel
    rw [h i hi]
  · rw [h4, h16]
    have hletter : coeff 1 jtSeries =
        algebraMap SkewGluing.Lambda LambdaField (MvPolynomial.X ⟨1, by decide⟩) := by
      simp [jtSeries, SkewGluing.hh, SkewGluing.hPos]
    rw [hletter]
    exact (map_ne_zero_iff _ (IsFractionRing.injective SkewGluing.Lambda LambdaField)).mpr
      (MvPolynomial.X_ne_zero _)

section Caps

open SkewGluing SkewRestorationClock.Words

private def neutralBit18 (i : ℕ) : ℤ := if privateMask i then 1 else 0

private def x18 (i : ℕ) : ℤ := if i = 0 then 0 else if i = 36 then 1 else neutralBit18 i

private def y18 (i : ℕ) : ℤ := if i = 36 then 0 else neutralBit18 i

private theorem closed18 : ClosedWord 36 x18 y18 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide +kernel⟩
  · intro k h₁ h₂
    have chk : ∀ i : Fin 36, 1 ≤ (i : ℕ) →
        (x18 i = 0 ∨ x18 i = 1) ∧ (y18 i = 0 ∨ y18 i = 1) := by decide +kernel
    exact chk ⟨k, h₂⟩ h₁
  · intro k hk
    have chk : ∀ i : Fin 36, 0 < wordHeight x18 y18 i := by decide +kernel
    exact chk ⟨k, hk⟩

/-- The same finite mask, capped at zero and thirty-six, gives the proper pitch-eighteen chart. -/
theorem private_period18_chart :
    ∃ B : Diagram, (∀ i, i ≤ 36 → wordX B i = x18 i ∧ wordY B i = y18 i) ∧
      ∃ χ : Chart, IsProperLegalOfPitch χ 18 ∧ χ.IsChartOf B := by
  obtain ⟨B, hB, hN, hbits, -⟩ := exists_connectedSkew_of_closedWord closed18
  classical
  have hV : (diagramVariesSet B 18).card ≤ 2 := by
    have hsub : diagramVariesSet B 18 ⊆ {(Label.X, 0), (Label.Y, 0)} := by
      intro ⟨label, r⟩ hr
      rw [diagramVariesSet, hN, mem_variesSet] at hr
      have hr0 : r = 0 := by
        by_contra hn
        apply (not_varies_iff.mpr ?_) hr.2
        intro i j hi hj hir hjr
        have hb : ∀ k, k % 18 = r → k ≠ 0 ∧ k ≠ 36 := by
          intro k hk
          constructor <;> (intro he; subst k; apply hn; omega)
        obtain ⟨hi0, hi36⟩ := hb i hir
        obtain ⟨hj0, hj36⟩ := hb j hjr
        obtain ⟨hXi, hYi⟩ := hbits i hi
        obtain ⟨hXj, hYj⟩ := hbits j hj
        have hnB : neutralBit18 i = neutralBit18 j := by simp [neutralBit18, privateMask, hir, hjr]
        cases label <;> simp_all [word, x18, y18]
      subst r
      cases label <;> simp
    exact (Finset.card_le_card hsub).trans (by decide)
  obtain ⟨-, χ, hχ, hch, hp, -⟩ :=
    prop_two_slots (p := 18) (M := 2) (w := 0) hB (by decide) (by decide) (by decide) hN hV
  exact ⟨B, hbits, χ, ⟨hχ, hp⟩, hch⟩

end Caps

end SkewRestorationClock.Compensation
