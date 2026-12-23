-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdinaryBorderCompiler.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdinaryBorderCompiler.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdinaryBorderCompiler.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingPulses
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The complete chart compiler for the ordinary borders

Formalizes the bilateral polynomial-series identity in the proof of
`ph:P-borders`, without clipping the support or dropping return terms.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Polynomial PowerSeries Finset

/-- Multiply the actual normalized alphabet by its full denominator, including the returned
contact term. The sum is zero below degree zero and no absent flag is treated as a variable. -/
theorem chartAlphabet_mul_denominator {ι : Type*} (P G : (CoordField ι)[X])
    (hG : G.coeff 0 ≠ 0) (z : ℤ) :
    ∑ j ∈ G.support, G.coeff j * chartAlphabet P G (z - j) = alphabet (P : PowerSeries _) z := by
  classical
  by_cases hz : z < 0
  · rw [alphabet_neg _ hz]
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold chartAlphabet
    rw [ite_eq_left (by omega), mul_zero]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
  let H := (P : PowerSeries (CoordField ι)) * (G : PowerSeries (CoordField ι))⁻¹
  have hG' : PowerSeries.constantCoeff (G : PowerSeries (CoordField ι)) ≠ 0 := by
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using hG
  have hHG : (G : PowerSeries (CoordField ι)) * H = (P : PowerSeries (CoordField ι)) := by
    unfold H
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hG', mul_one]
  have hcoeff := congrArg (PowerSeries.coeff m) hHG
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  simp only [Polynomial.coeff_coe] at hcoeff
  rw [show alphabet (P : PowerSeries (CoordField ι)) (m : ℤ) = P.coeff m by simp [alphabet], ← hcoeff]
  calc
    (∑ j ∈ G.support, G.coeff j * chartAlphabet P G ((m : ℤ) - j)) =
        ∑ j ∈ G.support.filter (· ≤ m), G.coeff j * chartAlphabet P G ((m : ℤ) - j) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      have hj' : m < j := by
        by_contra! h; exact hnot (Finset.mem_filter.mpr ⟨hj,h⟩)
      unfold chartAlphabet
      rw [ite_eq_left (by omega), mul_zero]
    _ = ∑ j ∈ range (m + 1), G.coeff j * chartAlphabet P G ((m : ℤ) - j) := by
      refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr (by
        have := (Finset.mem_filter.mp hj).2; omega)) fun j hj hnot => ?_
      have hj' := Finset.mem_range.mp hj
      have hGz : G.coeff j = 0 := by
        by_contra! h
        exact hnot (Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr h, by omega⟩)
      rw [hGz, zero_mul]
    _ = ∑ j ∈ range (m + 1), G.coeff j * PowerSeries.coeff (m - j) H := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hh := Finset.mem_range.mp hj
      unfold chartAlphabet
      rw [ite_eq_right (by omega : ¬ (m : ℤ) - j < 0)]
      have hmj : ((m : ℤ) - j).toNat = m - j := by omega
      rw [hmj]

/-- The complete compiler at an integral offset. The offset `a = r - δ` retains the constant
term of the returned column without introducing Laurent series. -/
theorem ordinary_border_compiler_at {ι : Type*} {k : ℕ} (P G : (CoordField ι)[X])
    (hG : G.coeff 0 ≠ 0) (r : ℕ) (s a : ℤ) (B D : Fin k → ℤ) :
    let h := chartAlphabet P G
    ∑ j ∈ G.support, PowerSeries.C (G.coeff j) * thetaSeries h r s B D (j + a) =
      respSeries (alphabet (P : PowerSeries _)) r (s - a) -
        ∑ b, leftRecord h r s B D b * respSeries (alphabet (P : PowerSeries _)) r (B b - a) := by
  intro h
  classical
  have hsum (d : ℤ) : ∑ j ∈ G.support, PowerSeries.C (G.coeff j) *
      respSeries h r (d - ((j : ℤ) + a)) =
    respSeries (alphabet (P : PowerSeries _)) r (d - a) := by
    ext n
    simp only [map_sum, PowerSeries.coeff_C_mul, respSeries, PowerSeries.coeff_mk]
    have hh (j : ℕ) : (n : ℤ) * r + (d - ((j : ℤ) + a)) =
        (n : ℤ) * r + (d - a) - j := by ring
    simp only [hh]
    exact chartAlphabet_mul_denominator P G hG _
  simp only [thetaSeries, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hsum (B b), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The unshifted specialization at a landing. -/
theorem ordinary_border_compiler (L : LandingData) (s t : ℕ) :
    let P := landingBaseP L s
    let G := landingBaseG L s t
    let h := landingBaseAlphabet L s t
    let r := L.μ.period.toNat
    let B := listOf (landingRows L) (landingRows L).card
    let D := listOf (landingColsOrd L t) (landingRows L).card
    ∑ j ∈ G.support, PowerSeries.C (G.coeff j) * thetaSeries h r s B D ((j : ℤ) - L.δ) =
      respSeries (alphabet (P : PowerSeries _)) r (s + L.δ) -
        ∑ b, leftRecord h r s B D b * respSeries (alphabet (P : PowerSeries _)) r (B b + L.δ) := by
  intro P G h r B D
  have hG : G.coeff 0 ≠ 0 := coeff_zero_landingBaseG_ne_zero (L := L) s t
  simpa only [h, P, G, landingBaseAlphabet, sub_eq_add_neg, neg_neg] using
    ordinary_border_compiler_at P G hG r s (-L.δ) B D

end SkewRibbonRecognition.Comparison
