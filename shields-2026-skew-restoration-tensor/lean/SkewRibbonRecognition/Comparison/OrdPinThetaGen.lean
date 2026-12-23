-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdPinThetaGen.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdPinThetaGen.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdPinThetaGen.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplLambdaOne
import SkewRibbonRecognition.Cofaces.LandingFirstOrdFull

/-!
# The order-one residual as a normalized coframe sum, for any contact

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:transpose`: the
algebraic core of the order-one identity does not depend on the chart.  Given the order-zero and
order-one left records `L0_b = -cf_{r+B_b} / cf_{r+S}` on the marked native rows and
`L1_b = -cf_{B_b} / cf_{r+S}` on every native row, and the row set
`X = (native rows) ∪ (r + marked native rows) ∪ {r + S}`, the residual satisfies
`cf_{r+S} [u¹] Θ_d = ∑_{x ∈ X} cf_x h_{x-d}`.

* `coeff_one_thetaSeries_eq_coframe_sum_gen`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K] {k : ℕ}

theorem coeff_one_thetaSeries_eq_coframe_sum_gen (hk : ℤ → K) (r : ℕ) (S : ℤ)
    (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀) (cf : ℤ → K) (hcf : cf ((r : ℤ) + S) ≠ 0)
    (mark : ℤ → Prop) [DecidablePred mark]
    (hL1 : ∀ b, PowerSeries.coeff 1 (Comparison.leftRecord hk r S B₀ C₀ b) =
      -cf (B₀ b) / cf ((r : ℤ) + S))
    (hL0 : ∀ b, PowerSeries.coeff 0 (Comparison.leftRecord hk r S B₀ C₀ b) =
      if mark (B₀ b) then -cf ((r : ℤ) + B₀ b) / cf ((r : ℤ) + S) else 0)
    (A Bp X : Finset ℤ) (hA : A = Finset.univ.image B₀)
    (hBp : Bp = (A.filter mark).image fun w => (r : ℤ) + w)
    (hd1 : Disjoint A Bp) (hd2 : Disjoint (A ∪ Bp) {(r : ℤ) + S})
    (hX : X = (A ∪ Bp) ∪ {(r : ℤ) + S}) (d : ℤ) :
    cf ((r : ℤ) + S) * PowerSeries.coeff 1 (thetaSeries hk r S B₀ C₀ d) =
      ∑ x ∈ X, cf x * hk (x - d) := by
  classical
  have hsumA : ∀ f : ℤ → K, ∑ x ∈ A, f x = ∑ b, f (B₀ b) := fun f => by
    rw [hA, Finset.sum_image (fun a _ b _ h => hBi h)]
  have hsumBp : ∀ f : ℤ → K, ∑ x ∈ Bp, f x = ∑ b, if mark (B₀ b) then f ((r : ℤ) + B₀ b) else 0 := by
    intro f
    rw [hBp, Finset.sum_image (fun a _ b _ h => by simpa using h), Finset.sum_filter, hsumA]
  rw [hX, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, hsumA, hsumBp,
    coeff_one_thetaSeries hk r S B₀ C₀ d]
  simp only [hL1, hL0]
  have e1 : (r : ℤ) + (S - d) = r + S - d := by ring
  have e2 : ∀ w : ℤ, (r : ℤ) + (w - d) = r + w - d := fun w => by ring
  simp only [e1, e2]
  have hterm : ∀ b : Fin k,
      cf ((r : ℤ) + S) * (-cf (B₀ b) / cf ((r : ℤ) + S) * hk (B₀ b - d) +
        (if mark (B₀ b) then -cf ((r : ℤ) + B₀ b) / cf ((r : ℤ) + S) else 0) *
          hk ((r : ℤ) + B₀ b - d)) =
      -(cf (B₀ b) * hk (B₀ b - d)) -
        (if mark (B₀ b) then cf ((r : ℤ) + B₀ b) * hk ((r : ℤ) + B₀ b - d) else 0) := by
    intro b
    split_ifs <;> field_simp <;> try ring
  rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  field_simp
  ring

/-- **With a defect in the order-one record.**  If `L1_b = -cf_{B_b} / cf_{r+S} + δ_b`, the
identity acquires the correction `- cf_{r+S} ∑_b δ_b h_{B_b-d}`. -/
theorem coeff_one_thetaSeries_eq_coframe_sum_defect (hk : ℤ → K) (r : ℕ) (S : ℤ)
    (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀) (cf : ℤ → K) (hcf : cf ((r : ℤ) + S) ≠ 0)
    (mark : ℤ → Prop) [DecidablePred mark] (δ : Fin k → K)
    (hL1 : ∀ b, PowerSeries.coeff 1 (Comparison.leftRecord hk r S B₀ C₀ b) =
      -cf (B₀ b) / cf ((r : ℤ) + S) + δ b)
    (hL0 : ∀ b, PowerSeries.coeff 0 (Comparison.leftRecord hk r S B₀ C₀ b) =
      if mark (B₀ b) then -cf ((r : ℤ) + B₀ b) / cf ((r : ℤ) + S) else 0)
    (A Bp X : Finset ℤ) (hA : A = Finset.univ.image B₀)
    (hBp : Bp = (A.filter mark).image fun w => (r : ℤ) + w)
    (hd1 : Disjoint A Bp) (hd2 : Disjoint (A ∪ Bp) {(r : ℤ) + S})
    (hX : X = (A ∪ Bp) ∪ {(r : ℤ) + S}) (d : ℤ) :
    cf ((r : ℤ) + S) * PowerSeries.coeff 1 (thetaSeries hk r S B₀ C₀ d) =
      ∑ x ∈ X, cf x * hk (x - d) - cf ((r : ℤ) + S) * ∑ b, δ b * hk (B₀ b - d) := by
  classical
  have hsumA : ∀ f : ℤ → K, ∑ x ∈ A, f x = ∑ b, f (B₀ b) := fun f => by
    rw [hA, Finset.sum_image (fun a _ b _ h => hBi h)]
  have hsumBp : ∀ f : ℤ → K, ∑ x ∈ Bp, f x = ∑ b, if mark (B₀ b) then f ((r : ℤ) + B₀ b) else 0 := by
    intro f
    rw [hBp, Finset.sum_image (fun a _ b _ h => by simpa using h), Finset.sum_filter, hsumA]
  rw [hX, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, hsumA, hsumBp,
    coeff_one_thetaSeries hk r S B₀ C₀ d]
  simp only [hL1, hL0]
  have e1 : (r : ℤ) + (S - d) = r + S - d := by ring
  have e2 : ∀ w : ℤ, (r : ℤ) + (w - d) = r + w - d := fun w => by ring
  simp only [e1, e2]
  have hterm : ∀ b : Fin k,
      cf ((r : ℤ) + S) * ((-cf (B₀ b) / cf ((r : ℤ) + S) + δ b) * hk (B₀ b - d) +
        (if mark (B₀ b) then -cf ((r : ℤ) + B₀ b) / cf ((r : ℤ) + S) else 0) *
          hk ((r : ℤ) + B₀ b - d)) =
      -(cf (B₀ b) * hk (B₀ b - d)) + cf ((r : ℤ) + S) * (δ b * hk (B₀ b - d)) -
        (if mark (B₀ b) then cf ((r : ℤ) + B₀ b) * hk ((r : ℤ) + B₀ b - d) else 0) := by
    intro b
    split_ifs <;> field_simp <;> try ring
  rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  field_simp
  ring

end SkewRibbonRecognition
