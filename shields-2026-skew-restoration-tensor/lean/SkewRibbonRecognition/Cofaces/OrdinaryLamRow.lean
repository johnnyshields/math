-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLamRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLamRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLamRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordOrder
import SkewRibbonRecognition.Cofaces.LandingFirstOrdFull

/-!
# The extended left row of an ordinary finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:row-value`: the row
`λ` on the integers with `λ_{r+s} = -1`, `λ_b = [u¹] L_b` and `λ_{r+b} = [u⁰] L_b` at the native
rows `b`, so that the order-one coefficient of the residual is `[u¹] Θ_d = -∑_x λ_x h_{x-d}`, and the
column equations of the left record say that `λ` kills the columns `C₀` (order one) and `r + C₀`
(order zero).

* `lamE`, `sum_lamE`.
* `lamE_kernel_low`, `lamE_kernel_high`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

section Row

variable {K : Type*} [Field K] {k : ℕ}

/-- The extended left row. -/
noncomputable def lamE (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (x : ℤ) : K :=
  (if x = (r : ℤ) + s then -1 else 0) +
    ∑ β, (if B₀ β = x then PowerSeries.coeff 1 (Comparison.leftRecord h r s B₀ C₀ β) else 0) +
    ∑ β, (if (r : ℤ) + B₀ β = x then PowerSeries.coeff 0 (Comparison.leftRecord h r s B₀ C₀ β) else 0)

/-- **The sum of the extended row against the letters** over a set containing its three
families. -/
theorem sum_lamE (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (S : Finset ℤ)
    (hs : (r : ℤ) + s ∈ S) (hb : ∀ β, B₀ β ∈ S) (hrb : ∀ β, (r : ℤ) + B₀ β ∈ S) (d : ℤ) :
    ∑ x ∈ S, lamE h r s B₀ C₀ x * h (x - d) =
      -h ((r : ℤ) + s - d) + ∑ β, (PowerSeries.coeff 1 (Comparison.leftRecord h r s B₀ C₀ β) * h (B₀ β - d) +
        PowerSeries.coeff 0 (Comparison.leftRecord h r s B₀ C₀ β) * h ((r : ℤ) + B₀ β - d)) := by
  classical
  unfold lamE
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have e1 : ∑ x ∈ S, (if x = (r : ℤ) + s then (-1 : K) else 0) * h (x - d) =
      -h ((r : ℤ) + s - d) := by
    rw [Finset.sum_eq_single ((r : ℤ) + s)]
    · simp
    · intro x _ hx; simp [hx]
    · intro hn; exact absurd hs hn
  have e2 : ∑ x ∈ S, ∑ β, (if B₀ β = x then PowerSeries.coeff 1 (Comparison.leftRecord h r s B₀ C₀ β) else 0) *
      h (x - d) = ∑ β, PowerSeries.coeff 1 (Comparison.leftRecord h r s B₀ C₀ β) * h (B₀ β - d) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (B₀ β)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro hn; exact absurd (hb β) hn
  have e3 : ∑ x ∈ S, ∑ β, (if (r : ℤ) + B₀ β = x then PowerSeries.coeff 0 (Comparison.leftRecord h r s B₀ C₀ β)
      else 0) * h (x - d) =
      ∑ β, PowerSeries.coeff 0 (Comparison.leftRecord h r s B₀ C₀ β) * h ((r : ℤ) + B₀ β - d) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single ((r : ℤ) + B₀ β)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro hn; exact absurd (hrb β) hn
  rw [e1, e2, e3]
  ring

/-- **The extended row kills the columns `C₀`.** -/
theorem lamE_kernel_low (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (h0 : IsUnit (blockZero h B₀ C₀).det) (S : Finset ℤ)
    (hs : (r : ℤ) + s ∈ S) (hb : ∀ β, B₀ β ∈ S) (hrb : ∀ β, (r : ℤ) + B₀ β ∈ S) (c : Fin k) :
    ∑ x ∈ S, lamE h r s B₀ C₀ x * h (x - C₀ c) = 0 := by
  rw [sum_lamE h r s B₀ C₀ S hs hb hrb]
  have := leftRecord_order_one h r s B₀ C₀ h0 c
  simp only [add_sub_assoc] at this ⊢
  linear_combination this

/-- **The extended row kills the shifted columns `r + C₀`**, because the rows `B₀` lie below
`r`. -/
theorem lamE_kernel_high (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (r : ℕ) (s : ℤ)
    (B₀ C₀ : Fin k → ℤ) (h0 : IsUnit (blockZero h B₀ C₀).det) (hBr : ∀ β, B₀ β < r)
    (hC0 : ∀ c, 0 ≤ C₀ c) (S : Finset ℤ)
    (hs : (r : ℤ) + s ∈ S) (hb : ∀ β, B₀ β ∈ S) (hrb : ∀ β, (r : ℤ) + B₀ β ∈ S) (c : Fin k) :
    ∑ x ∈ S, lamE h r s B₀ C₀ x * h (x - ((r : ℤ) + C₀ c)) = 0 := by
  rw [sum_lamE h r s B₀ C₀ S hs hb hrb]
  have hz : ∀ β, PowerSeries.coeff 1 (Comparison.leftRecord h r s B₀ C₀ β) * h (B₀ β - ((r : ℤ) + C₀ c)) = 0 := by
    intro β
    rw [hneg _ (by have := hBr β; have := hC0 c; omega), mul_zero]
  have := leftRecord_order_zero h r s B₀ C₀ h0 c
  simp only [hz, zero_add, Finset.sum_const_zero]
  have e : ∀ β, PowerSeries.coeff 0 (Comparison.leftRecord h r s B₀ C₀ β) * h ((r : ℤ) + B₀ β - ((r : ℤ) + C₀ c)) =
      PowerSeries.coeff 0 (Comparison.leftRecord h r s B₀ C₀ β) * h (B₀ β - C₀ c) := fun β => by
    congr 2; ring
  simp only [e]
  rw [show (r : ℤ) + s - ((r : ℤ) + C₀ c) = s - C₀ c by ring]
  linear_combination this
end Row

end SkewRibbonRecognition
