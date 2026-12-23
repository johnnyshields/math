-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBLeftRecordDefect.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBLeftRecordDefect.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBLeftRecordDefect.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBLeftRecord

/-!
# The order-one left record with a column defect

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`, for the
dual finer.  `leftRecord_order_one_eq_coframe` assumes the column `0` is not native.  For the
antitranspose of a case-(a) finer the erased column is `s ≥ 1`, so `0` is native; the same proof
goes through when the coframe relation `hcol` (rows `B₀` together with the marked rows `r + W`) is
supplied at every native column, `0` included, which numerically it is
(`scripts/check_opposite_left_record.py`).  The hypothesis `hC0` is dropped and nothing else changes.

* `leftRecord_order_one_defect`: with `hcol` equal to a defect `d c` at the native columns, the
  record is `κ cf_b - κ ∑_c d_c (D⁻¹)_{cb}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- **The order-one left record is `κ` times the left coframe at every native row, when the
coframe relation (including the marked rows) holds at every native column, `0` included.** -/
theorem leftRecord_order_one_defect (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s v : ℤ) (hv : 0 ≤ v) (hsv : s ≤ v) (B₀ C₀ : Fin k → ℤ)
    (h0 : (blockZero h B₀ C₀).det ≠ 0)
    (cf : ℤ → K) (κ : K) (W : Finset ℤ)
    (hsum : ∀ f : ℤ → K, ∑ w ∈ W, f w = f s + ∑ b, if B₀ b ≤ v then f (B₀ b) else 0)
    (d : Fin k → K)
    (hcol : ∀ c,
      ∑ b, cf (B₀ b) * h (B₀ b - C₀ c) + ∑ w ∈ W, cf ((r : ℤ) + w) * h ((r : ℤ) + w - C₀ c) = d c)
    (hmark : ∀ c, C₀ c ≤ v → ∑ w ∈ W, cf ((r : ℤ) + w) * h (w - C₀ c) = 0)
    (hκ : κ * cf ((r : ℤ) + s) = -1) (b : Fin k) :
    PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) =
      κ * cf (B₀ b) - κ * ∑ c, d c * (blockZero h B₀ C₀)⁻¹ c b := by
  have hu : IsUnit (blockZero h B₀ C₀).det := isUnit_iff_ne_zero.mpr h0
  have hL0 := leftRecord_order_zero_eq h hneg r s v hsv B₀ C₀ h0 cf κ W hsum hmark hκ
  set D := blockZero h B₀ C₀ with hDdef
  set e : Fin k → K := fun b => PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) - κ * cf (B₀ b)
    with hedef
  set z : Fin k → K := fun c => ∑ b, e b * D b c with hzdef
  have hz : ∀ c, z c = -κ * d c := by
    intro c
    have o1 := leftRecord_order_one h r s B₀ C₀ hu c
    have h1 := hcol c
    rw [hsum (fun w => cf ((r : ℤ) + w) * h ((r : ℤ) + w - C₀ c))] at h1
    beta_reduce at h1
    simp only [hL0, Finset.sum_add_distrib] at o1
    have e1 : ∑ b, (if B₀ b ≤ v then κ * cf ((r : ℤ) + B₀ b) else 0) * h ((r : ℤ) + B₀ b - C₀ c)
        = κ * ∑ b, (if B₀ b ≤ v then cf ((r : ℤ) + B₀ b) * h ((r : ℤ) + B₀ b - C₀ c) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    have e2 : z c = ∑ b, PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) * h (B₀ b - C₀ c) -
        κ * ∑ b, cf (B₀ b) * h (B₀ b - C₀ c) := by
      simp only [hzdef, hedef, hDdef, blockZero, of_apply, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    rw [e2]
    have o1' : ∑ b, PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) * h (B₀ b - C₀ c) +
        κ * ∑ b, (if B₀ b ≤ v then cf ((r : ℤ) + B₀ b) * h ((r : ℤ) + B₀ b - C₀ c) else 0) =
        h ((r : ℤ) + s - C₀ c) := by rw [← e1]; exact o1
    have hsub : ∑ b, cf (B₀ b) * h (B₀ b - C₀ c) =
        d c - (cf ((r : ℤ) + s) * h ((r : ℤ) + s - C₀ c) +
          ∑ b, (if B₀ b ≤ v then cf ((r : ℤ) + B₀ b) * h ((r : ℤ) + B₀ b - C₀ c) else 0)) := by
      linear_combination h1
    rw [hsub]
    linear_combination o1' + (h ((r : ℤ) + s - C₀ c)) * hκ
  have hinv : e = Matrix.vecMul z D⁻¹ := by
    have : Matrix.vecMul e D = z := funext fun c => by simp [Matrix.vecMul, dotProduct, hzdef]
    rw [← this, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  have heb : e b = -κ * ∑ c, d c * D⁻¹ c b := by
    rw [hinv]
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hz c]; ring
  have := heb
  simp only [hedef] at this
  linear_combination this

end SkewRibbonRecognition.Comparison
