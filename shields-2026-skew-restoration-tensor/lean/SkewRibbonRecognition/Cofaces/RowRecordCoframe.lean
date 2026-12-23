-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/RowRecordCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/RowRecordCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/RowRecordCoframe.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordOrder
import SkewRibbonRecognition.Cofaces.BaseSupport

/-!
# The first-order left record at the private rows is the left coframe

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`), the row equations
`F_{1,P_i} = κ c_{i - δ}` for the first response of an ordinary finer, and appendix "Cofaces,
two-copy identities, and native residues" (`app:cofaces`, `ph:coface-data`), the left coframe `c`.

Let `D₀ = (h_{b - c})` be the constant block on the native rows `B₀` and columns `C₀`, with
`h_n = 0` for `n < 0`, and let `cf` be a row vector over the integers (the left coframe of the
finer, `cf_N = 1`) satisfying the two families of relations read off the full Jacobi–Trudi matrix of
`J`: at every column `y ≠ 0`
`∑_{b ∈ B₀} cf_b h_{b - y} + ∑_{w ∈ W} cf_{r + w} h_{r + w - y} = 0`, and at every column of the
mark `∑_{w ∈ W} cf_{r + w} h_{w - y} = 0`, where `W = X_W` is the mark row set (the mark rows of
`B₀` together with the contact `s`), with `κ cf_{r + s} = -1`.  Then the order-one coefficient of
the left record `L = ℋ_{s - C₀} D(u)⁻¹` equals `κ cf_b` at every private row `b > v`
(`leftRecord_private_eq_coframe`); the order-zero coefficient is supported on the mark rows
(`leftRecord_order_zero_eq`).

The column `0`, present in `C₀` when `t ≠ 0`, carries no coframe relation; it is the only place the
identity can fail, and it fails only on mark rows: the correction `L₁ - κ cf` is the
`0`-column row of `D₀⁻¹` times a scalar, which vanishes on the private rows by block triangularity
(`inv_entry_eq_zero_of_block`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- Two row vectors with the same product against an invertible matrix are equal. -/
theorem vec_eq_of_vecMul_eq (D : Matrix (Fin k) (Fin k) K) (hD : D.det ≠ 0) {x y : Fin k → K}
    (hxy : ∀ c, ∑ b, x b * D b c = ∑ b, y b * D b c) : x = y := by
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr hD
  have e : Matrix.vecMul x D = Matrix.vecMul y D := funext fun c => by
    simpa [Matrix.vecMul, dotProduct] using hxy c
  have := congrArg (fun w => Matrix.vecMul w D⁻¹) e
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu] using this

/-- **The order-zero left record** is `κ cf_{r + b}` on the mark rows and zero on the private rows. -/
theorem leftRecord_order_zero_eq (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ) (s v : ℤ)
    (hsv : s ≤ v) (B₀ C₀ : Fin k → ℤ) (h0 : (blockZero h B₀ C₀).det ≠ 0) (cf : ℤ → K) (κ : K)
    (W : Finset ℤ)
    (hsum : ∀ f : ℤ → K, ∑ w ∈ W, f w = f s + ∑ b, if B₀ b ≤ v then f (B₀ b) else 0)
    (hmark : ∀ c, C₀ c ≤ v → ∑ w ∈ W, cf ((r : ℤ) + w) * h (w - C₀ c) = 0)
    (hκ : κ * cf ((r : ℤ) + s) = -1) (b : Fin k) :
    PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b) =
      if B₀ b ≤ v then κ * cf ((r : ℤ) + B₀ b) else 0 := by
  have hu : IsUnit (blockZero h B₀ C₀).det := isUnit_iff_ne_zero.mpr h0
  have key := vec_eq_of_vecMul_eq (blockZero h B₀ C₀) h0
    (x := fun b => PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b))
    (y := fun b => if B₀ b ≤ v then κ * cf ((r : ℤ) + B₀ b) else 0) (fun c => ?_)
  · exact congrFun key b
  simp only [blockZero, of_apply]
  rw [leftRecord_order_zero h r s B₀ C₀ hu c]
  by_cases hc : C₀ c ≤ v
  · have := hmark c hc
    rw [hsum] at this
    beta_reduce at this
    have e : ∑ b, (if B₀ b ≤ v then κ * cf ((r : ℤ) + B₀ b) else 0) * h (B₀ b - C₀ c) =
        κ * ∑ b, (if B₀ b ≤ v then cf ((r : ℤ) + B₀ b) * h (B₀ b - C₀ c) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [e]
    have : ∑ b, (if B₀ b ≤ v then cf ((r : ℤ) + B₀ b) * h (B₀ b - C₀ c) else 0) =
        -(cf ((r : ℤ) + s) * h (s - C₀ c)) := by linear_combination this
    rw [this]
    linear_combination (h (s - C₀ c)) * hκ
  · push Not at hc
    rw [hneg _ (by omega)]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    split_ifs with hb
    · rw [hneg _ (by omega), mul_zero]
    · simp

/-- **The order-one left record at a private row is `κ` times the left coframe.** -/
theorem leftRecord_private_eq_coframe (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (s v : ℤ) (hv : 0 ≤ v) (hsv : s ≤ v) (B₀ C₀ : Fin k → ℤ)
    (h0 : (blockZero h B₀ C₀).det ≠ 0)
    (hcard : Fintype.card {b : Fin k // v < B₀ b} = Fintype.card {c : Fin k // v < C₀ c})
    (cf : ℤ → K) (κ : K) (W : Finset ℤ)
    (hsum : ∀ f : ℤ → K, ∑ w ∈ W, f w = f s + ∑ b, if B₀ b ≤ v then f (B₀ b) else 0)
    (hcol : ∀ c, C₀ c ≠ 0 →
      ∑ b, cf (B₀ b) * h (B₀ b - C₀ c) + ∑ w ∈ W, cf ((r : ℤ) + w) * h ((r : ℤ) + w - C₀ c) = 0)
    (hmark : ∀ c, C₀ c ≤ v → ∑ w ∈ W, cf ((r : ℤ) + w) * h (w - C₀ c) = 0)
    (hκ : κ * cf ((r : ℤ) + s) = -1) (b : Fin k) (hb : v < B₀ b) :
    PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) = κ * cf (B₀ b) := by
  have hu : IsUnit (blockZero h B₀ C₀).det := isUnit_iff_ne_zero.mpr h0
  have hL0 := leftRecord_order_zero_eq h hneg r s v hsv B₀ C₀ h0 cf κ W hsum hmark hκ
  set D := blockZero h B₀ C₀ with hDdef
  set e : Fin k → K := fun b => PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) - κ * cf (B₀ b)
    with hedef
  set z : Fin k → K := fun c => ∑ b, e b * D b c with hzdef
  have hz : ∀ c, C₀ c ≠ 0 → z c = 0 := by
    intro c hc
    have o1 := leftRecord_order_one h r s B₀ C₀ hu c
    have h1 := hcol c hc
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
        -(cf ((r : ℤ) + s) * h ((r : ℤ) + s - C₀ c) +
          ∑ b, (if B₀ b ≤ v then cf ((r : ℤ) + B₀ b) * h ((r : ℤ) + B₀ b - C₀ c) else 0)) := by
      linear_combination h1
    rw [hsub]
    linear_combination o1' + (h ((r : ℤ) + s - C₀ c)) * hκ
  have hinv : e = Matrix.vecMul z D⁻¹ := by
    have : Matrix.vecMul e D = z := funext fun c => by simp [Matrix.vecMul, dotProduct, hzdef]
    rw [← this, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  have heb : e b = 0 := by
    rw [hinv]
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : C₀ c = 0
    · have := inv_entry_eq_zero_of_block D h0 (fun β => v < B₀ β) (fun j => v < C₀ j)
        hcard (fun β j hβ hj => by
          simp only [hDdef, blockZero, of_apply]
          exact hneg _ (by omega)) (σ := c) (by omega) (β := b) hb
      rw [this, mul_zero]
    · rw [hz c hc, zero_mul]
  have := heb
  simp only [hedef] at this
  linear_combination this

end SkewRibbonRecognition.Comparison
