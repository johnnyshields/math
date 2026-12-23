-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBLeftRecordFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBLeftRecordFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBLeftRecordFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBLeftRecord
import SkewRibbonRecognition.Completion.CaseBBlockZero
import SkewRibbonRecognition.Completion.ColumnZeroRelation

/-!
# The hypotheses of the dual left record, bundled

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`, for
the antitranspose.  `DualLeftRecordFlags` collects, for an alphabet `h`, listings `B₀ C₀`, a
coframe `cf`, a mark set `W` and a scalar `κ`, exactly the hypotheses of
`leftRecord_order_zero_eq` and `leftRecord_order_one_eq_coframe_all`.  The two conclusions follow
(`DualLeftRecordFlags.hL0`, `DualLeftRecordFlags.hL1`), in the form `dual_coframe_sum` consumes after
`κ = -1 / cf (r + s)`.

* `DualLeftRecordFlags`, `DualLeftRecordFlags.hL1`, `DualLeftRecordFlags.hL0`,
  `DualLeftRecordFlags.hL1'`, `hL0'` (the `-cf / cf(r+s)` forms).
* `detT_scale`: `det T(c h) = c^k det T(h)`, for the rescaled alphabet.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

structure DualLeftRecordFlags (h : ℤ → K) (r : ℕ) (s v : ℤ) (B₀ C₀ : Fin k → ℤ) (cf : ℤ → K)
    (W : Finset ℤ) (κ : K) : Prop where
  hneg : ∀ n, n < 0 → h n = 0
  hv : 0 ≤ v
  hsv : s ≤ v
  h0 : (blockZero h B₀ C₀).det ≠ 0
  hsum : ∀ f : ℤ → K, ∑ w ∈ W, f w = f s + ∑ b, if B₀ b ≤ v then f (B₀ b) else 0
  hcol : ∀ c, ∑ b, cf (B₀ b) * h (B₀ b - C₀ c) +
    ∑ w ∈ W, cf ((r : ℤ) + w) * h ((r : ℤ) + w - C₀ c) = 0
  hmark : ∀ c, C₀ c ≤ v → ∑ w ∈ W, cf ((r : ℤ) + w) * h (w - C₀ c) = 0
  hκ : κ * cf ((r : ℤ) + s) = -1

variable {h : ℤ → K} {r : ℕ} {s v : ℤ} {B₀ C₀ : Fin k → ℤ} {cf : ℤ → K} {W : Finset ℤ} {κ : K}

theorem DualLeftRecordFlags.hL1 (H : DualLeftRecordFlags h r s v B₀ C₀ cf W κ) (b : Fin k) :
    PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) = κ * cf (B₀ b) :=
  leftRecord_order_one_eq_coframe_all h H.hneg r s v H.hv H.hsv B₀ C₀ H.h0 cf κ W H.hsum H.hcol
    H.hmark H.hκ b

theorem DualLeftRecordFlags.hL0 (H : DualLeftRecordFlags h r s v B₀ C₀ cf W κ) (b : Fin k) :
    PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b) =
      if B₀ b ≤ v then κ * cf ((r : ℤ) + B₀ b) else 0 :=
  leftRecord_order_zero_eq h H.hneg r s v H.hsv B₀ C₀ H.h0 cf κ W H.hsum H.hmark H.hκ b

theorem DualLeftRecordFlags.hL1' (H : DualLeftRecordFlags h r s v B₀ C₀ cf W κ)
    (hcf : cf ((r : ℤ) + s) ≠ 0) (b : Fin k) :
    PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) = -cf (B₀ b) / cf ((r : ℤ) + s) := by
  rw [H.hL1]
  have : κ = -1 / cf ((r : ℤ) + s) := by rw [eq_div_iff hcf]; exact H.hκ
  rw [this]; ring

theorem DualLeftRecordFlags.hL0' (H : DualLeftRecordFlags h r s v B₀ C₀ cf W κ)
    (hcf : cf ((r : ℤ) + s) ≠ 0) (b : Fin k) :
    PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b) =
      if B₀ b ≤ v then -cf ((r : ℤ) + B₀ b) / cf ((r : ℤ) + s) else 0 := by
  rw [H.hL0]
  have : κ = -1 / cf ((r : ℤ) + s) := by rw [eq_div_iff hcf]; exact H.hκ
  rw [this]; split_ifs <;> ring

/-- Rescaling the alphabet by `c` rescales the Jacobi-Trudi determinant by `c ^ k`. -/
theorem detT_scale (c : K) (h : ℤ → K) (ξ ζ : Fin k → ℤ) :
    (Matrix.of fun i j => c * h (ξ i - ζ j) : Matrix (Fin k) (Fin k) K).det =
      c ^ k * (Matrix.of fun i j => h (ξ i - ζ j) : Matrix (Fin k) (Fin k) K).det := by
  have : (Matrix.of fun i j => c * h (ξ i - ζ j) : Matrix (Fin k) (Fin k) K) =
      c • (Matrix.of fun i j => h (ξ i - ζ j) : Matrix (Fin k) (Fin k) K) := by
    ext i j; simp
  rw [this, Matrix.det_smul]; simp


/-- **The bundle from the coframe relations.**  Let `X`, `Y` be the rows and columns of the dual
finer, `cf` its left coframe (killing every column `y ≠ 0` of `Y`), `G` a right null vector on the rows
(`∑_{y∈Y} G_y h(x-y) = 0` for `x ∈ X`, the chart numerator vanishing at the rows) with `G_0 ≠ 0`.
Suppose the rows decompose as the native rows and the marked rows shifted by `r`
(`hX`), the columns `r + C₀ c` for `C₀ c ≤ v` lie in `Y`, and the native rows are below `r`.  Then all
fields of `DualLeftRecordFlags` hold, the column `0` by `column_relation_of_right_null`. -/
theorem dualLeftRecordFlags_of_relations (h : ℤ → K) (hneg : ∀ n, n < 0 → h n = 0) (r : ℕ)
    (hr : 0 < r) (s v : ℤ) (hv : 0 ≤ v) (hsv : s ≤ v) (B₀ C₀ : Fin k → ℤ)
    (h0 : (blockZero h B₀ C₀).det ≠ 0) (cf G : ℤ → K) (W X Y : Finset ℤ) (κ : K)
    (hsum : ∀ f : ℤ → K, ∑ w ∈ W, f w = f s + ∑ b, if B₀ b ≤ v then f (B₀ b) else 0)
    (hκ : κ * cf ((r : ℤ) + s) = -1)
    (hX : ∀ f : ℤ → K, ∑ x ∈ X, f x = ∑ b, f (B₀ b) + ∑ w ∈ W, f ((r : ℤ) + w))
    (hC0 : ∀ c, 0 ≤ C₀ c) (hBr : ∀ b, B₀ b < r) (hY0 : (0 : ℤ) ∈ Y) (hCY : ∀ c, C₀ c ∈ Y)
    (hYhigh : ∀ c, C₀ c ≤ v → (r : ℤ) + C₀ c ∈ Y)
    (hcfY : ∀ y ∈ Y, y ≠ 0 → ∑ x ∈ X, cf x * h (x - y) = 0)
    (hG : ∀ x ∈ X, ∑ y ∈ Y, G y * h (x - y) = 0) (hG0 : G 0 ≠ 0) :
    DualLeftRecordFlags h r s v B₀ C₀ cf W κ where
  hneg := hneg
  hv := hv
  hsv := hsv
  h0 := h0
  hsum := hsum
  hκ := hκ
  hcol := by
    intro c
    have hmem : ∀ y ∈ Y, ∑ x ∈ X, cf x * h (x - y) = 0 := by
      intro y hy
      by_cases hy0 : y = 0
      · subst hy0
        exact column_relation_of_right_null h X Y cf G 0 hY0 hG0 hG hcfY
      · exact hcfY y hy hy0
    have := hmem (C₀ c) (hCY c)
    rw [hX (fun x => cf x * h (x - C₀ c))] at this
    exact this
  hmark := by
    intro c hc
    have hrz : (0 : ℤ) < r := by exact_mod_cast hr
    have hy0 : (r : ℤ) + C₀ c ≠ 0 := by have := hC0 c; omega
    have := hcfY _ (hYhigh c hc) hy0
    rw [hX (fun x => cf x * h (x - ((r : ℤ) + C₀ c)))] at this
    have hz : ∑ b, cf (B₀ b) * h (B₀ b - ((r : ℤ) + C₀ c)) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        rw [hneg _ (by have := hBr b; have := hC0 c; omega), mul_zero]
    rw [hz, zero_add] at this
    rw [← this]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 2; ring

end SkewRibbonRecognition.Comparison
