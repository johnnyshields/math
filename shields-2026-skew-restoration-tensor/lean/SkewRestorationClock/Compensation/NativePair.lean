/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/NativePair.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.HeadsOfHeads
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The nonspanning reference on a free pair: the algebraic reductions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:native-pair`): "With this choice for `A, B`, each unreturned doubly free
pair has exact projections `A + X_i, B - X_i`, with `X_i[0,w] = 0`." and, in the proof, "A doubly
nonspanning sum would be the affine interpolation of the two native paired sums at zero corner,
with coefficient `l_0/(l_0 - l_1)` on the second.  This is nonconstant in `h_w`. ... Both traces are
constant on each actual pair.  But the two native ranks differ in the ordinary cases, and in the
mixed cases the weights differ by the nonzero phase gap.  ...  This contradicts the interpolation."

What is proved here is the algebra that does not depend on the board:

* `doubly_nonspanning_split`: if the paired sum of the two head blocks is `A + A^* + μ E_0` and both
  heads have the corner of the reference (both corners nonspanning), then `μ = 0` and the heads are
  `A + X`, `A^* - X` with `corner X = 0`.
* `interp_coeff_of_corner_zero`: the interpolation coefficient `l_0/(l_0 - l_1)`.
* `native_traces_eq_of_interp`: if a sum `S = N_0 + t (N_1 - N_0)` and both native sums have trace
  in a subfield that omits the coefficient `t`, then `tr N_0 = tr N_1`.

Not proved here: that a doubly free pair with a spanning member is native, that one of the two
native choices is nonspanning when a nonspanning pair remains, that the interpolation coefficient is
nonconstant in `h_w`, and that the native ranks or weights differ; these are statements about the
boards of the mate and the evaluated coframes.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

theorem corner_add_apply (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    corner (A + B) = corner A + corner B := by simp [corner]

/-- **Exact projections at a doubly nonspanning pair.**  If the paired sum is `A + A^* + μ E_0` and
both heads have the corner of the reference, then `μ = 0`, `B_i^+ = A + X_i`, `B_i^- = A^* - X_i`
with `X_i[0, w] = 0`. -/
theorem doubly_nonspanning_split {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A Bp Bm : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : K)
    (hpair : Bp + Bm = A + adj (gram w W) A + μ • E0 w W)
    (hcP : corner Bp = corner A) (hcM : corner Bm = corner (adj (gram w W) A)) :
    μ = 0 ∧ ∃ Xd : Matrix (Fin (w + 1)) (Fin (w + 1)) K, corner Xd = 0 ∧ Bp = A + Xd ∧
      Bm = adj (gram w W) A - Xd := by
  have h := congrArg corner hpair
  simp only [corner_add_apply, corner_smul, corner_E0, hcP, hcM] at h
  have hμ : μ * constantCoeff W = 0 := by linear_combination (-1 : K) * h
  have hμ0 : μ = 0 := (mul_eq_zero.mp hμ).resolve_right hW
  refine ⟨hμ0, Bp - A, by rw [corner_sub, hcP, sub_self], by abel, ?_⟩
  rw [hμ0, zero_smul, add_zero] at hpair
  have : Bm = A + adj (gram w W) A - Bp := by rw [← hpair]; abel
  rw [this]; abel

/-- **The interpolation coefficient.**  If `S = N_0 + t (N_1 - N_0)` has zero corner and the two
native sums have corners `c_0 ≠ c_1`, then `t = c_0 / (c_0 - c_1)`. -/
theorem interp_coeff_of_corner_zero (N0 N1 S : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (t : K)
    (hS : S = N0 + t • (N1 - N0)) (hz : corner S = 0) (hc : corner N0 ≠ corner N1) :
    t = corner N0 / (corner N0 - corner N1) := by
  rw [hS, corner_add_apply, corner_smul, corner_sub] at hz
  have h2 : corner N0 - corner N1 ≠ 0 := sub_ne_zero.mpr hc
  rw [eq_div_iff h2]
  linear_combination (-1 : K) * hz

/-- A convex-type combination with coefficient outside a subfield has equal endpoints. -/
theorem interp_eq_of_not_mem {F : Type*} [Field F] (F0 : Subfield F) {a b s t : F}
    (ha : a ∈ F0) (hb : b ∈ F0) (hs : s ∈ F0) (ht : t ∉ F0) (h : s = a + t * (b - a)) :
    a = b := by
  by_contra hab
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  apply ht
  have : t = (s - a) / (b - a) := by
    rw [eq_div_iff hba]
    linear_combination (-1 : F) * h
  rw [this]
  exact F0.div_mem (F0.sub_mem hs ha) (F0.sub_mem hb ha)

/-- **Constant traces force equal native traces.**  If the sum `S` is the interpolation
`N_0 + t (N_1 - N_0)` of the two native sums with a coefficient `t` outside a subfield `F_0`, and
the traces of `S`, `N_0`, `N_1` lie in `F_0` (they do not involve the letter `h_w`), then the two
native traces agree. -/
theorem native_traces_eq_of_interp {F : Type*} [Field F] (F0 : Subfield F) {n : Type*}
    [Fintype n] [DecidableEq n] (N0 N1 S : Matrix n n F) (t : F)
    (hS : S = N0 + t • (N1 - N0)) (h0 : N0.trace ∈ F0) (h1 : N1.trace ∈ F0)
    (hs : S.trace ∈ F0) (ht : t ∉ F0) : N0.trace = N1.trace := by
  refine interp_eq_of_not_mem F0 h0 h1 hs ht ?_
  rw [hS, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]

end SkewRestorationClock.Compensation
