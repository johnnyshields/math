/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutLeaf

/-!
# The heads of a leaf

On a leaf `[a, a + b + c]` of the lower comparison of `lem:two-cuts`, by `eq:local-block` and the
gauges through `c`: the entries of the word on the two heads of the leaf are those of the intrinsic
word, transformed in one variable only.  The reciprocal border of `eq:local-block` drops out.

* `leaf_first_head`: the rows `0 < x ≤ c`.
* `leaf_second_head`: the columns `j < l` with `l - j ≤ c`.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c x j : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- **The first head of a leaf.** -/
theorem leaf_first_head (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l) (ha : b ∣ a)
    (el : l = b + c) (x0 : 0 < x) (xc : x ≤ c) (jl : j ≤ l) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j))
      = ∑ q ∈ range (l - j + 1), coeff (l - j - q) (M.left.mu h.left)
          * SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) x q := by
  have gauges := leaf_gauges L least cb M ha el L.span
  have block := M.left.local_block h.left h.span_left (x := x) (y := l - j) (by omega) (by omega)
  rw [show a + l - (l - j) = a + j by omega] at block
  have ν0 : coeff 0 (M.left.nu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1]
  rw [block, sum_eq_single_of_mem x (self_mem_range_succ _)]
  · refine sum_congr rfl fun q _ => ?_
    rw [Nat.sub_self, ν0, one_mul, ite_eq_right (fun e => x0.ne' e.1), sub_zero]
  · intro p hp ne
    rw [mem_range] at hp
    refine sum_eq_zero fun q _ => ?_
    rw [(gauges (x - p) (by omega) (by omega)).1, zero_mul, zero_mul]

/-- **The second head of a leaf.** -/
theorem leaf_second_head (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l) (ha : b ∣ a)
    (el : l = b + c) (xl : x ≤ l) (jl : j < l) (jc : l - j ≤ c) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j))
      = ∑ p ∈ range (x + 1), coeff (x - p) (M.left.nu h.left)
          * SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) p (l - j) := by
  have gauges := leaf_gauges L least cb M ha el L.span
  have block := M.left.local_block h.left h.span_left (x := x) (y := l - j) xl (by omega)
  rw [show a + l - (l - j) = a + j by omega] at block
  have μ0 : coeff 0 (M.left.mu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).2]
  rw [block]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single_of_mem (l - j) (self_mem_range_succ _)]
  · rw [Nat.sub_self, μ0, mul_one, ite_eq_right (fun e => by omega), sub_zero]
  · intro q hq ne
    rw [mem_range] at hq
    rw [(gauges (l - j - q) (by omega) (by omega)).2, mul_zero, zero_mul]

end SkewExistenceAyb.CutDomains
