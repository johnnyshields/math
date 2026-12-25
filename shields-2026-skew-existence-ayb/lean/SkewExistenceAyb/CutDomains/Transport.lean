/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutLeaf
import SkewExistenceAyb.Offsets.TwoDomains

/-!
# Two domains of the lower comparison

For a wide item of the comparison of `lem:two-cuts` whose two gauges are one below `b`
(`subsec:full-domains`, `subsec:full-ordered`):

* `child_weights`: the weights of the item and of the word agree below order `b`.
* `xM_item_agree`: the individual differences of cost below `b` (entries `(x, j)` with
  `x < j + b`) agree in the two domains.  For `x < j` both vanish by the reach.
* `child_deriv`: their derivatives in the two domains agree, when the differentiated value uses
  letters below `L` and the weight index satisfies `L ≤ t + b`.
-/

namespace SkewExistenceAyb.CutDomains

open Finset SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b x j : ℕ} {h : Coequal F G N}
  {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- The weights of the item and of the word agree below order `b`. -/
theorem child_weights (M : Matched (D := D) (D' := D') h a l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) :
    ∀ m < b, coeff m (wS h.left)⁻¹ = coeff m (wS M.coequal.left)⁻¹ := fun m hm =>
  (Offsets.coeff_wS_inv_item M.left h.left ν1 μ1 m hm).symm

/-- **The individual differences of cost below `b` agree in the two domains.** -/
theorem xM_item_agree (reach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0)
    (M : Matched (D := D) (D' := D') h a l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) (gl : 2 * b ≤ l)
    (xl : x < l) (j0 : 0 < j) (jl : j ≤ l) (cost : x < j + b) :
    SkewExistenceAyb.ent h.xM (a + x) (N - (a + j))
      = SkewExistenceAyb.ent M.coequal.xM x (l - j) := by
  have child := item_reach reach M
  have block := xM_local_of_gauge (g := b) M (lower_mu_agree reach M) ν1 μ1 gl (x := x)
    (y := l - j) (by omega) (by omega) (Or.inl (by omega))
  rw [show a + l - (l - j) = a + j by omega] at block
  have c0 := constantCoeff_nu M.left h.left
  have one : coeff 0 (M.left.nu h.left) = 1 ∧ coeff 0 (M.left.mu h.left) = 1 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using c0
  have low : ∀ p ≤ x, ∀ q ≤ l - j, (p ≠ x ∨ q ≠ l - j) →
      coeff (x - p) (M.left.nu h.left) * coeff (l - j - q) (M.left.mu h.left)
        * SkewExistenceAyb.ent M.coequal.xM p q = 0 := by
    intro p hp q hq ne
    by_cases s : p + q + 0 < l
    · rw [child p q s, mul_zero]
    by_cases px : p = x
    · have qy : q ≠ l - j := ne.resolve_left (not_not_intro px)
      rw [μ1 (l - j - q) (by omega) (by omega), mul_zero, zero_mul]
    · rw [ν1 (x - p) (by omega) (by omega), zero_mul, zero_mul]
  rw [block, sum_eq_single_of_mem x (self_mem_range_succ _),
    sum_eq_single_of_mem (l - j) (self_mem_range_succ _), Nat.sub_self, Nat.sub_self, one.1,
    one.2, one_mul, one_mul]
  · intro q hq ne
    rw [mem_range] at hq
    exact low x le_rfl q (by omega) (Or.inr ne)
  · intro p hp ne
    rw [mem_range] at hp
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    exact low p (by omega) q (by omega) (Or.inl ne)

/-- **The derivatives in the two domains agree** on differentiated values of cost below `b`. -/
theorem child_deriv (M : Matched (D := D) (D' := D') h a l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) (gl : 2 * b ≤ l)
    (xl : x < l) (j0 : 0 < j) (jl : j ≤ l) (cost : x < j + b) {t L : ℕ} (tl : t ≤ l) (Ll : L ≤ l)
    (Lt : L ≤ t + b)
    (letters : ∀ n : ℕ, L ≤ n →
      dh n.toPNat' (SkewExistenceAyb.ent h.xM (a + x) (N - (a + j))) = 0) :
    (h.board 0 hreach).deriv (a + x) (N - (a + j)) (N - t)
      = (M.coequal.board 0 (item_reach hreach M)).deriv x (l - j) (l - t) := by
  have := M.lt_top
  exact deriv_eq_deriv h M.coequal hreach (item_reach hreach M) (by omega) tl (by omega) Ll
    (xM_item_agree hreach M ν1 μ1 gl xl j0 jl cost) letters fun m hm =>
      child_weights M ν1 μ1 m (by omega)

end SkewExistenceAyb.CutDomains
