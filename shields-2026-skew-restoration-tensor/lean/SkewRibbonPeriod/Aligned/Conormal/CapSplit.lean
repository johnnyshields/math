-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/CapSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/CapSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/CapSplit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.TailCoframe
import SkewRibbonPeriod.Aligned.Conormal.WindowChain

/-!
# Truncated cap products split into their windows

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): "The left
endpoint numerator retains the upper source window and the lower window of `G_1`", and likewise for
the consecutive and right endpoint numerators.  Modulo `z^q` a cap product depends only on the
coefficients of its two coframes below `z^q`.

* `TruncEq.mul`: congruence modulo `z^q` is compatible with products.
* `srcR_truncEq_tail`: below a separation at `k` whose columns `C_j < q` are exactly those from `k`,
  the lower coframe is the lower coframe of the tail lists modulo `z^q`, and the tail coframe has
  degree below `q`.
* `srcL_truncEq_head`: the reflected statement for the upper coframe, through
  `srcL_eq_srcR_rev`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Polynomial Response

/-- **Congruence modulo `z^q` is multiplicative.** -/
theorem TruncEq.mul {K : Type*} [Field K] {q : ℕ} {a a' b b' : K[X]} (ha : TruncEq q a a')
    (hb : TruncEq q b b') : TruncEq q (a * b) (a' * b') := by
  intro t ht
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [ha x.1 (by omega), hb x.2 (by omega)]

variable {n : ℕ} {I C : Fin n → ℤ}

/-- **The lower coframe modulo `z^q` is the tail's.** -/
theorem srcR_truncEq_tail (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {k : ℕ} (hk : k ≤ n) (hsep : SeparatedAt I C k) {q : ℕ} (hq : 0 < q)
    (hcut : ∀ j : Fin n, C j < q ↔ k ≤ (j : ℕ)) :
    TruncEq q (srcR I C) (srcR (I ∘ tailIdx n k hk) (C ∘ tailIdx n k hk)) ∧
      (srcR (I ∘ tailIdx n k hk) (C ∘ tailIdx n k hk)).natDegree < q := by
  refine ⟨fun t ht => srcR_coeff_tail hI hC hle hpos hk hsep (c := q - 1)
    (fun j hj => (hcut j).1 (by omega)) (by omega), ?_⟩
  have := srcR_tail_natDegree_le (I' := I ∘ tailIdx n k hk) (C' := C ∘ tailIdx n k hk)
    (c := q - 1) fun j => by
      have := (hcut (tailIdx n k hk j)).2 (by simp [tailIdx])
      simp only [Function.comp_apply]; omega
  omega

end SkewRibbonPeriod
