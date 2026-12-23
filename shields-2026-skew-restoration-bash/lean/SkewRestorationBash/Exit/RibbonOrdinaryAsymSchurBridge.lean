/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.WholeProductConverse
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# Equal wholes from equal cap products of two connected diagrams

The whole cap product of a connected diagram is the product of its own physical coframe and that
of its half-turn.  Equal products below the span of two connected diagrams of one span give equal
Schur functions.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The whole cap product is the product of the two physical coframes. -/
theorem wholeCapProduct_eq_physical {X : Diagram} (hX : IsConnectedSkew X) :
    wholeCapProduct X = cellPhysicalCoframe X * cellPhysicalCoframe (rotate X) := by
  unfold wholeCapProduct
  rw [(no_tail_intrinsic_coframe_pair X hX).1, (no_tail_intrinsic_coframe_pair X hX).2]

/-- Equal physical cap products below the span give equal Schur functions. -/
theorem cellSchur_eq_of_physical_products {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (hS : span X = span Y)
    (h : ∀ k < span X, (cellPhysicalCoframe X * cellPhysicalCoframe (rotate X)).coeff k =
      (cellPhysicalCoframe Y * cellPhysicalCoframe (rotate Y)).coeff k) :
    cellSchur X = cellSchur Y := by
  refine ((whole_product_equivalence_of_connected hX hY hS).2.1).mpr fun k hk => ?_
  rw [wholeCapProduct_eq_physical hX, wholeCapProduct_eq_physical hY]
  exact h k hk

end SkewRestorationBash
