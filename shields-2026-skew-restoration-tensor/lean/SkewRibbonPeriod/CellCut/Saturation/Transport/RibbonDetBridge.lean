-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/RibbonDetBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/RibbonDetBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/RibbonDetBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.RibbonBridge
import SkewRibbonPeriod.CellCut.Saturation.Contraction.RibbonCoarsening

/-!
# The ribbon determinant is the signed ribbon polynomial

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:cell-coarsenings` for the minimum child.

The determinant of a ribbon with row boundaries `P` and `n` rows is `(-1)^(n-1)` times the ribbon
coarsening polynomial of area `P n - P 0` whose cut set is `{P k - P 0 : 0 < k < n}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

theorem ribbonDet_shift (P : ℕ → ℤ) (n : ℕ) :
    ribbonDet (fun a => P a - P 0) n = ribbonDet P n := by
  unfold ribbonDet ribbonArr
  congr 2
  ext i j
  congr 1
  ring_nf

theorem boundaryProd_eq_blockLens (P : ℕ → ℤ) :
    ∀ l : List ℕ, boundaryProd P l = ((blockLens P l).map complete).prod := by
  intro l
  induction l with
  | nil => simp [boundaryProd, blockLens]
  | cons p t ih =>
    cases t with
    | nil => simp [boundaryProd, blockLens]
    | cons q t' =>
      have : boundaryProd P (p :: q :: t') = complete (P p - P q) * boundaryProd P (q :: t') := by
        simp [boundaryProd]
      rw [this, ih, blockLens, List.map_cons, List.prod_cons]

/-- **The ribbon determinant** in terms of `ribQ`. -/
theorem ribbonDet_eq_ribQ_shift {P : ℕ → ℤ} (hP : StrictMono P) {n : ℕ} (hn : 1 ≤ n) :
    ribbonDet P n = (-1) ^ (n - 1) *
      ribQ ((Ioo 0 n).image fun k => (P k - P 0).toNat) (P n - P 0).toNat := by
  have hP' : StrictMono (fun a => P a - P 0) := fun a b h => by
    have := hP h; simp only; omega
  have h0 : (fun a => P a - P 0) 0 = 0 := by simp
  rw [← ribbonDet_shift P n, ribbonDet_eq_sum hP' hn]
  have := ribQ_image_eq hP' h0 n
  rw [this, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.mem_powerset] at hK
  have hcard : K.card ≤ n - 1 := by
    have := Finset.card_le_card hK
    simpa using this
  rw [boundaryProd_eq_blockLens]
  have : (-1 : CompleteRing) ^ (n - 1) * (-1) ^ K.card =
      (-1) ^ (n - 1 - K.card) := by
    rw [← pow_add]
    obtain ⟨j, hj⟩ : ∃ j, n - 1 = K.card + j := ⟨n - 1 - K.card, by omega⟩
    rw [hj, Nat.add_sub_cancel_left]
    have : K.card + j + K.card = 2 * K.card + j := by ring
    rw [this, pow_add, pow_mul]
    simp
  rw [← mul_assoc, this]

end SkewRibbonPeriod
