-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLeftOrderZeroLanding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLeftOrderZeroLanding.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLeftOrderZeroLanding.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordGen
import SkewRibbonRecognition.Cofaces.OrdinaryLeftOrderZero

/-!
# The order-zero left record of an ordinary finer at the landing lists

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`: the order-zero left
record `[u⁰] L_b = -cf_{r+B₀ b} / cf_{r+s}` at a mark row `B₀ b ≤ v` and `0` at a private row, for
arbitrary listings of the native rows and columns and letters whose rotated proper matrix and
constant block are invertible.

* `leftRecord_order_zero_ordinary_det`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section LocalBlock

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph hneg

/-- **The first-order left record of an ordinary finer at a private row is `-cf_b / cf_{r+s}`**, with
`cf` the left coframe of `J`.  The listings `B₀`, `C₀` of the native rows and columns are arbitrary. -/
theorem leftRecord_order_zero_ordinary_det {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (h0 : (blockZero hk B₀ C₀).det ≠ 0)
    (hdetT : (jtK hk (properRows (cellProfile μ.E).2.rotate)
      (properCols (cellProfile μ.E).2.rotate)).det ≠ 0)
    (hcf0 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0)
    (b : Fin k) :
    PowerSeries.coeff 0 (leftRecord hk μ.period.toNat s B₀ C₀ b) =
      if B₀ b ≤ (μ.width : ℤ) then
        (-1 / cfK hk (cellProfile μ.E).2 (μ.period + s)) * cfK hk (cellProfile μ.E).2 (μ.period + B₀ b)
      else 0 := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hcol := ordinary_col_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hsW : s ∈ ordMarkRows μ s := mem_ordMarkRows.2 (Or.inl rfl)
  have key := leftRecord_order_zero_val_of_flags hk hneg μ.period.toNat s t μ.width (by omega) hsv
    (by omega) (by omega) (betaX μ.E) (betaY μ.E) (ordMarkRows μ s) hXlow
    (by rw [hrz]; exact hXr) (by rw [hrz]; exact hXhigh) (by rw [hrz]; exact hWX)
    (fun w => mem_ordMarkRows) hsX B₀ C₀ hBi (by rw [hrz]; exact hB) (by rw [hrz]; exact hC)
    (by rw [hrz]; exact hcol) h0 (cfK hk (cellProfile μ.E).2) ?_ (by rw [hrz]; exact hcf0) b
  · rw [hrz] at key; exact key
  · intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfK_relation_det hk _ hdetT k''




end LocalBlock

end SkewRibbonRecognition
