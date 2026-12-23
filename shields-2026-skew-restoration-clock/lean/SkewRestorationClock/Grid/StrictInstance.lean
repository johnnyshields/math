/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.PairedFromSchur
import SkewRestorationClock.Grid.RatioConst
import SkewRestorationClock.Probes.N20Coframe

/-!
# A witness for the hypotheses of `strict_product_of_schur`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:strict-product`).

All hypotheses of `strict_product_of_schur` hold together when the source, trial, maximum whole,
counterpart and both row strips are one connected diagram `R₀` and every coarse input is `1`
(`strict_product_degenerate`).  This witnesses joint satisfiability only: the strip shapes are the
trivial ones, and the ratios of the conclusion are `1`.  `strict_product_pair` is the instance at
the row strip `pairMark' ∘ (7)` of the mark `pairMark'` (period `3`, width `2`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Strip SkewRestorationClock.Domino PowerSeries

/-- **Joint satisfiability of the hypotheses of `strict_product_of_schur`.** -/
theorem strict_product_degenerate {p : ℕ} (hp : p ≠ 0) {R₀ : Diagram} (hR : IsConnectedSkew R₀)
    {n : ℕ} (hn : n ≤ Prof.span (cellProfile R₀).2 + 1) :
    GriddedBelow p n
      ((unitU (Prof.span (cellProfile R₀).2) (Prof.properPaddedInverse (cellProfile R₀).2)
          jtSeries * (diagU R₀)⁻¹) *
        (unitU (Prof.span (cellProfile R₀).2)
            (antiT (Prof.properPaddedInverse (cellProfile R₀).2)) jtSeries *
          (unitU (Prof.span (cellProfile R₀).2) (antiT (bdL R₀)) jtSeries)⁻¹)) := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  have h1 : coeff 0 (1 : LambdaField⟦X⟧) = 1 := by simp
  have e : ∀ B : Diagram, ∀ k, coeff k (diagU B * gridExpand p (1 : LambdaField⟦X⟧)) =
      coeff k (diagU B) := fun B k => by rw [gridExpand_one hp0, mul_one]
  have e' : ∀ B : Diagram, ∀ k, coeff k (unitU (Prof.span (cellProfile B).2) (antiT (bdL B))
      jtSeries * gridExpand p (1 : LambdaField⟦X⟧)) =
      coeff k (unitU (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries) :=
    fun B k => by rw [gridExpand_one hp0, mul_one]
  exact strict_product_of_schur (f := (cellProfile R₀).2.schur) hp
    (P₁ := (cellProfile R₀).2) (P₂ := (cellProfile R₀).2) rfl hn
    (BF := R₀) (BT := R₀) (BY := R₀) (BY' := R₀) (RE := R₀) (RK := R₀)
    (lF := 1) (lF' := 1) (lT := 1) (lT' := 1) (lY := 1) (lY' := 1) (lY2 := 1) (lY2' := 1)
    rfl hR hR hR hR h1 h1 h1 h1 h1 h1 h1 h1
    (fun k _ => (e R₀ k).symm) (fun k _ => (e' R₀ k).symm) (fun k _ => (e R₀ k).symm)
    (fun k _ => (e' R₀ k).symm) (fun k _ => (e R₀ k).symm) (fun k _ => (e' R₀ k).symm)
    (fun k _ => (e R₀ k).symm) (fun k _ => (e' R₀ k).symm) rfl (span_pos' _)
    ⟨1, by simp⟩ ⟨1, by simp⟩ hn

open SkewRestorationClock.Probes SkewRestorationClock.Cell in
/-- **The witness at the row strip `pairMark' ∘ (7)`** (period `3`, `n = 9`). -/
theorem strict_product_pair :
    GriddedBelow 3 9
      ((unitU (Prof.span (cellProfile (pairMark'.compose (skewOf [7] []))).2)
          (Prof.properPaddedInverse (cellProfile (pairMark'.compose (skewOf [7] []))).2)
          jtSeries * (diagU (pairMark'.compose (skewOf [7] [])))⁻¹) *
        (unitU (Prof.span (cellProfile (pairMark'.compose (skewOf [7] []))).2)
            (antiT (Prof.properPaddedInverse (cellProfile (pairMark'.compose (skewOf [7] []))).2))
            jtSeries *
          (unitU (Prof.span (cellProfile (pairMark'.compose (skewOf [7] []))).2)
            (antiT (bdL (pairMark'.compose (skewOf [7] [])))) jtSeries)⁻¹)) := by
  obtain ⟨hR, -, hsp, -⟩ := pair_row_words
  have hB := pairMark'_legal.isConnectedSkew_compose hR
  refine strict_product_degenerate (by norm_num) hB ?_
  rw [span_cellProfile hB, hsp]
  norm_num

end SkewRestorationClock.Grid
