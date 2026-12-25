/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RowFiber.lean (cited tensor)
import SkewGluing.EqualPeriods
import SkewGluing.RowInner

/-!
# The marked fiber of a row inner

Formalizes the row-inner reduction in `shields-2026-skew-restoration-tensor.tex`, «Restoration on
the specified diagram» (`sec:transfer`). Both branches of the prescribed marked fiber are counted
as diagrams up to translation, using the affine row action and its Schur-class transport.
-/

namespace SkewRestorationTensor

open SkewGluing

/-- Every legal mark on a row inner with at least two cells is a placed row mark. -/
theorem exists_row_mark_of_row_inner {ω : MarkedInner} (hω : ω.IsLegal) (hcard : 2 ≤ ω.E.card)
    (hrow : ∃ i : ℤ, ∀ x ∈ ω.E, x.1 = i) : ∃ s u, ω.IsRowMark s u := by
  obtain ⟨i, hi⟩ := hrow
  obtain ⟨lo, hi', hle, _, _, ht⟩ :=
    exists_eq_translate_rowCells hω.1.1.1 hω.1.1.2.1 hi
  let m := (hi' - lo + 1).toNat
  have hmZ : (m : ℤ) = hi' - lo + 1 := Int.toNat_of_nonneg (by omega)
  have hE : ω.E = translate (i, lo) (rowCells 0 m) := by rw [hmZ]; exact ht
  have hEc : ω.E.card = m := by
    rw [hE, SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _),
      rowCells, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab),
      Int.card_Ico, sub_zero, Int.toNat_natCast]
  obtain ⟨s, hs⟩ := hω.exists_isRowMark hE (hEc ▸ hcard)
  exact ⟨s, (i, lo), hs⟩

/-- Schur equality transports a proper chart whose inner is a placed row, retaining the exact mark
and the outer Schur function (`sec:transfer`). -/
theorem exists_row_chart_of_schur_eq {F H : Diagram} {χ : Chart} {s : RowShift} {u : ℤ × ℤ}
    (hχ : χ.IsProperLegal) (hrow : χ.ω.IsRowMark s u) (hF : χ.IsChartOf F)
    (hH : IsConnectedSkew H) (hHF : cellSchur H = cellSchur F) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω = χ.ω ∧
      cellSchur ψ.D = cellSchur χ.D := by
  obtain ⟨t, ht⟩ := hF
  obtain ⟨hD, hDcard, hEcard, hlegal⟩ := hχ
  have lift {B : Diagram} (hB : IsConnectedSkew B) :
      ∃ a, χ.ω.compose B = translate a (liftCells s B) := by
    obtain ⟨v, hv⟩ := rowMark_compose_eq_liftCells s hB
    exact ⟨u + v, by rw [hrow.compose hB.2.1, hv, translate_translate]⟩
  obtain ⟨a, ha⟩ := lift hD
  rw [ht, cellSchur_translate] at hHF
  change cellSchur H = cellSchur (χ.ω.compose χ.D) at hHF
  rw [ha, cellSchur_translate] at hHF
  obtain ⟨B, hB, hBD, v, hv⟩ := exists_liftCells_of_cellSchur_eq s hD hH hHF
  have hDhom := isWeightedHomogeneous_cellSchur hD.1
  have hBhom := isWeightedHomogeneous_cellSchur hB.1
  rw [hBD] at hBhom
  have hn : cellSchur χ.D ≠ 0 := by
    rw [cellSchur_of_isConnectedSkew hD]
    exact (barekatIrreducibility _ _).ne_zero
  have hcard := MvPolynomial.IsWeightedHomogeneous.inj_right hn hBhom hDhom
  obtain ⟨b, hb⟩ := lift hB
  refine ⟨⟨B, χ.ω⟩, ⟨hB, hcard.symm ▸ hDcard, hEcard, hlegal⟩, ⟨v - b, ?_⟩, rfl, hBD⟩
  change H = translate (v - b) (χ.ω.compose B)
  rw [hb, translate_translate, sub_add_cancel, hv]

/-- The row action and its inverse identify the whole marked fiber for a legal placed row mark.
No restoration or divisor statement is needed in this case. -/
theorem row_mark_fiber_eq {χ : Chart} {s : RowShift} {u : ℤ × ℤ}
    (hχ : χ.IsProperLegal) (hrow : χ.ω.IsRowMark s u) :
    {H | IsConnectedSkew H ∧ cellSchur H = cellSchur χ.parent} =
      fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hD := hχ.1
  have hlegal := hχ.2.2.2
  have lift {B : Diagram} (hB : IsConnectedSkew B) :
      ∃ t, χ.ω.compose B = translate t (liftCells s B) := by
    obtain ⟨v, hv⟩ := rowMark_compose_eq_liftCells s hB
    refine ⟨u + v, ?_⟩
    rw [hrow.compose hB.2.1, hv, translate_translate]
  have schur {B : Diagram} (hB : IsConnectedSkew B) :
      cellSchur (χ.ω.compose B) = cellSchur (liftCells s B) := by
    obtain ⟨v, hv⟩ := lift hB
    rw [hv, cellSchur_translate]
  ext H
  constructor
  · rintro ⟨hH, hHF⟩
    have chart : χ.IsChartOf χ.parent := ⟨0, translate_zero.symm⟩
    obtain ⟨ψ, hψ, ⟨v, hv⟩, hmark, hBD⟩ :=
      exists_row_chart_of_schur_eq hχ hrow chart hH hHF
    exact ⟨ψ.parent, ⟨ψ.D, hψ.1, hψ.2.1, hBD, Or.inl (by rw [Chart.parent, hmark])⟩, v, hv⟩
  · rintro ⟨Y, ⟨B, hB, -, hBschur, rfl | rfl⟩, v, rfl⟩
    · refine ⟨isConnectedSkew_translate v (hlegal.isConnectedSkew_compose hB), ?_⟩
      change cellSchur (translate v (χ.ω.compose B)) = cellSchur (χ.ω.compose χ.D)
      rw [cellSchur_translate, schur hB, schur hD]
      exact cellSchur_liftCells_eq s hB hD hBschur
    · have hrot := MarkedInner.isLegal_rotate hlegal
      refine ⟨isConnectedSkew_translate v (hrot.isConnectedSkew_compose hB), ?_⟩
      change cellSchur (translate v (χ.ω.rotate.compose B)) = cellSchur (χ.ω.compose χ.D)
      rw [cellSchur_translate]
      have hr := MarkedInner.rotate_compose (isConnectedSkew_rotate hB).2.1 χ.ω
      rw [rotate_rotate] at hr
      rw [hr, cellSchur_rotate, schur (isConnectedSkew_rotate hB), schur hD]
      exact cellSchur_liftCells_eq s (isConnectedSkew_rotate hB) hD
        ((cellSchur_rotate B).trans hBschur)

end SkewRestorationTensor
