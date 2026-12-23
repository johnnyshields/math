import SkewAreaInduction.PhysicalObservations
import SkewAreaInduction.JointInduction

/-!
# Area receipts for an inactive-row wrapper

The complete input lists are native flags of three actual connected diagrams. The parent and
terminal comparisons are separate. Their areas determine the prefix area, not its function.
-/

namespace SkewAreaInduction

open SkewGluing
open scoped BigOperators

private theorem nativeRows_card (D : Diagram) : (nativeRows D).card = (nativeColumns D).card := by
  rw [nativeRows, nativeColumns, Finset.card_image_of_injective _ (cellProfile D).2.xi_strictAnti.injective,
    Finset.card_image_of_injective _ (cellProfile D).2.zeta_strictAnti.injective]

/-- Physical inactive-row replacement at the actual prefix terminal `z`.
The two native list equalities describe the entire parent, rather than an inferred fragment. -/
structure InactiveWrapper (F P Q : Diagram) (z j : ℤ) : Prop where
  parent_connected : IsConnectedSkew F
  prefix_connected : IsConnectedSkew P
  terminal_connected : IsConnectedSkew Q
  prefix_end : z = (span P : ℤ)
  prefix_span_pos : 0 < z
  terminal_span_pos : 0 < (span Q : ℤ)
  row_entrance : z ≤ j
  row_before_terminal : j < z + (span Q : ℤ)
  row_disjoint : Disjoint (insert j ((nativeRows P).erase z)) ((nativeRows Q).image (z + ·))
  row_fresh : j ∉ (nativeRows P).erase z
  column_disjoint : Disjoint (nativeColumns P) ((nativeColumns Q).image (z + ·))
  rows : nativeRows F = insert j ((nativeRows P).erase z) ∪ (nativeRows Q).image (z + ·)
  columns : nativeColumns F = nativeColumns P ∪ (nativeColumns Q).image (z + ·)

/-- Area adds with the actual nonnegative displacement of the inserted row, even at `j = z`. -/
theorem InactiveWrapper.area {F P Q : Diagram} {z j : ℤ} (h : InactiveWrapper F P Q z j) :
    (F.card : ℤ) = P.card + (j - z) + Q.card := by
  have image_sum (s : Finset ℤ) : ∑ x ∈ s.image (z + ·), x = (s.card : ℤ) * z + ∑ x ∈ s, x := by
    rw [Finset.sum_image (fun _ _ _ _ he => add_left_cancel he), Finset.sum_add_distrib]
    simp
  have hz : z ∈ nativeRows P := by
    obtain ⟨v, hv⟩ := h.prefix_connected.exists_translate_cells
    have hspan : span P = span (cellProfile P).2.cells := by
      conv_lhs => rw [hv]
      exact span_translate _
    rw [h.prefix_end, hspan, (cellProfile P).2.span_cells, nativeRows]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hp := Finset.sum_erase_add (s := nativeRows P) (f := id) hz
  change (∑ x ∈ (nativeRows P).erase z, x) + z = ∑ x ∈ nativeRows P, x at hp
  rw [area_of_native_flags h.parent_connected, area_of_native_flags h.prefix_connected,
    area_of_native_flags h.terminal_connected,
    h.rows, h.columns, Finset.sum_union h.row_disjoint, Finset.sum_union h.column_disjoint,
    Finset.sum_insert h.row_fresh, image_sum, image_sum, nativeRows_card Q]
  linarith

/-- Both actual pieces have strictly smaller occupied area than the unchanged parent. -/
theorem InactiveWrapper.pieces_strict {F P Q : Diagram} {z j : ℤ} (h : InactiveWrapper F P Q z j) :
    P.card < F.card ∧ Q.card < F.card := by
  have hp := Finset.card_pos.mpr h.prefix_connected.2.1
  have hq := Finset.card_pos.mpr h.terminal_connected.2.1
  have ha := h.area
  have hj := h.row_entrance
  omega

/-- Equal actual parents and equal actual terminal wholes determine only the prefix areas. -/
theorem InactiveWrapper.prefix_area_eq {F F' P P' Q Q' : Diagram} {z j : ℤ}
    (h : InactiveWrapper F P Q z j) (h' : InactiveWrapper F' P' Q' z j)
    (hF : cellSchur F = cellSchur F') (hQ : cellSchur Q = cellSchur Q') : P.card = P'.card := by
  have hp := card_eq_of_cellSchur_eq h.parent_connected h'.parent_connected hF
  have hq := card_eq_of_cellSchur_eq h.terminal_connected h'.terminal_connected hQ
  have ha := h.area
  have ha' := h'.area
  omega

end SkewAreaInduction
