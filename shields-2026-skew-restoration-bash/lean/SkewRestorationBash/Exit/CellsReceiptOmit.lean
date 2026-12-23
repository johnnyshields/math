/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEndBlock
import SkewRestorationBash.CentralBandLaurent
import SkewRestorationBash.CentralActualEntrance
import SkewRestorationBash.PureCellHeadCaller

/-!
# The proper board and the two series of a receipt omit the selected raw

For a `CentralOccupiedGridReceipt` the border inverse is the inverse of the raw submatrix on the
retained rows and columns, none of which is the corner `(S, 0)`, so its entries, those of the
proper inverse, and every coefficient of the two border series `R`, `L` lie in the subfield omitting
the selected raw `h_S`, `S = p + w`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem receipt_inverse_omits {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw) (i j : Fin A.rank) :
    A.border.inverse i j ∈ centralOtherRaws (η.period.toNat + η.width) := by
  let F := centralOtherRaws (η.period.toNat + η.width)
  have hR (i : Fin A.rank) : A.border.rows (Sum.inl i) ≠ Fin.last (η.period.toNat + η.width) := by
    intro he
    have hx := A.border.rows.injective (he.trans A.border.terminalRow.symm)
    cases hx
  have hA (i j : Fin A.rank) :
      ((physicalRawMatrix (η.period.toNat + η.width + 1)).submatrix
        (A.border.rows ∘ Sum.inl) (A.border.cols ∘ Sum.inl)) i j ∈ F :=
    physical_raw_omits_top _ _ (Or.inl (hR i))
  have he : ((physicalRawMatrix (η.period.toNat + η.width + 1)).submatrix
        (A.border.rows ∘ Sum.inl) (A.border.cols ∘ Sum.inl))⁻¹ = A.border.inverse :=
    Matrix.inv_eq_right_inv A.border.raw_mul
  rw [← he]
  exact subfield_inverse_entries F _ hA i j

theorem receipt_proper_omits {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw) (i j : Fin (η.period.toNat + η.width + 1)) :
    A.cell.window.proper i j ∈ centralOtherRaws (η.period.toNat + η.width) := by
  let F := centralOtherRaws (η.period.toNat + η.width)
  have p1 : A.cell.window.proper = _ := A.readout.2.2.2
  rw [p1]
  by_cases hi : i ∈ Set.range (Function.Embedding.inl.trans A.border.cols)
  · by_cases hj : j ∈ Set.range (Function.Embedding.inl.trans A.border.rows)
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [embedded_entry_at_flags]
      exact F.neg_mem (receipt_inverse_omits A a b)
    · rw [embedded_entry_zero _ _ _ _ _ (Or.inr hj)]
      exact F.zero_mem
  · rw [embedded_entry_zero _ _ _ _ _ (Or.inl hi)]
    exact F.zero_mem

theorem receipt_forward_omits {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw) (k : ℕ) :
    PowerSeries.coeff k A.cell.forward ∈ centralOtherRaws (η.period.toNat + η.width) := by
  let S := η.period.toNat + η.width
  let F := centralOtherRaws S
  have hR (i : Fin A.rank) : A.border.rows (Sum.inl i) ≠ Fin.last S := by
    intro he
    have hx := A.border.rows.injective (he.trans A.border.terminalRow.symm)
    cases hx
  have hb (i : Fin A.rank) : physicalRawMatrix (S + 1) (A.border.rows (Sum.inl i))
      (A.border.cols (Sum.inr ())) ∈ F := physical_raw_omits_top _ _ (Or.inl (hR i))
  have hBb (i : Fin A.rank) : (A.border.inverse *ᵥ fun i => physicalRawMatrix (S + 1)
      (A.border.rows (Sum.inl i)) (A.border.cols (Sum.inr ()))) i ∈ F := by
    rw [Matrix.mulVec, dotProduct]
    exact F.sum_mem fun j _ => F.mul_mem (receipt_inverse_omits A i j) (hb j)
  have hf : A.cell.forward = _ := A.readout.2.1
  rw [hf, windowSeries, PowerSeries.coeff_mk]
  split_ifs with hk
  · change (∑ k' : Fin A.rank ⊕ Unit, (1 : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField)
      (A.border.cols k') ⟨k, hk⟩ * anchorOutput A.border.inverse (fun i => physicalRawMatrix (S + 1)
        (A.border.rows (Sum.inl i)) (A.border.cols (Sum.inr ()))) k') ∈ F
    refine F.sum_mem fun k' _ => F.mul_mem ?_ ?_
    · rw [Matrix.one_apply]
      split_ifs <;> first | exact F.one_mem | exact F.zero_mem
    · cases k' with
      | inl k' => exact F.neg_mem (hBb k')
      | inr k' => exact F.one_mem
  · exact F.zero_mem

theorem receipt_backward_omits {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw) (k : ℕ) :
    PowerSeries.coeff k A.cell.backward ∈ centralOtherRaws (η.period.toNat + η.width) := by
  let S := η.period.toNat + η.width
  let F := centralOtherRaws S
  have hC (j : Fin A.rank) : A.border.cols (Sum.inl j) ≠ 0 := by
    intro he
    have hx := A.border.cols.injective (he.trans A.border.leastCol.symm)
    cases hx
  have hv (j : Fin A.rank) : physicalRawMatrix (S + 1) (A.border.rows (Sum.inr ()))
      (A.border.cols (Sum.inl j)) ∈ F := physical_raw_omits_top _ _ (Or.inr (hC j))
  have hvB (j : Fin A.rank) : ((fun j => physicalRawMatrix (S + 1) (A.border.rows (Sum.inr ()))
      (A.border.cols (Sum.inl j))) ᵥ* A.border.inverse) j ∈ F := by
    rw [Matrix.vecMul, dotProduct]
    exact F.sum_mem fun i _ => F.mul_mem (hv i) (receipt_inverse_omits A i j)
  have hf : A.cell.backward = _ := A.readout.2.2.1
  rw [hf, windowSeries, PowerSeries.coeff_mk]
  split_ifs with hk
  · change (∑ k' : Fin A.rank ⊕ Unit, anchorInput A.border.inverse (fun j => physicalRawMatrix (S + 1)
        (A.border.rows (Sum.inr ())) (A.border.cols (Sum.inl j))) k' *
        (1 : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField) (A.border.rows k') (Fin.rev ⟨k, hk⟩)) ∈ F
    refine F.sum_mem fun k' _ => F.mul_mem ?_ ?_
    · cases k' with
      | inl k' => exact F.neg_mem (hvB k')
      | inr k' => exact F.one_mem
    · rw [Matrix.one_apply]
      split_ifs <;> first | exact F.one_mem | exact F.zero_mem
  · exact F.zero_mem

end SkewRestorationBash
