/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFirstAgainst

/-!
# The first-grid vector of any read of the setting, from its first grid

Three statements shared by every read, the source reads, the mate reads and their half-turns:

* `first_grid_vector_of_placed_first` : a child is placed at the first grid `p`; the vector is the
  start case, from the initial law of the receipt of that child.
* `first_grid_vector_of_head_flags` : the first grid is free and the closed words of the head are
  the rows and columns of a native table (`HeadFlagsAt`); the vector is the free case.
* `FirstAgainst.of_native` : the field for every read with the tables of the mark and the gauge
  prefix of the read follows from the vector for one native read with those tables.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- **The first-grid vector of a read with a child placed at the first grid.**  The initial law of
the pair holds for the receipt of that child (`hlaw`); the native read `N` is read against `O`. -/
theorem first_grid_vector_of_placed_first {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C)) {n : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (N O : H8NativeRead η.width)
    (cN cO : CohField)
    (hlaw : ∀ {hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (A : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) ht hw),
      H8NativePairLaws (η.period.toNat + η.width)
        (nativeWithInitial N (A.cell.window.proper.submatrix
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O
        (centralNativeCellProduct η) cN cO)
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hP : PlacedPositiveComponent (chartBeta D) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width))) :
    ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht N b₁ := by
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hwp : η.width < η.period.toNat := by
    have h : (η.width : ℤ) < η.period := hη.2.2.1.2
    omega
  obtain ⟨-, hw, ⟨A0⟩⟩ := central_pure_cell_occupied_grid_receipt hη hq hC hC₂ hdis hne hD hwhole
    ht (c := η.period.toNat) (l := η.width + 1) (Or.inl rfl) hP
  obtain ⟨B, hchi⟩ := firstH8Start_of_receipt_chi ht hp hw hP A0
    (nativeWithInitial N (A0.cell.window.proper.submatrix
      (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
      (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) rfl
  exact first_grid_vector_of_start hp hwp ht N O _ _ _ (hlaw A0) B hchi hGauge

/-- **The first-grid vector of a read whose first grid is free and whose head carries the words of
a native table.**  `A` is any occupied-grid receipt of the read (it supplies the pole of the mark),
`hpair` the pair laws of `N` against `O` (used for the one table). -/
theorem first_grid_vector_of_head_flags {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hD : IsConnectedSkew D) (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {hwc : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) ht hwc)
    (hw' : η.period.toNat + (η.width + 1) ≤ n + 1)
    (hf : FreeAt D η.period.toNat η.width 1) (N O : H8NativeRead η.width) (cN cO : CohField)
    (hpair : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO)
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hfl : HeadFlagsAt D N 1 η.period.toNat) :
    ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht N b₁ := by
  rcases hfl with hz | ho
  · exact first_grid_vector_of_free_zero hp hwp hD ht A hw' hf N hGauge (by simpa using hz)
  · exact first_grid_vector_of_free_one hp hwp hD ht A hw' hf N O cN cO hpair hGauge
      (by simpa using ho)

/-- **`FirstAgainst` from the vector of one native read.**  The vector depends on the native read
only through its zero model, which two reads with the same native zero table and gauge prefix
share. -/
theorem FirstAgainst.of_native {η ω : MarkedInner} {s t : ℤ} {X : Diagram} {k : ℕ}
    (ht : (cellProfile X).2.xi 0 = ((k + 1 : ℕ) : ℤ)) (L : H8NativeRead η.width)
    (tL : NativeZeroTable ω s t L)
    (gL : ∀ j ≤ η.width, (wholePhysicalCoframeCap (cellProfile X).2 ht).coefficients j =
      PowerSeries.coeff j (L.gauge : PowerSeries CohField))
    (hL : ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht L b₁) :
    ∀ A : H8NativeRead η.width, NativeZeroTable ω s t A →
      (∀ j ≤ η.width, (wholePhysicalCoframeCap (cellProfile X).2 ht).coefficients j =
        PowerSeries.coeff j (A.gauge : PowerSeries CohField)) →
      ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht A b₁ := by
  intro A tA hgA
  have hZ : A.zeroModel = L.zeroModel :=
    zeroModel_eq_of_tables tA tL (gauge_eq_of_prefix _ _ (fun j hj => by
      rw [← hgA j hj, ← gL j hj]))
  obtain ⟨b₁, hb₁⟩ := hL
  refine ⟨b₁, ?_⟩
  unfold FirstGridVector at hb₁ ⊢
  rw [hZ]
  exact hb₁

end SkewRestorationBash
