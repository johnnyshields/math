/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsGaugeLink
import SkewRestorationBash.Exit.CellsComponentWindows
import SkewRestorationBash.Exit.CellsPairDataExit

/-!
# The source gauges are the own cap coframes of the original cells

The gauge of a source read is the series of the physical coframe of the original cells `E` (and of
its half-turn for the opposite read).  Its first `w + 1` coefficients are those of the whole cap of
the composite, and the product of the two is the paired product of the native cell.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The series of the physical coframe of a diagram in the raw field. -/
noncomputable def coframeSeries (E : Diagram) : PowerSeries CohField :=
  ((cellPhysicalCoframe E).map positiveRawEmbedding : Polynomial CohField)

theorem coframeSeries_coeff (E : Diagram) (k : ℕ) :
    PowerSeries.coeff k (coframeSeries E) = positiveRawEmbedding ((cellPhysicalCoframe E).coeff k) := by
  simp [coframeSeries, Polynomial.coeff_coe, Polynomial.coeff_map]

theorem coframeSeries_const {E : Diagram} (hE : IsConnectedSkew E) :
    PowerSeries.constantCoeff (coframeSeries E) = 1 := by
  have hs := SkewRibbonPeriod.span_eq_xi_zero hE
  have hpos := span_pos hE
  obtain ⟨n, hn⟩ : ∃ n, span E = n + 1 := ⟨span E - 1, by omega⟩
  have hTop : (cellProfile E).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← hs, hn]
  have h := cells_creation_coeff_eq_cellCoframe hE hTop (w := 0) (Nat.zero_le _) (k := 0) le_rfl
  have h1 : wholeCreationCoefficients (cellProfile E).2 hTop 0 = 1 :=
    embedded_creation_coefficient_zero _ _ _ (whole_proper_cols_ne_zero _ hTop)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coframeSeries_coeff, ← h, h1]

/-- The gauge unit of a connected diagram. -/
noncomputable def coframeGauge {E : Diagram} (hE : IsConnectedSkew E) : (PowerSeries CohField)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [coframeSeries_const hE]; exact isUnit_one)).unit

theorem coframeGauge_val {E : Diagram} (hE : IsConnectedSkew E) :
    ((coframeGauge hE : (PowerSeries CohField)ˣ) : PowerSeries CohField) = coframeSeries E := rfl

/-- The paired product of the two own cap coframes is the native cell product. -/
theorem coframeSeries_product (η : MarkedInner) :
    coframeSeries η.E * coframeSeries (rotate η.E) = centralNativeCellProduct η := by
  unfold coframeSeries centralNativeCellProduct
  rw [← Polynomial.coe_mul, ← Polynomial.map_mul]

/-- The whole cap of the composite has the original own cap coframe as gauge on `[0, w]`. -/
theorem whole_cap_prefix_coframeSeries {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) {n : ℕ}
    (hTop : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : η.width ≤ n)
    (hwp : η.width < η.period.toNat) :
    ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hTop).coefficients k =
      PowerSeries.coeff k (coframeSeries η.E) := by
  intro k hk
  rw [whole_cap_coefficients_eq hTop, coframeSeries_coeff,
    cells_creation_coeff_eq_cellCoframe (hη.isConnectedSkew_compose hC) hTop hwn hk,
    (compose_coframe_prefix hη hq hC (by omega)).1]

theorem whole_cap_prefix_coframeSeries_rotate {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C) {n : ℕ}
    (hTop : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : η.width ≤ n)
    (hwp : η.width < η.period.toNat) :
    ∀ k ≤ η.width,
      (wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 hTop).coefficients k =
        PowerSeries.coeff k (coframeSeries (rotate η.E)) := by
  intro k hk
  rw [whole_cap_coefficients_eq hTop, coframeSeries_coeff,
    cells_creation_coeff_eq_cellCoframe (isConnectedSkew_rotate (hη.isConnectedSkew_compose hC)) hTop hwn hk,
    (compose_coframe_prefix hη hq hC (by omega)).2]

end SkewRestorationBash
