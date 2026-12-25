/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/NeutralRankReadout.lean (cited tensor)
import SkewRestorationTensor.PeriodRankBlocks
import SkewRestorationTensor.PeriodPromotion
import SkewRestorationTensor.DominoChartStrips
import SkewRestorationTensor.NeutralContinuation
import SkewRestorationTensor.CutTransfer
import SkewRestorationTensor.EndWindowDetection

/-!
# Neutral-strip readouts for divisor rank blocks

The uncompensation identity, period transport, and actual proper-head readouts used to pass
from the promoted strip period to the rank-block test in `sec:starts`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Words PowerSeries
open PeriodPromotion NeutralContinuation
open scoped Matrix

variable {K : Type*} [Field K]

/-- The actual neutral projection is recovered by right multiplication by its paired weight. -/
theorem Reading.projection_eq_compensated_mul_weight {N : ℕ} {H : K⟦X⟧}
    (F F' : Reading N H) (hH : constantCoeff H ≠ 0) :
    F.projection = F.compensated F' * mulMat N (F.weight F') := by
  have hW : constantCoeff (F.weight F') ≠ 0 :=
    constantCoeff_wOf hH F.mask.unit_ne F'.mask.unit_ne
  have he := projOpOf_mul_inv_wOf F.inverse hH F.mask.unit_ne F'.mask.unit_ne
  change F.projection * mulMat N (F.weight F')⁻¹ = F.compensated F' at he
  rw [← he, Matrix.mul_assoc, mulMat_inv_mul hW, Matrix.mul_one]

/-- A private-row period survives uncompensation, and hence all nonnegative upper shifts. -/
theorem upper_period_of_compensated {p g : ℕ} (A : Strip K) (W : K⟦X⟧)
    (hperiod : PrivatePeriodThrough p g g 0 A) :
    ∀ r c t : ℕ, 0 < r % g → r ≤ c →
      matrixEntry p (rightMul A W) (r + t * g) (c + t * g) =
        matrixEntry p (rightMul A W) r c := by
  intro r c t hr hrc
  have hprivate : ¬ (g : ℤ) ∣ (r : ℤ) := by
    intro hd
    have hd' : g ∣ r := Int.natCast_dvd_natCast.mp hd
    have := Nat.mod_eq_zero_of_dvd hd'
    omega
  have hp := ((hperiod.rightMul W).iterate (dvd_refl g) t)
    ((r : ℤ) - c) (by omega) r hprivate
  unfold matrixEntry
  convert hp using 1
  congr 1
  all_goals ring

/-- The actual proper-square projection is cut before the pitch boundary. -/
theorem chart_proper_cut_before_pitch {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1)
    {r c : Fin (Prof.span (cellProfile B).2 + 1)}
    (hr : r.val < k + 1) (hc : k + 1 ≤ c.val) :
    projOp (Prof.span (cellProfile B).2) (Prof.properPaddedInverse (cellProfile B).2)
      jtSeries r c = 0 := by
  have hcut := profile_chart_cut hB hχ hch hper
  exact proper_proj_crossing_zero (cellProfile B).2 hcut.1 hcut.2.1 (by omega) (by omega)

/-- The rank-test head entries are exactly those of the actual full proper projection. -/
theorem chart_rank_head_entry {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (i j : Fin (k + 1)) :
    (1 - chartRankMatrix hB hχ hch hper) i j =
      projOp (Prof.span (cellProfile B).2) (Prof.properPaddedInverse (cellProfile B).2)
        jtSeries (prefixSeat (Nat.le_of_lt (profile_chart_cut hB hχ hch hper).1) i)
          (prefixSeat (Nat.le_of_lt (profile_chart_cut hB hχ hch hper).1) j) := by
  rw [chartRankMatrix_eq_actual_prefix]
  simp [prefixBoard]

/-- The actual chart head on any equal-sized physical board. -/
theorem chart_rank_head_at {B : Diagram} {χ : Chart} {k N : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hm : Prof.span (cellProfile B).2 = N)
    (i j : Fin (k + 1)) :
    (1 - chartRankMatrix hB hχ hch hper) i j =
      properProjectionAt (cellProfile B).2 hm
        ⟨i.val, by have := (profile_chart_cut hB hχ hch hper).1; have := i.isLt; omega⟩
        ⟨j.val, by have := (profile_chart_cut hB hχ hch hper).1; have := j.isLt; omega⟩ := by
  cases hm
  exact chart_rank_head_entry hB hχ hch hper i j

/-- The proper projection cut, transported to an equal-sized physical board. -/
theorem chart_proper_cut_at {B : Diagram} {χ : Chart} {k N : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hm : Prof.span (cellProfile B).2 = N)
    {r c : Fin (N + 1)} (hr : r.val < k + 1) (hc : k + 1 ≤ c.val) :
    properProjectionAt (cellProfile B).2 hm r c = 0 := by
  cases hm
  exact chart_proper_cut_before_pitch hB hχ hch hper hr hc

/-- The actual restored reading has the two gauged coordinate ranges specified by its masks. -/
theorem Reading.projection_ranges {N : ℕ} {H : K⟦X⟧} (F : Reading N H)
    (hH : constantCoeff H ≠ 0) :
    LinearMap.range (Matrix.toLin' F.projection) =
      (Pi.spanSubset K (F.cols : Set (Fin (N + 1)))).map
        (Matrix.toLin' (mulMat N F.signal⁻¹)) ∧
    LinearMap.range (Matrix.toLin' (1 - F.projection)) =
      (Pi.spanSubset K (F.rows : Set (Fin (N + 1)))ᶜ).map
        (Matrix.toLin' (mulMat N (H * F.signal)⁻¹)) := by
  let U := F.signal
  let V := H * U
  let L := F.inverse
  let A := mulMat N U⁻¹
  let B := mulMat N V
  let Q := F.projection
  have hQ : Q = A * L * B := rfl
  have hU : constantCoeff U ≠ 0 := F.mask.unit_ne
  have hV : constantCoeff V ≠ 0 := by
    change constantCoeff (H * U) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hH hU
  have hVA : B * A = mulMat N H := mulMat_mul_inv_mul H U hU
  have hUA : mulMat N U * A = 1 := mulMat_mul_inv hU
  have hAU : A * mulMat N U = 1 := mulMat_inv_mul hU
  have hBV : B * mulMat N V⁻¹ = 1 := mulMat_mul_inv hV
  have hVB : mulMat N V⁻¹ * B = 1 := mulMat_inv_mul hV
  change LinearMap.range (Matrix.toLin' Q) =
      (Pi.spanSubset K (F.cols : Set (Fin (N + 1)))).map (Matrix.toLin' A) ∧
    LinearMap.range (Matrix.toLin' (1 - Q)) =
      (Pi.spanSubset K (F.rows : Set (Fin (N + 1)))ᶜ).map (Matrix.toLin' (mulMat N V⁻¹))
  constructor
  · apply matrix_range_eq_gauge_selected Q A (mulMat N U) F.cols hAU
    · intro i hi j
      have he : mulMat N U * Q = L * B := by
        rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUA, one_mul]
      rw [he, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      change F.inverse i t * B t j = 0
      rw [F.padded.row_eq_zero i hi t, zero_mul]
    · intro i hi j
      have he : Q * A = A * (L * mulMat N H) := by
        rw [hQ, Matrix.mul_assoc (A * L), hVA, Matrix.mul_assoc]
      rw [he, Matrix.mul_apply]
      have hid (t : Fin (N + 1)) :
          (L * mulMat N H) t i = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) t i :=
        padded_selected_column F.padded hi t
      simp only [hid, Matrix.one_apply]
      simp
  · apply matrix_range_eq_gauge_selected (1 - Q) (mulMat N V⁻¹) B (F.rows : Set _)ᶜ hVB
    · intro i hi j
      have hi' : i ∈ F.rows := by simpa using hi
      have he : B * (1 - Q) = (1 - mulMat N H * L) * B := by
        rw [hQ, ← hVA]
        noncomm_ring
      rw [he, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      rw [Matrix.sub_apply, padded_selected_row F.padded hi', sub_self, zero_mul]
    · intro i hi j
      have hi' : i ∉ F.rows := hi
      have he : (1 - Q) * mulMat N V⁻¹ = mulMat N V⁻¹ - A * L := by
        rw [hQ, sub_mul, one_mul, Matrix.mul_assoc (A * L), hBV, mul_one]
      rw [he, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero, sub_zero]
      intro t _
      change A j t * F.inverse t i = 0
      rw [F.padded.col_eq_zero t i hi', mul_zero]

/-- The actual restored reading's projected input and output ranges are its prefix
coordinate masks under the two actual truncated gauges. -/
theorem Reading.prefix_mask_ranges {N b : ℕ} {H : K⟦X⟧} (F : Reading N H)
    (hb : b ≤ N + 1) (hH : constantCoeff H ≠ 0) :
    (LinearMap.range (Matrix.toLin' F.projection)).map (restrictPrefix hb) =
      (Pi.spanSubset K (prefixSet hb (F.cols : Set (Fin (N + 1))))).map
        (prefixOperator hb (mulMat N F.signal⁻¹)) ∧
    (LinearMap.range (Matrix.toLin' (1 - F.projection))).map (restrictPrefix hb) =
      (Pi.spanSubset K (prefixSet hb (F.rows : Set (Fin (N + 1)))ᶜ)).map
        (prefixOperator hb (mulMat N (H * F.signal)⁻¹)) := by
  have lower (f : K⟦X⟧) (i j : Fin (N + 1)) (h : i < j) : mulMat N f i j = 0 := by
    simp [mulMat_apply, not_le.mpr h]
  obtain ⟨hinput, houtput⟩ := Reading.projection_ranges F hH
  exact ⟨prefix_map_gauge_selected hb (Matrix.toLin' F.projection) (mulMat N F.signal⁻¹)
      (F.cols : Set (Fin (N + 1))) (lower _) hinput,
    prefix_map_gauge_selected hb (Matrix.toLin' (1 - F.projection)) (mulMat N (H * F.signal)⁻¹)
      (F.rows : Set (Fin (N + 1)))ᶜ (lower _) houtput⟩

/-- The actual proper inverse and its unit signal form a finite reading. -/
noncomputable def properReading {n : ℕ} (P : Profile n) : Reading (Prof.span P) jtSeries := by
  let L := Prof.properPaddedInverse P
  let C := Finset.univ.image (Prof.properCol P)
  let I := Finset.univ.image (Prof.properRow P)
  let U := unitU (Prof.span P) L jtSeries
  have hL : IsPaddedInverse (mulMat (Prof.span P) jtSeries) L C I :=
    Prof.isPaddedInverse_properPaddedInverse P
  have h0 : (0 : Fin (Prof.span P + 1)) ∉ C := Prof.properPadded_zero_notMem P
  have hunit : constantCoeff U = 1 := constantCoeff_unitU L jtSeries (hL.row_eq_zero 0 h0)
  have hsignal := isStripSignal_smul_unitU hL h0 (a := (1 : LambdaField)) one_ne_zero
  simp only [map_one, one_mul] at hsignal
  refine
    { cols := C
      rows := I
      inverse := L
      signal := U
      amplitude := 1
      padded := hL
      mask := ?_ }
  refine ⟨one_ne_zero, by rw [hunit]; exact one_ne_zero, ?_, ?_⟩
  · intro i hi
    by_cases hi0 : i = 0
    · subst i
      right
      simpa [coeffVec_apply, coeff_zero_eq_constantCoeff_apply] using hunit
    · left
      simpa only [coeffVec_apply] using hsignal.supp i hi0 hi
  · intro i hi
    left
    simpa only [coeffVec_apply] using hsignal.vanish i hi

/-- The proper reading's projection is the actual proper-square projection. -/
theorem properReading_projection {n : ℕ} (P : Profile n) :
    (properReading P).projection =
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries := rfl

/-- A truncated multiplication gauge depends only on coefficients below the prefix length. -/
theorem prefixOperator_mulMat_eq {N b : ℕ} (hb : b ≤ N + 1) {f g : K⟦X⟧}
    (hcoeff : ∀ n < b, coeff n f = coeff n g) :
    prefixOperator hb (mulMat N f) = prefixOperator hb (mulMat N g) := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ j : Fin (N + 1), mulMat N f ⟨i.val, by omega⟩ j * extendPrefix hb x j) =
    ∑ j : Fin (N + 1), mulMat N g ⟨i.val, by omega⟩ j * extendPrefix hb x j
  apply Finset.sum_congr rfl
  intro j _
  rw [mulMat_apply, mulMat_apply]
  split_ifs with hj
  · change coeff (i.val - j.val) f * _ = coeff (i.val - j.val) g * _
    rw [hcoeff _ (by have := i.isLt; omega)]
  · rfl

/-- Agreement of unit signals below the prefix length gives the same reciprocal gauge. -/
theorem prefixOperator_inv_mulMat_eq {N b : ℕ} (hb : b ≤ N + 1)
    {f g : K⟦X⟧} (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0)
    (hcoeff : ∀ n < b, coeff n f = coeff n g) :
    prefixOperator hb (mulMat N f⁻¹) = prefixOperator hb (mulMat N g⁻¹) := by
  apply prefixOperator_mulMat_eq hb
  intro n hn
  apply SkewRestorationClock.Domino.coeff_inv_congr hf hg (m := b - 1)
  · intro j hj
    exact hcoeff j (by omega)
  · omega

/-- Adding the origin to a coordinate mask adds exactly its gauged column to the range. -/
theorem gauge_span_insert_origin {k : ℕ} (G : (Fin (k + 1) → K) →ₗ[K] (Fin (k + 1) → K))
    (S : Set (Fin (k + 1))) :
    (Pi.spanSubset K (insert 0 S)).map G =
      (Pi.spanSubset K S).map G ⊔ Submodule.span K {G (Pi.single 0 1)} := by
  classical
  unfold Pi.spanSubset
  rw [Set.insert_eq, Set.image_union, Submodule.span_union, Submodule.map_sup,
    Set.image_singleton, Submodule.map_span, Set.image_singleton, Pi.basisFun_apply]
  exact sup_comm _ _

/-- A mask inclusion up to the origin enlarges its gauged range by at most that one column. -/
theorem gauge_span_le_add_origin {k : ℕ}
    (G : (Fin (k + 1) → K) →ₗ[K] (Fin (k + 1) → K)) (S T : Set (Fin (k + 1)))
    (hmask : S ⊆ insert 0 T) :
    (Pi.spanSubset K S).map G ≤
      (Pi.spanSubset K T).map G ⊔ Submodule.span K {G (Pi.single 0 1)} := by
  rw [← gauge_span_insert_origin]
  apply Submodule.map_mono
  unfold Pi.spanSubset
  exact Submodule.span_mono (Set.image_mono hmask)

/-- Matching low unit signals and input masks up to the origin bound the neutral input
range by the proper input range plus one explicit gauged column. -/
theorem Reading.prefix_input_le_of_masks {N k : ℕ} {H : K⟦X⟧}
    (F G : Reading N H) (hk : k + 1 ≤ N + 1) (hH : constantCoeff H ≠ 0)
    (hlow : Through k F.signal G.signal)
    (hmask : prefixSet hk (F.cols : Set (Fin (N + 1))) ⊆
      insert 0 (prefixSet hk (G.cols : Set (Fin (N + 1))))) :
    (LinearMap.range (Matrix.toLin' F.projection)).map (restrictPrefix hk) ≤
      (LinearMap.range (Matrix.toLin' G.projection)).map (restrictPrefix hk) ⊔
        Submodule.span K {prefixOperator hk (mulMat N G.signal⁻¹) (Pi.single 0 1)} := by
  have hgauge := prefixOperator_inv_mulMat_eq hk F.mask.unit_ne G.mask.unit_ne
    (fun n hn => hlow n (by omega))
  rw [(Reading.prefix_mask_ranges F hk hH).1, (Reading.prefix_mask_ranges G hk hH).1, hgauge]
  exact gauge_span_le_add_origin _ _ _ hmask

/-- The corresponding complementary ranges differ by at most the gauged origin column. -/
theorem Reading.prefix_output_le_of_masks {N k : ℕ} {H : K⟦X⟧}
    (F G : Reading N H) (hk : k + 1 ≤ N + 1) (hH : constantCoeff H ≠ 0)
    (hlow : Through k F.signal G.signal)
    (hmask : prefixSet hk (F.rows : Set (Fin (N + 1)))ᶜ ⊆
      insert 0 (prefixSet hk (G.rows : Set (Fin (N + 1)))ᶜ)) :
    (LinearMap.range (Matrix.toLin' (1 - F.projection))).map (restrictPrefix hk) ≤
      (LinearMap.range (Matrix.toLin' (1 - G.projection))).map (restrictPrefix hk) ⊔
        Submodule.span K {prefixOperator hk (mulMat N (H * G.signal)⁻¹) (Pi.single 0 1)} := by
  have hFV : constantCoeff (H * F.signal) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hH F.mask.unit_ne
  have hGV : constantCoeff (H * G.signal) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hH G.mask.unit_ne
  have hlowV := (Through.refl H).mul hlow
  have hgauge := prefixOperator_inv_mulMat_eq hk hFV hGV (fun n hn => hlowV n (by omega))
  rw [(Reading.prefix_mask_ranges F hk hH).2, (Reading.prefix_mask_ranges G hk hH).2, hgauge]
  exact gauge_span_le_add_origin _ _ _ hmask

/-- The output-gauge origin column is already in the actual proper output prefix range. -/
theorem proper_output_gauged_origin_mem {n k : ℕ} (P : Profile n)
    (hb : k + 1 ≤ Prof.span P + 1) :
    let G := properReading P
    prefixOperator hb (mulMat (Prof.span P) (jtSeries * G.signal)⁻¹) (Pi.single 0 1) ∈
      (LinearMap.range (Matrix.toLin' (1 - G.projection))).map (restrictPrefix hb) := by
  let G := properReading P
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hrow : (0 : Fin (Prof.span P + 1)) ∉ G.rows := by
    intro hi
    have hx := ((mem_properRow_iff P 0).mp hi).1
    simp [wordX_zero] at hx
  have hzero : (0 : Fin (k + 1)) ∈
      prefixSet hb (G.rows : Set (Fin (Prof.span P + 1)))ᶜ := by
    change (⟨(0 : Fin (k + 1)).val, by omega⟩ : Fin (Prof.span P + 1)) ∉ G.rows
    simpa using hrow
  have hv : (Pi.single 0 1 : Fin (k + 1) → LambdaField) ∈
      Pi.spanSubset LambdaField (prefixSet hb (G.rows : Set (Fin (Prof.span P + 1)))ᶜ) := by
    apply Pi.mem_spanSubset_iff.mpr
    intro i hi
    have hi0 : i ≠ 0 := fun he => hi (he ▸ hzero)
    simp [Pi.single_eq_of_ne hi0]
  change prefixOperator hb (mulMat (Prof.span P) (jtSeries * G.signal)⁻¹) (Pi.single 0 1) ∈ _
  rw [(Reading.prefix_mask_ranges G hb hH).2]
  exact ⟨Pi.single 0 1, hv, rfl⟩

/-- The proper input-gauge origin column differs from a scalar by a proper input vector. -/
theorem proper_input_gauged_origin_mem {n k : ℕ} (P : Profile n)
    (hb : k + 1 ≤ Prof.span P + 1) :
    let G := properReading P
    prefixOperator hb (mulMat (Prof.span P) G.signal⁻¹) (Pi.single 0 1) ∈
      (LinearMap.range (Matrix.toLin' G.projection)).map (restrictPrefix hb) ⊔
        Submodule.span LambdaField {(Pi.single 0 1 : Fin (k + 1) → LambdaField)} := by
  let G := properReading P
  let U := G.signal
  let C := G.cols
  let L := G.inverse
  let E : Fin (k + 1) → LambdaField := Pi.single 0 1
  let v := restrictPrefix hb (coeffVec (Prof.span P) U)
  let A := prefixOperator hb (mulMat (Prof.span P) U⁻¹)
  let I := (LinearMap.range (Matrix.toLin' G.projection)).map (restrictPrefix hb)
  let Z := Submodule.span LambdaField {E}
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff U ≠ 0 := G.mask.unit_ne
  have hUone : constantCoeff U = 1 :=
    constantCoeff_unitU L jtSeries (G.padded.row_eq_zero 0 (Prof.properPadded_zero_notMem P))
  have hsignal := isStripSignal_smul_unitU G.padded (Prof.properPadded_zero_notMem P)
    (a := (1 : LambdaField)) one_ne_zero
  simp only [map_one, one_mul] at hsignal
  have hv : v - E ∈ Pi.spanSubset LambdaField (prefixSet hb (C : Set _)) := by
    apply Pi.mem_spanSubset_iff.mpr
    intro i hi
    let j : Fin (Prof.span P + 1) := ⟨i.val, by have := i.isLt; omega⟩
    have hjC : j ∉ C := hi
    by_cases hi0 : i = 0
    · subst i
      change coeff 0 U - 1 = 0
      rw [coeff_zero_eq_constantCoeff_apply, hUone]
      ring
    · have hj0 : j ≠ 0 := by
        intro hj
        apply hi0
        apply Fin.ext
        have he := congrArg Fin.val hj
        simpa [j] using he
      have hu := hsignal.supp j hj0 hjC
      change coeff i.val U - E i = 0
      have he : E i = 0 := Pi.single_eq_of_ne hi0 1
      rw [he, sub_zero]
      exact hu
  have hwhole : Matrix.toLin' (mulMat (Prof.span P) U⁻¹) (coeffVec (Prof.span P) U) =
      coeffVec (Prof.span P) 1 := by
    change mulMat (Prof.span P) U⁻¹ *ᵥ coeffVec (Prof.span P) U = _
    rw [mulMat_mulVec, PowerSeries.inv_mul_cancel U hU]
  have hlower : ∀ i j : Fin (Prof.span P + 1), i < j → mulMat (Prof.span P) U⁻¹ i j = 0 := by
    intro i j hij
    simp [mulMat_apply, not_le.mpr hij]
  have hAv : A v = E := by
    change restrictPrefix hb (Matrix.toLin' (mulMat (Prof.span P) U⁻¹)
      (extendPrefix hb (restrictPrefix hb (coeffVec (Prof.span P) U)))) = E
    rw [← restrict_lower_eq_extend hb _ hlower, hwhole]
    ext i
    by_cases hi0 : i = 0
    · subst i
      simp [restrictPrefix, coeffVec_apply, E, coeff_one]
    · have hi0' : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      simp [restrictPrefix, coeffVec_apply, E, coeff_one, hi0, hi0']
  have hinput : A (v - E) ∈ I := by
    change A (v - E) ∈ (LinearMap.range (Matrix.toLin' G.projection)).map (restrictPrefix hb)
    rw [(Reading.prefix_mask_ranges G hb hH).1]
    exact ⟨v - E, hv, rfl⟩
  have hscalar : E ∈ Z := Submodule.subset_span (by simp)
  have heq : A E = E - A (v - E) := by rw [map_sub, hAv]; abel
  change A E ∈ I ⊔ Z
  rw [heq]
  exact (I ⊔ Z).sub_mem (Submodule.mem_sup_right hscalar) (Submodule.mem_sup_left hinput)

/-- The scalar origin belongs to the actual proper output prefix range because the proper
projection kills the unit input. -/
theorem proper_scalar_mem_output_prefix {n k : ℕ} (P : Profile n)
    (hb : k + 1 ≤ Prof.span P + 1) :
    let G := properReading P
    (Pi.single 0 1 : Fin (k + 1) → LambdaField) ∈
      (LinearMap.range (LinearMap.id - Matrix.toLin' G.projection)).map (restrictPrefix hb) := by
  let G := properReading P
  let e : Fin (Prof.span P + 1) → LambdaField := Pi.single 0 1
  have hunit : coeffVec (Prof.span P) (1 : LambdaField⟦X⟧) = e := by
    simpa [e] using
      (SkewRestorationClock.Ribbon.coeffVec_X_pow (0 : Fin (Prof.span P + 1)))
  have hQe : G.projection *ᵥ e = 0 := by
    have h := projOp_mulVec_one (Prof.isPaddedInverse_properPaddedInverse P)
    rw [hunit] at h
    exact h
  have hfix : (LinearMap.id - Matrix.toLin' G.projection :
      (Fin (Prof.span P + 1) → LambdaField) →ₗ[LambdaField]
        (Fin (Prof.span P + 1) → LambdaField)) e = e := by
    change e - (G.projection *ᵥ e) = e
    rw [hQe, sub_zero]
  have he : restrictPrefix hb e = (Pi.single 0 1 : Fin (k + 1) → LambdaField) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [restrictPrefix, e]
    · have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [restrictPrefix, e, hi, hi']
  change (Pi.single 0 1 : Fin (k + 1) → LambdaField) ∈
    (LinearMap.range (LinearMap.id - Matrix.toLin' G.projection)).map (restrictPrefix hb)
  exact ⟨e, ⟨e, hfix⟩, he⟩

/-- A projection cut makes its projected input and output ranges disjoint. -/
theorem prefix_ranges_disjoint_of_cut {N b : ℕ} (hb : b ≤ N + 1)
    (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (hidem : ∀ x, Matrix.toLin' Q (Matrix.toLin' Q x) = Matrix.toLin' Q x)
    (hcut : ∀ i j : Fin (N + 1), i.val < b → b ≤ j.val → Q i j = 0) :
    (LinearMap.range (Matrix.toLin' Q)).map (restrictPrefix hb) ⊓
      (LinearMap.range (LinearMap.id - Matrix.toLin' Q)).map (restrictPrefix hb) = ⊥ := by
  rw [map_range_inf_map_range_sub_id (restrictPrefix hb) (Matrix.toLin' Q) hidem]
  apply le_antisymm _ bot_le
  rintro _ ⟨v, hv, rfl⟩
  change restrictPrefix hb (Matrix.toLin' Q v) = 0
  have hvzero : ∀ j : Fin (N + 1), j.val < b → v j = 0 := by
    intro j hj
    have h := congrFun hv ⟨j.val, hj⟩
    simpa [restrictPrefix] using h
  ext i
  change (∑ j : Fin (N + 1), Q ⟨i.val, by omega⟩ j * v j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val < b
  · rw [hvzero j hj, mul_zero]
  · have hq := hcut ⟨i.val, by omega⟩ j (by change i.val < b; exact i.isLt) (by omega)
    rw [hq, zero_mul]

/-- The actual proper projection has disjoint input and output ranges at a height-one cut. -/
theorem proper_prefix_ranges_disjoint {n k : ℕ} (P : Profile n)
    (hk : k < Prof.span P) (hcut : heightB P.cells k = 1) :
    let G := properReading P
    let hb : k + 1 ≤ Prof.span P + 1 := by omega
    (LinearMap.range (Matrix.toLin' G.projection)).map (restrictPrefix hb) ⊓
      (LinearMap.range (LinearMap.id - Matrix.toLin' G.projection)).map (restrictPrefix hb) =
        ⊥ := by
  let G := properReading P
  let Q := G.projection
  have hidem : ∀ x, Matrix.toLin' Q (Matrix.toLin' Q x) = Matrix.toLin' Q x := by
    intro x
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul]
    change Matrix.toLin'
      (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) x = _
    rw [projOp_idem (Prof.isPaddedInverse_properPaddedInverse P) (Prof.properPadded_zero_notMem P)]
    rfl
  apply prefix_ranges_disjoint_of_cut
  · exact hidem
  · intro i j hi hj
    exact proper_proj_crossing_zero P hk hcut (by omega) (by omega)

/-- Enlarging one of two disjoint ranges by a line already in the other leaves exactly
that line as their possible intersection. -/
theorem scalar_intersection_of_disjoint_ranges {V : Type*} [AddCommGroup V] [Module K V]
    (I D : Submodule K V) (e : V) (hdis : I ⊓ D = ⊥) (he : e ∈ D) :
    ∀ x ∈ I ⊔ Submodule.span K {e}, x ∈ D → ∃ c : K, x = c • e := by
  have hline : Submodule.span K {e} ≤ D := by
    apply Submodule.span_le.mpr
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    exact he
  intro x hx hD
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  have haD : a ∈ D := by
    have hsub := D.sub_mem hD (hline hb)
    have heq : x - b = a := by rw [← hab]; abel
    rwa [heq] at hsub
  have ha0 : a = 0 := by
    have ha' : a ∈ I ⊓ D := ⟨ha, haD⟩
    rw [hdis] at ha'
    exact ha'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨c, ?_⟩
  rw [← hab, ha0, zero_add, hc]

/-- The actual profile's second-period support is bounded by its first-period support. -/
theorem chart_profile_second_period_upper {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (l : Label) (i : Fin p) :
    support (wordX (cellProfile B).2.cells) (wordY (cellProfile B).2.cells) l (p + i.val) ≤
      support (wordX (cellProfile B).2.cells) (wordY (cellProfile B).2.cells) l i.val := by
  obtain ⟨_, hp, hM, _, _, _, _, _⟩ := chart_numerics hper.symm hχ
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have h2p : 2 * p ≤ span B := by
    have hm := Nat.mul_le_mul_right p hM
    omega
  have hk : p + i.val ≤ span B := by have := i.isLt; omega
  have he := (chart_first_period_upper hχ hch hper).1 l (p + i.val) hk
  have hmod : (p + i.val) % p = i.val := by simp [Nat.mod_eq_of_lt i.isLt]
  rw [hmod] at he
  have h1 := support_eq_of_words (diagram_profile_words B hB (p + i.val)) l
  have h2 := support_eq_of_words (diagram_profile_words B hB i.val) l
  rw [h1, h2]
  exact he

/-- The positive neutral phase masks are contained in the proper first-window support masks. -/
theorem chart_neutral_phase_mask_inclusions {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) :
    ∀ i : Fin p, ∀ (hi : 0 < i.val),
      (i ∈ neutralC (cellProfile B).2 p →
        (⟨i.val, by
          have := (chart_window_bounds hB hχ hch hper).1
          have hp := (chart_numerics hper.symm hχ).2.1
          have := i.isLt
          omega⟩ : Fin (Prof.span (cellProfile B).2 + 1)) ∈
            Finset.univ.image (Prof.properCol (cellProfile B).2)) ∧
      (i ∉ neutralI (cellProfile B).2 p →
        (⟨i.val, by
          have := (chart_window_bounds hB hχ hch hper).1
          have hp := (chart_numerics hper.symm hχ).2.1
          have := i.isLt
          omega⟩ : Fin (Prof.span (cellProfile B).2 + 1)) ∉
            Finset.univ.image (Prof.properRow (cellProfile B).2)) := by
  let P := (cellProfile B).2
  intro i hi
  have hp := (chart_numerics hper.symm hχ).2.1
  have hpP : p ≤ Prof.span P := by
    have h := (chart_window_bounds hB hχ hch hper).1
    change p - 1 < Prof.span P at h
    omega
  have hM := (chart_numerics hper.symm hχ).2.2.1
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have hspanP : span P.cells = span B := by
    have hs := diagram_profile_operator_span B hB
    have he : span P.cells = Prof.span P := by simpa [Prof.span] using (Prof.span_cells (P := P))
    exact he.trans hs
  have h2p : 2 * p ≤ span P.cells := by
    rw [hspanP, hN]
    have hm := Nat.mul_le_mul_right p hM
    omega
  have hiP : i.val < span P.cells := by have := i.isLt; omega
  have hsecond : p + i.val ≤ span P.cells := by have := i.isLt; omega
  have hbinFirst := (closedWord_wordX_wordY P.isConnectedSkew_cells).binary_le hiP.le
  have hbinSecond := (closedWord_wordX_wordY P.isConnectedSkew_cells).binary_le hsecond
  let j : Fin (Prof.span P + 1) := ⟨i.val, by have := i.isLt; omega⟩
  have hjval : j.val = i.val := rfl
  have hj0 : j ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_zero, hjval] at hv
    omega
  have hjlast : j ≠ Fin.last (Prof.span P) := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_last, hjval] at hv
    have := i.isLt
    omega
  constructor
  · intro hC
    have hY : wordY P.cells (p + i.val) = 1 := by simpa [neutralC] using hC
    have hup := chart_profile_second_period_upper hB hχ hch hper .Y i
    change wordY P.cells (p + i.val) ≤ wordY P.cells i.val at hup
    have hY0 : wordY P.cells i.val = 1 := by
      rcases hbinFirst.2 with hz | ho <;> omega
    exact (mem_properCol_iff P j).mpr ⟨hY0, hj0⟩
  · intro hI
    have hXne : wordX P.cells (p + i.val) ≠ 1 := by simpa [neutralI] using hI
    have hX : wordX P.cells (p + i.val) = 0 := by
      rcases hbinSecond.1 with hz | ho <;> omega
    have hup := chart_profile_second_period_upper hB hχ hch hper .X i
    change 1 - wordX P.cells (p + i.val) ≤ 1 - wordX P.cells i.val at hup
    have hX0 : wordX P.cells i.val = 0 := by
      rcases hbinFirst.1 with hz | ho <;> omega
    intro hj
    have h := ((mem_properRow_iff P j).mp hj).1
    change wordX P.cells i.val = 1 at h
    omega

/-- Two finite projections whose prefix decompositions share input and output spaces agree on
positive prefix rows when those spaces intersect only in the scalar line. -/
theorem positive_rows_of_prefix_scalar_intersection {N k : ℕ} (hp : k + 1 ≤ N + 1)
    (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (A D : Submodule K (Fin (k + 1) → K))
    (hP : ∀ x, restrictPrefix hp (P *ᵥ x) ∈ A ∧ restrictPrefix hp (x - P *ᵥ x) ∈ D)
    (hQ : ∀ x, restrictPrefix hp (Q *ᵥ x) ∈ A ∧ restrictPrefix hp (x - Q *ᵥ x) ∈ D)
    (hscalar : ∀ x ∈ A, x ∈ D → ∃ c : K, x = c • (Pi.single 0 1 : Fin (k + 1) → K))
    (i j : Fin (N + 1)) (hi : 0 < i.val) (hip : i.val < k + 1) :
    P i j = Q i j := by
  let x : Fin (N + 1) → K := Pi.single j 1
  have ha : restrictPrefix hp (P *ᵥ x) - restrictPrefix hp (Q *ᵥ x) ∈ A :=
    A.sub_mem (hP x).1 (hQ x).1
  have hd : restrictPrefix hp (P *ᵥ x) - restrictPrefix hp (Q *ᵥ x) ∈ D := by
    have he : restrictPrefix hp (P *ᵥ x) - restrictPrefix hp (Q *ᵥ x) =
        restrictPrefix hp (x - Q *ᵥ x) - restrictPrefix hp (x - P *ᵥ x) := by
      simp only [map_sub]
      abel
    rw [he]
    exact D.sub_mem (hQ x).2 (hP x).2
  obtain ⟨c, hc⟩ := hscalar _ ha hd
  let i' : Fin (k + 1) := ⟨i.val, hip⟩
  have hi' : i' ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_zero] at this
    dsimp [i'] at this
    omega
  have he := congrFun hc i'
  simp only [x, Matrix.mulVec_single_one, Matrix.col, Pi.sub_apply,
    Pi.smul_apply, Pi.single_eq_of_ne hi', smul_zero, restrictPrefix] at he
  exact sub_eq_zero.mp he

/-- The proper first head fits in the physical board. -/
theorem chart_head_bound {B : Diagram} {χ : Chart} {k N : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hm : Prof.span (cellProfile B).2 = N) :
    k + 1 ≤ N + 1 := by
  have h := (profile_chart_cut hB hχ hch hper).1
  rw [hm] at h
  omega

/-- A common prefix input/output decomposition with only scalar intersection.
This is a finite-space construction obligation, not a head-entry equality. -/
structure PrefixScalarGeometry {B : Diagram} {χ : Chart} {k N : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hm : Prof.span (cellProfile B).2 = N)
    {H : LambdaField⟦X⟧} (F : Reading N H) where
  /-- The common prefix input space. -/
  input : Submodule LambdaField (Fin (k + 1) → LambdaField)
  /-- The common prefix output space. -/
  output : Submodule LambdaField (Fin (k + 1) → LambdaField)
  /-- The neutral projection decomposes into those two spaces after restriction. -/
  neutral : ∀ x,
    restrictPrefix (chart_head_bound hB hχ hch hper hm) (F.projection *ᵥ x) ∈ input ∧
    restrictPrefix (chart_head_bound hB hχ hch hper hm) (x - F.projection *ᵥ x) ∈ output
  /-- The actual proper projection gives the same prefix-space decomposition. -/
  proper : ∀ x,
    restrictPrefix (chart_head_bound hB hχ hch hper hm)
      (properProjectionAt (cellProfile B).2 hm *ᵥ x) ∈ input ∧
    restrictPrefix (chart_head_bound hB hχ hch hper hm)
      (x - properProjectionAt (cellProfile B).2 hm *ᵥ x) ∈ output
  /-- The only possible common prefix is the scalar origin. -/
  scalar_intersection : ∀ x ∈ input, x ∈ output → ∃ c : LambdaField,
    x = c • (Pi.single 0 1 : Fin (k + 1) → LambdaField)

/-- Prefix scalar geometry gives the actual positive proper head. -/
theorem chart_neutral_positive_head_of_prefix {B : Diagram} {χ : Chart} {k N : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hm : Prof.span (cellProfile B).2 = N)
    {H : LambdaField⟦X⟧} (F : Reading N H)
    (geo : PrefixScalarGeometry hB hχ hch hper hm F)
    (i j : Fin (k + 1)) (hi : 0 < i.val) :
    (1 - chartRankMatrix hB hχ hch hper) i j =
      F.projection
        ⟨i.val, by have := (profile_chart_cut hB hχ hch hper).1; have := i.isLt; omega⟩
        ⟨j.val, by have := (profile_chart_cut hB hχ hch hper).1; have := j.isLt; omega⟩ := by
  rw [chart_rank_head_at hB hχ hch hper hm]
  symm
  apply positive_rows_of_prefix_scalar_intersection (chart_head_bound hB hχ hch hper hm)
    F.projection (properProjectionAt (cellProfile B).2 hm) geo.input geo.output
    geo.neutral geo.proper geo.scalar_intersection
  · exact hi
  · exact i.isLt

/-- The neutral column phases carried by either canonical strip kind. -/
def stripPhaseCols {p : ℕ} (S : AnyStrip LambdaField p jtSeries) : Finset (Fin p) :=
  match S with
  | .inp T => T.C
  | .out T => T.C

/-- The neutral row phases carried by either canonical strip kind. -/
def stripPhaseRows {p : ℕ} (S : AnyStrip LambdaField p jtSeries) : Finset (Fin p) :=
  match S with
  | .inp T => T.I
  | .out T => T.I

/-- A padded inverse determines both of its selected sets. -/
theorem padded_selections_unique {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    {M L : Matrix (Fin n) (Fin n) R} {C I C' I' : Finset (Fin n)}
    (h : IsPaddedInverse M L C I) (h' : IsPaddedInverse M L C' I') :
    C = C' ∧ I = I' := by
  constructor
  · ext i
    have he := (h.flags_left i).symm.trans (h'.flags_left i)
    by_cases hi : i ∈ C <;> by_cases hi' : i ∈ C' <;> simp_all
  · ext i
    have he := (h.flags_right i).symm.trans (h'.flags_right i)
    by_cases hi : i ∈ I <;> by_cases hi' : i ∈ I' <;> simp_all

/-- The selected sets of a canonical cyclic inverse are its actual neutral phase lists. -/
theorem stripPhase_eq_neutral {n p : ℕ} (P : Profile n) (S : AnyStrip LambdaField p jtSeries)
    (hS : IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC P p) (neutralI P p)) :
    stripPhaseCols S = neutralC P p ∧ stripPhaseRows S = neutralI P p := by
  have hown : IsPaddedInverse (phaseMat p jtSeries) S.L (stripPhaseCols S) (stripPhaseRows S) := by
    cases S with
    | inp T => exact T.hL
    | out T => exact T.hL
  exact padded_selections_unique hown hS

/-- The cyclic-to-finite signal comparison supplies the common low unit gauge. -/
theorem canonical_low_signal {n p : ℕ} (P : Profile n) (S : AnyStrip LambdaField p jtSeries)
    (hp : 0 < p) (F : Reading (Prof.span P) jtSeries)
    (hproper : S.U = (properReading P).signal)
    (hfinite : ∀ j < p, coeff j F.signal = coeff j (PowerSeries.C S.a * S.û)) :
    Through (p - 1) F.signal (properReading P).signal := by
  intro j hj
  have hjp : j < p := by omega
  calc
    coeff j F.signal = coeff j (PowerSeries.C S.a * S.û) := hfinite j hjp
    _ = S.a * coeff j S.û := coeff_C_mul j S.û S.a
    _ = coeff j S.U := (S.U_eq hp j (by omega)).symm
    _ = coeff j (properReading P).signal := congrArg (coeff j) hproper

/-- Matching physical and cyclic first-window masks gives the actual proper-mask inclusions. -/
theorem canonical_prefix_mask_inclusions {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1)
    (F : Reading (Prof.span (cellProfile B).2) jtSeries)
    (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hcols : ∀ i : Fin (k + 1),
      ((⟨i.val, by
        have := (chart_window_bounds hB hχ hch hper).1
        have := i.isLt
        omega⟩ : Fin (Prof.span (cellProfile B).2 + 1)) ∈ F.cols ↔ i ∈ stripPhaseCols S))
    (hrows : ∀ i : Fin (k + 1),
      ((⟨i.val, by
        have := (chart_window_bounds hB hχ hch hper).1
        have := i.isLt
        omega⟩ : Fin (Prof.span (cellProfile B).2 + 1)) ∈ F.rows ↔ i ∈ stripPhaseRows S)) :
    let hb := chart_head_bound hB hχ hch hper rfl
    prefixSet hb (F.cols : Set (Fin (Prof.span (cellProfile B).2 + 1))) ⊆
      insert 0 (prefixSet hb ((properReading (cellProfile B).2).cols : Set _)) ∧
    prefixSet hb (F.rows : Set (Fin (Prof.span (cellProfile B).2 + 1)))ᶜ ⊆
      insert 0 (prefixSet hb ((properReading (cellProfile B).2).rows : Set _)ᶜ) := by
  let P := (cellProfile B).2
  let hb := chart_head_bound hB hχ hch hper rfl
  have hfit : k + 1 ≤ Prof.span P + 1 := hb
  have hs := stripPhase_eq_neutral P S hS
  have hphase := chart_neutral_phase_mask_inclusions hB hχ hch hper
  constructor
  · intro i hi
    by_cases hi0 : i = 0
    · simp [hi0]
    · have hip : 0 < i.val := by
        have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        omega
      let j : Fin (Prof.span P + 1) := ⟨i.val, by have := i.isLt; omega⟩
      have hphysical : j ∈ F.cols := hi
      have hneutral : i ∈ neutralC P (k + 1) := by
        rw [← hs.1]
        exact (hcols i).mp hphysical
      have hproper := (hphase i hip).1 hneutral
      apply Set.mem_insert_of_mem
      change j ∈ Finset.univ.image (Prof.properCol P)
      exact hproper
  · intro i hi
    by_cases hi0 : i = 0
    · simp [hi0]
    · have hip : 0 < i.val := by
        have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        omega
      let j : Fin (Prof.span P + 1) := ⟨i.val, by have := i.isLt; omega⟩
      have hphysical : j ∉ F.rows := hi
      have hneutral : i ∉ neutralI P (k + 1) := by
        rw [← hs.2]
        exact fun h => hphysical ((hrows i).mpr h)
      have hproper := (hphase i hip).2 hneutral
      apply Set.mem_insert_of_mem
      change j ∉ Finset.univ.image (Prof.properRow P)
      exact hproper

/-- The first-window data still required from a finite realization of a canonical cyclic strip. -/
structure CanonicalPrefixMatch {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1)
    (F : Reading (Prof.span (cellProfile B).2) jtSeries)
    (S : AnyStrip LambdaField (k + 1) jtSeries) : Prop where
  /-- The cyclic inverse uses the actual neutral phase masks. -/
  cyclic_inverse : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
    (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1))
  /-- The finite proper signal belongs to the supplied chart. -/
  proper_signal : S.U = (properReading (cellProfile B).2).signal
  /-- The finite neutral signal agrees with the cyclic signal through the first window. -/
  neutral_signal : ∀ j < k + 1, coeff j F.signal = coeff j (PowerSeries.C S.a * S.û)
  /-- The first physical input seats are the cyclic input phases. -/
  cols : ∀ i : Fin (k + 1),
    ((⟨i.val, by have := chart_head_bound hB hχ hch hper rfl; have := i.isLt; omega⟩ :
      Fin (Prof.span (cellProfile B).2 + 1)) ∈ F.cols ↔ i ∈ stripPhaseCols S)
  /-- The first physical output seats are the cyclic output phases. -/
  rows : ∀ i : Fin (k + 1),
    ((⟨i.val, by have := chart_head_bound hB hχ hch hper rfl; have := i.isLt; omega⟩ :
      Fin (Prof.span (cellProfile B).2 + 1)) ∈ F.rows ↔ i ∈ stripPhaseRows S)

/-- The canonical first-window data bound both actual neutral prefix ranges by the proper
ranges plus their explicit gauged-origin columns. -/
theorem canonical_prefix_range_inclusions {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1)
    (F : Reading (Prof.span (cellProfile B).2) jtSeries)
    (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hmatch : CanonicalPrefixMatch hB hχ hch hper F S) :
    let G := properReading (cellProfile B).2
    let hb := chart_head_bound hB hχ hch hper rfl
    (LinearMap.range (Matrix.toLin' F.projection)).map (restrictPrefix hb) ≤
      (LinearMap.range (Matrix.toLin' G.projection)).map (restrictPrefix hb) ⊔
        Submodule.span LambdaField
          {prefixOperator hb (mulMat (Prof.span (cellProfile B).2) G.signal⁻¹) (Pi.single 0 1)} ∧
    (LinearMap.range (Matrix.toLin' (1 - F.projection))).map (restrictPrefix hb) ≤
      (LinearMap.range (Matrix.toLin' (1 - G.projection))).map (restrictPrefix hb) ⊔
        Submodule.span LambdaField
          {prefixOperator hb (mulMat (Prof.span (cellProfile B).2)
            (jtSeries * G.signal)⁻¹) (Pi.single 0 1)} := by
  let P := (cellProfile B).2
  let G := properReading P
  let hb := chart_head_bound hB hχ hch hper rfl
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hlow : Through k F.signal G.signal := by
    have h := canonical_low_signal P S (by omega) F hmatch.proper_signal hmatch.neutral_signal
    simpa using h
  have hmasks := canonical_prefix_mask_inclusions hB hχ hch hper F S hmatch.cyclic_inverse
    hmatch.cols hmatch.rows
  exact ⟨Reading.prefix_input_le_of_masks F G hb hH hlow hmasks.1,
    Reading.prefix_output_le_of_masks F G hb hH hlow hmasks.2⟩

/-- The actual proper ranges and origin line furnish the common prefix scalar geometry. -/
noncomputable def canonicalPrefixScalarGeometry {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1)
    (F : Reading (Prof.span (cellProfile B).2) jtSeries)
    (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hmatch : CanonicalPrefixMatch hB hχ hch hper F S) :
    PrefixScalarGeometry hB hχ hch hper rfl F := by
  let P := (cellProfile B).2
  let G := properReading P
  let hb := chart_head_bound hB hχ hch hper rfl
  let e : Fin (k + 1) → LambdaField := Pi.single 0 1
  let Z := Submodule.span LambdaField {e}
  let I := (LinearMap.range (Matrix.toLin' G.projection)).map (restrictPrefix hb)
  let D := (LinearMap.range (LinearMap.id - Matrix.toLin' G.projection)).map (restrictPrefix hb)
  have hlinG : Matrix.toLin' (1 - G.projection) = LinearMap.id - Matrix.toLin' G.projection := by
    rw [map_sub, Matrix.toLin'_one]
  have hinc := canonical_prefix_range_inclusions hB hχ hch hper F S hmatch
  change (LinearMap.range (Matrix.toLin' F.projection)).map (restrictPrefix hb) ≤
      I ⊔ Submodule.span LambdaField
        {prefixOperator hb (mulMat (Prof.span P) G.signal⁻¹) e} ∧
    (LinearMap.range (Matrix.toLin' (1 - F.projection))).map (restrictPrefix hb) ≤
      (LinearMap.range (Matrix.toLin' (1 - G.projection))).map (restrictPrefix hb) ⊔
        Submodule.span LambdaField
          {prefixOperator hb (mulMat (Prof.span P) (jtSeries * G.signal)⁻¹) e} at hinc
  have hinput : (LinearMap.range (Matrix.toLin' F.projection)).map (restrictPrefix hb) ≤ I ⊔ Z := by
    apply le_trans hinc.1
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    exact proper_input_gauged_origin_mem P hb
  have houtputOrigin :
      prefixOperator hb (mulMat (Prof.span P) (jtSeries * G.signal)⁻¹) e ∈ D := by
    have h := proper_output_gauged_origin_mem P hb
    change prefixOperator hb (mulMat (Prof.span P) (jtSeries * G.signal)⁻¹) e ∈
      (LinearMap.range (Matrix.toLin' (1 - G.projection))).map (restrictPrefix hb) at h
    rw [hlinG] at h
    exact h
  have houtput :
      (LinearMap.range (Matrix.toLin' (1 - F.projection))).map (restrictPrefix hb) ≤ D := by
    apply le_trans hinc.2
    rw [hlinG]
    apply sup_le le_rfl
    exact Submodule.span_le.mpr (by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      exact houtputOrigin)
  have hcut := profile_chart_cut hB hχ hch hper
  have hdis : I ⊓ D = ⊥ := proper_prefix_ranges_disjoint P hcut.1 hcut.2.1
  have heD : e ∈ D := proper_scalar_mem_output_prefix P hb
  refine
    { input := I ⊔ Z
      output := D
      neutral := ?_
      proper := ?_
      scalar_intersection := scalar_intersection_of_disjoint_ranges I D e hdis heD }
  · intro x
    constructor
    · apply hinput
      exact ⟨F.projection *ᵥ x, ⟨x, rfl⟩, rfl⟩
    · apply houtput
      have he : Matrix.toLin' (1 - F.projection) x = x - F.projection *ᵥ x := by
        change (1 - F.projection) *ᵥ x = _
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact ⟨x - F.projection *ᵥ x, ⟨x, he⟩, rfl⟩
  · intro x
    constructor
    · apply Submodule.mem_sup_left
      exact ⟨G.projection *ᵥ x, ⟨x, rfl⟩, rfl⟩
    · exact ⟨x - G.projection *ᵥ x, ⟨x, rfl⟩, rfl⟩

/-- Canonical last-head data include balanced neutral phase lists. -/
theorem stripPhase_balance {p w : ℕ} (S : AnyStrip LambdaField p jtSeries)
    (hS : HeadData w S) : cnt (stripPhaseRows S) w = cnt (stripPhaseCols S) w := by
  cases S <;> exact hS.2.2.2

/-- A physical first-head seat list has the same count as its matched phase list. -/
theorem firstHead_card_eq_phase {N p w : ℕ} (hw : w < p) (hN : w ≤ N)
    (physical : Finset (Fin (N + 1))) (phases : Finset (Fin p))
    (hmatch : ∀ i : Fin (N + 1), (hi : i.val ≤ w) →
      (i ∈ physical ↔ (⟨i.val, by omega⟩ : Fin p) ∈ phases)) :
    (physical.filter fun i => i.val ≤ w).card = cnt phases w := by
  unfold cnt
  apply Finset.card_bij (fun i hi => (⟨i.val, by
    have := (Finset.mem_filter.mp hi).2
    omega⟩ : Fin p))
  · intro i hi
    obtain ⟨himem, hiw⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(hmatch i hiw).mp himem, hiw⟩
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun z : Fin p => z.val) he)
  · intro j hj
    obtain ⟨hjmem, hjw⟩ := Finset.mem_filter.mp hj
    let i : Fin (N + 1) := ⟨j.val, by omega⟩
    have hiw : i.val ≤ w := hjw
    have himem : i ∈ physical := (hmatch i hiw).mpr hjmem
    exact ⟨i, Finset.mem_filter.mpr ⟨himem, hiw⟩, Fin.ext rfl⟩

/-- Matching the first physical head to a canonical strip proves the balanced seat cut. -/
theorem Reading.seat_cut_of_canonical_head {N p w : ℕ} {H : LambdaField⟦X⟧}
    (F : Reading N H) (S : AnyStrip LambdaField p jtSeries) (hw : w < p) (hN : w ≤ N)
    (hS : HeadData w S)
    (hcols : ∀ i : Fin (N + 1), (hi : i.val ≤ w) →
      (i ∈ F.cols ↔ (⟨i.val, by omega⟩ : Fin p) ∈ stripPhaseCols S))
    (hrows : ∀ i : Fin (N + 1), (hi : i.val ≤ w) →
      (i ∈ F.rows ↔ (⟨i.val, by omega⟩ : Fin p) ∈ stripPhaseRows S)) :
    (F.rows.filter fun i => i.val ≤ w).card = (F.cols.filter fun i => i.val ≤ w).card := by
  rw [firstHead_card_eq_phase hw hN F.rows (stripPhaseRows S) hrows,
    firstHead_card_eq_phase hw hN F.cols (stripPhaseCols S) hcols]
  exact stripPhase_balance S hS

/-- Transport the canonical prefix geometry to any equal-sized physical board. -/
noncomputable def canonicalPrefixScalarGeometryAt {B : Diagram} {χ : Chart} {k N : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hm : Prof.span (cellProfile B).2 = N)
    (F : Reading N jtSeries) (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hmatch : CanonicalPrefixMatch hB hχ hch hper (hm.symm ▸ F) S) :
    PrefixScalarGeometry hB hχ hch hper hm F := by
  cases hm
  exact canonicalPrefixScalarGeometry hB hχ hch hper F S hmatch

/-- The canonical prefix match and head data give the neutral seat cut on the physical board. -/
theorem canonicalSeatCutAt {B : Diagram} {χ : Chart} {k N w : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hm : Prof.span (cellProfile B).2 = N)
    (hw : w < k + 1) (hN : w ≤ N)
    (F : Reading N jtSeries) (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hmatch : CanonicalPrefixMatch hB hχ hch hper (hm.symm ▸ F) S)
    (hS : HeadData w S) :
    (F.rows.filter fun i => i.val ≤ w).card = (F.cols.filter fun i => i.val ≤ w).card := by
  cases hm
  apply Reading.seat_cut_of_canonical_head F S hw hN hS
  · intro i hi
    let j : Fin (k + 1) := ⟨i.val, by omega⟩
    simpa [j] using hmatch.cols j
  · intro i hi
    let j : Fin (k + 1) := ⟨i.val, by omega⟩
    simpa [j] using hmatch.rows j

/-- A balanced padded-inverse cut makes the neutral initial row vanish beyond it. -/
theorem Reading.row_zero_beyond_cut {N w : ℕ} {H : K⟦X⟧} (F : Reading N H)
    (hcut : (F.rows.filter fun i => i.val ≤ w).card =
      (F.cols.filter fun i => i.val ≤ w).card)
    {c : Fin (N + 1)} (hc : w < c.val) : F.projection 0 c = 0 := by
  have htri : ∀ i j : Fin (N + 1), i.val < j.val → mulMat N H i j = 0 := by
    intro i j hij
    rw [mulMat_apply, ite_eq_right (by omega)]
  have hcross : ∀ i j : Fin (N + 1), i.val ≤ w → w < j.val → F.inverse i j = 0 :=
    padded_inverse_crossing_zero (mulMat N H) F.inverse F.cols F.rows F.padded htri hcut
  have hLB : (F.inverse * mulMat N (H * F.signal)) 0 c = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hcj : c.val ≤ j.val
    · rw [hcross 0 j (by simp) (by omega), zero_mul]
    · rw [mulMat_apply, ite_eq_right hcj, mul_zero]
  rw [Reading.projection, projOpOf, Matrix.mul_assoc, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = 0
  · subst j
    rw [hLB, mul_zero]
  · have h0j : ¬ j.val ≤ (0 : Fin (N + 1)).val := by
      have : 0 < j.val := by
        have : j.val ≠ 0 := fun h => hj (Fin.ext h)
        omega
      simpa using Nat.not_le_of_gt this
    rw [mulMat_apply, ite_eq_right h0j, zero_mul]

/-- Prefix scalar geometry and a balanced neutral cut transfer the actual proper cut. -/
theorem chart_neutral_cut_of_seat_cut {B : Diagram} {χ : Chart} {k w : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hw : w < k + 1)
    (hm : Prof.span (cellProfile B).2 = twoCopySpan (k + 1) w)
    {H : LambdaField⟦X⟧} (F : Reading (twoCopySpan (k + 1) w) H)
    (hseatcut : (F.rows.filter fun i => i.val ≤ w).card =
      (F.cols.filter fun i => i.val ≤ w).card)
    (geo : PrefixScalarGeometry hB hχ hch hper hm F)
    {r c : Fin (twoCopySpan (k + 1) w + 1)}
    (hr : r.val < k + 1) (hc : k + 1 ≤ c.val) : F.projection r c = 0 := by
  by_cases hr0 : r = 0
  · subst r
    exact Reading.row_zero_beyond_cut F hseatcut (by omega)
  · have hrpos : 0 < r.val := by
      have : r.val ≠ 0 := fun e => hr0 (Fin.ext e)
      omega
    have he := positive_rows_of_prefix_scalar_intersection
      (chart_head_bound hB hχ hch hper hm) F.projection
      (properProjectionAt (cellProfile B).2 hm) geo.input geo.output geo.neutral geo.proper
      geo.scalar_intersection r c hrpos hr
    rw [he]
    exact chart_proper_cut_at hB hχ hch hper hm hr hc

/-- Prefix scalar geometry and the row-zero readout transfer the actual proper cut. -/
theorem chart_neutral_cut_of_prefix {B : Diagram} {χ : Chart} {k w : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hw : w < k + 1)
    (hm : Prof.span (cellProfile B).2 = twoCopySpan (k + 1) w)
    {H : LambdaField⟦X⟧} (F : Reading (twoCopySpan (k + 1) w) H)
    (hrow : RowZeroReadout (k + 1) w F.projection)
    (geo : PrefixScalarGeometry hB hχ hch hper hm F)
    {r c : Fin (twoCopySpan (k + 1) w + 1)}
    (hr : r.val < k + 1) (hc : k + 1 ≤ c.val) : F.projection r c = 0 := by
  by_cases hr0 : r = 0
  · subst r
    exact hrow.cut c (by omega)
  · have hrpos : 0 < r.val := by
      have : r.val ≠ 0 := fun e => hr0 (Fin.ext e)
      omega
    have he := positive_rows_of_prefix_scalar_intersection
      (chart_head_bound hB hχ hch hper hm) F.projection
      (properProjectionAt (cellProfile B).2 hm) geo.input geo.output geo.neutral geo.proper
      geo.scalar_intersection r c hrpos hr
    rw [he]
    exact chart_proper_cut_at hB hχ hch hper hm hr hc

/-- The operator-board span of a two-copy chart is its physical two-copy horizon. -/
theorem domino_chart_profile_span {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (houter : span χ.D = 2) :
    Prof.span (cellProfile B).2 = twoCopySpan (k + 1) χ.ω.width := by
  let P := (cellProfile B).2
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  have hspan : span B = span P.cells := by
    calc
      span B = span (translate v P.cells) := congrArg span hv
      _ = span P.cells := SkewGluing.span_translate v
  have hprof : span P.cells = Prof.span P := by
    simpa [Prof.span] using (Prof.span_cells (P := P))
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  rw [houter] at hN
  calc
    Prof.span (cellProfile B).2 = span P.cells := hprof.symm
    _ = span B := hspan.symm
    _ = 2 * (k + 1) + χ.ω.width := hN
    _ = twoCopySpan (k + 1) χ.ω.width := rfl

/-- Extend a finite matrix by zero outside its physical rows and columns. -/
def zeroExtendMatrix {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (r c : ℤ) : K :=
  if hr : 0 ≤ r ∧ r ≤ N then
    if hc : 0 ≤ c ∧ c ≤ N then M ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩ else 0
  else 0

/-- A finite matrix has no entries above the strip's physical upper bandwidth. -/
def FiniteUpperBand {N : ℕ} (p : ℕ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K) : Prop :=
  ∀ r c, r.val + p ≤ c.val → M r c = 0

/-- The finite zero extension retains a verified upper bandwidth. -/
theorem zeroExtendMatrix_upperBand {N p : ℕ} {M : Matrix (Fin (N + 1)) (Fin (N + 1)) K}
    (hband : FiniteUpperBand p M) (r c : ℤ) (h : r - c < 1 - (p : ℤ)) :
    zeroExtendMatrix M r c = 0 := by
  unfold zeroExtendMatrix
  split_ifs with hr hc
  · apply hband
    change r.toNat + p ≤ c.toNat
    omega
  · rfl
  · rfl

/-- The zero-extended finite matrix as a signed-depth strip. -/
noncomputable def finiteMatrixStrip {N : ℕ} (p : ℕ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K) : Strip K :=
  ofMatrix p (zeroExtendMatrix M)

/-- A banded finite strip has exactly the original matrix entries on the physical board. -/
theorem finiteMatrixStrip_entry {N p : ℕ}
    {M : Matrix (Fin (N + 1)) (Fin (N + 1)) K} (hband : FiniteUpperBand p M)
    (r c : ℕ) (hr : r ≤ N) (hc : c ≤ N) :
    matrixEntry p (finiteMatrixStrip p M) r c = M ⟨r, by omega⟩ ⟨c, by omega⟩ := by
  rw [finiteMatrixStrip,
    matrixEntry_ofMatrix p (zeroExtendMatrix M) (zeroExtendMatrix_upperBand hband)]
  simp [zeroExtendMatrix, hr, hc]

/-- Zero-extending a banded finite matrix commutes with right Toeplitz multiplication
at every physical matrix entry. -/
theorem finiteMatrixStrip_rightMul {N p : ℕ}
    {M : Matrix (Fin (N + 1)) (Fin (N + 1)) K}
    (hband : FiniteUpperBand p M) (W : K⟦X⟧)
    (r c : ℕ) (hr : r ≤ N) (hc : c ≤ N) :
    matrixEntry p (rightMul (finiteMatrixStrip p M) W) r c =
      (M * mulMat N W) ⟨r, by omega⟩ ⟨c, by omega⟩ := by
  classical
  by_cases hd : (1 : ℤ) - p ≤ (r : ℤ) - c
  · have hd' : ((r : ℤ) - c - (1 - (p : ℤ))).toNat = r + p - 1 - c := by omega
    rw [matrixEntry_rightMul p _ _ hd, hd', Matrix.mul_apply]
    let T : Finset ℕ := (Finset.range (r + p - 1 - c + 1)).filter fun j => c + j ≤ N
    let V : Finset (Fin (N + 1)) := Finset.univ.filter fun j =>
      c ≤ j.val ∧ j.val ≤ r + p - 1
    have hleft :
        (∑ j ∈ Finset.range (r + p - 1 - c + 1),
          matrixEntry p (finiteMatrixStrip p M) r (c + j) * coeff j W) =
        ∑ j ∈ T, matrixEntry p (finiteMatrixStrip p M) r (c + j) * coeff j W := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hnot
      have hjN : N < c + j := by
        have hn : ¬ c + j ≤ N := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
        omega
      have hz : matrixEntry p (finiteMatrixStrip p M) r (c + j) = 0 := by
        rw [finiteMatrixStrip,
          matrixEntry_ofMatrix p (zeroExtendMatrix M) (zeroExtendMatrix_upperBand hband)]
        simp [zeroExtendMatrix, hr, show ¬ ((c : ℤ) + j ≤ N) by omega]
      rw [hz, zero_mul]
    have hright :
        (∑ j : Fin (N + 1), M ⟨r, by omega⟩ j * mulMat N W j ⟨c, by omega⟩) =
          ∑ j ∈ V, M ⟨r, by omega⟩ j * mulMat N W j ⟨c, by omega⟩ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hnot
      by_cases hlow : c ≤ j.val
      · have hhigh : r + p ≤ j.val := by
          have hn : ¬ (c ≤ j.val ∧ j.val ≤ r + p - 1) := by
            intro hh
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
          omega
        rw [hband ⟨r, by omega⟩ j hhigh, zero_mul]
      · rw [mulMat_apply, ite_eq_right hlow, mul_zero]
    rw [hleft, hright]
    apply Finset.sum_bij (fun j hj => (⟨c + j, by
      have := (Finset.mem_filter.mp hj).2
      omega⟩ : Fin (N + 1)))
    · intro j hj
      obtain ⟨hjrange, hjN⟩ := Finset.mem_filter.mp hj
      have hjd := Finset.mem_range.mp hjrange
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change c ≤ c + j ∧ c + j ≤ r + p - 1
      constructor <;> omega
    · intro i _ j _ he
      have he' := congrArg (fun z : Fin (N + 1) => z.val) he
      change c + i = c + j at he'
      omega
    · intro j hj
      obtain ⟨_, hjc, hjupper⟩ := Finset.mem_filter.mp hj
      refine ⟨j.val - c, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_range.mpr
          omega
        · have := j.isLt
          omega
      · apply Fin.ext
        change c + (j.val - c) = j.val
        omega
    · intro j hj
      have hjN := (Finset.mem_filter.mp hj).2
      have he := finiteMatrixStrip_entry hband r (c + j) hr hjN
      push_cast at he
      rw [he, mulMat_apply, ite_eq_left (by change c ≤ c + j; omega)]
      simp
  · have hfar : r + p ≤ c := by omega
    rw [matrixEntry, depthEntry, ite_eq_right hd, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : c ≤ j.val
    · have hz := hband ⟨r, by omega⟩ j (by change r + p ≤ j.val; omega)
      rw [hz, zero_mul]
    · rw [mulMat_apply, ite_eq_right hj, mul_zero]

/-- Keep only the positive-board rows before the first period. -/
def firstPeriodRows {N : ℕ} (p : ℕ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  fun r c => if r.val < p then M r c else 0

/-- The physical upper entries of a bilateral compensated strip match the finite operator. -/
def UpperCompensatedReadout {N p : ℕ} {H : LambdaField⟦X⟧}
    (F F' : Reading N H) (C : Strip LambdaField) : Prop :=
  ∀ (r c : ℕ) (hr : r < p) (hrc : r ≤ c) (hc : c ≤ N),
    matrixEntry p C r c = F.compensated F' ⟨r, by omega⟩ ⟨c, by omega⟩

/-- The strip bandwidth forces the matching finite upper rows to have the same bandwidth. -/
theorem firstPeriodRows_upperBand {N p : ℕ} {H : LambdaField⟦X⟧}
    {F F' : Reading N H} {C : Strip LambdaField}
    (hread : UpperCompensatedReadout (p := p) F F' C) :
    FiniteUpperBand p (firstPeriodRows p (F.compensated F')) := by
  intro r c hfar
  by_cases hr : r.val < p
  · have hrc : r.val ≤ c.val := by omega
    have hc : c.val ≤ N := by have := c.isLt; omega
    have he := hread r.val c.val hr hrc hc
    have hz : matrixEntry p C r.val c.val = 0 := by
      unfold matrixEntry depthEntry
      rw [ite_eq_right (by omega)]
    have hmat : F.compensated F' r c = 0 := by
      have h := he.symm.trans hz
      simpa using h
    simp [firstPeriodRows, hr, hmat]
  · simp [firstPeriodRows, hr]

/-- Every term in an upper-row strip convolution lies inside the two-period horizon. -/
theorem firstPeriod_convolution_within_horizon {N p r c j : ℕ}
    (hN : 2 * p ≤ N + 1) (hr : r < p)
    (hnear : c ≤ r + p - 1) (hj : j ≤ r + p - 1 - c) : c + j ≤ N := by
  omega

/-- On the first-period upper rows, the bilateral convolution has no terms beyond the
physical horizon.  Thus the compensated readout determines the actual finite projection. -/
theorem upper_uncompensate_of_readout {N p : ℕ} {H : LambdaField⟦X⟧}
    {F F' : Reading N H} {C : Strip LambdaField}
    (hH : constantCoeff H ≠ 0) (hN : 2 * p ≤ N + 1)
    (hread : UpperCompensatedReadout (p := p) F F' C)
    (r c : ℕ) (hr : r < p) (hrc : r ≤ c) (hc : c ≤ N) :
    matrixEntry p (rightMul C (F.weight F')) r c =
      F.projection ⟨r, by omega⟩ ⟨c, by omega⟩ := by
  let M := F.compensated F'
  let M₀ := firstPeriodRows p M
  have hband : FiniteUpperBand p M₀ := firstPeriodRows_upperBand hread
  have hrN : r ≤ N := by omega
  have he : matrixEntry p (rightMul C (F.weight F')) r c =
      matrixEntry p (rightMul (finiteMatrixStrip p M₀) (F.weight F')) r c := by
    by_cases hd : (1 : ℤ) - p ≤ (r : ℤ) - c
    · rw [matrixEntry_rightMul p _ _ hd, matrixEntry_rightMul p _ _ hd]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hjbound : ((r : ℤ) - c - (1 - (p : ℤ))).toNat = r + p - 1 - c := by omega
      rw [hjbound] at hj'
      have hcj : c + j ≤ N :=
        firstPeriod_convolution_within_horizon hN hr (by omega) (by omega)
      have hrj : r ≤ c + j := by omega
      have h1 := hread r (c + j) hr hrj hcj
      have h2 := finiteMatrixStrip_entry hband r (c + j) hrN hcj
      have heq : ((c : ℤ) + j) = ((c + j : ℕ) : ℤ) := by push_cast; rfl
      rw [heq, h1, h2]
      simp [M₀, firstPeriodRows, hr, M]
    · unfold matrixEntry depthEntry
      rw [ite_eq_right hd, ite_eq_right hd]
  rw [he, finiteMatrixStrip_rightMul hband (F.weight F') r c hrN hc]
  have hrow : ∀ j : Fin (N + 1), M₀ ⟨r, by omega⟩ j = M ⟨r, by omega⟩ j := by
    intro j
    simp [M₀, firstPeriodRows, hr]
  have hproduct :
      (M₀ * mulMat N (F.weight F')) ⟨r, by omega⟩ ⟨c, by omega⟩ =
        (M * mulMat N (F.weight F')) ⟨r, by omega⟩ ⟨c, by omega⟩ := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hrow]
  rw [hproduct]
  exact congrArg (fun P => P ⟨r, by omega⟩ ⟨c, by omega⟩)
    (Reading.projection_eq_compensated_mul_weight F F' hH).symm

/-- The remaining finite unrolling obligation: the bilateral compensated strip, after
right multiplication by the weight, restricts to the actual finite matrix product. -/
def CompensatedUnroll {N p : ℕ} {H : LambdaField⟦X⟧}
    (F F' : Reading N H) (C : Strip LambdaField) : Prop :=
  ∀ (r c : ℕ) (hr : r ≤ N) (hc : c ≤ N),
    matrixEntry p (rightMul C (F.weight F')) r c =
      (F.compensated F' * mulMat N (F.weight F')) ⟨r, by omega⟩ ⟨c, by omega⟩

/-- The natural zero extension supplies finite uncompensation when the actual matrix is banded. -/
theorem CompensatedUnroll.of_finiteUpperBand {N p : ℕ} {H : LambdaField⟦X⟧}
    (F F' : Reading N H) (hband : FiniteUpperBand p (F.compensated F')) :
    CompensatedUnroll (p := p) F F' (finiteMatrixStrip p (F.compensated F')) := by
  intro r c hr hc
  exact finiteMatrixStrip_rightMul hband (F.weight F') r c hr hc

/-- A global private-row period of a zero-extended finite strip forces every physical
private upper entry to vanish. -/
theorem finiteMatrixStrip_private_period_forces_zero {N p g : ℕ}
    {M : Matrix (Fin (N + 1)) (Fin (N + 1)) K}
    (hg : 0 < g) (hband : FiniteUpperBand p M)
    (hperiod : PrivatePeriodThrough p g g 0 (finiteMatrixStrip p M))
    (r c : ℕ) (hrN : r ≤ N) (hcN : c ≤ N) (hrc : r ≤ c) (hr : 0 < r % g) :
    M ⟨r, by omega⟩ ⟨c, by omega⟩ = 0 := by
  have hprivate : ¬ (g : ℤ) ∣ (r : ℤ) := by
    intro hd
    have hd' : g ∣ r := Int.natCast_dvd_natCast.mp hd
    have := Nat.mod_eq_zero_of_dvd hd'
    omega
  have hm : N < r + (N + 1) * g := by
    have hmul := Nat.mul_le_mul_left (N + 1) hg
    omega
  have hshift :
      matrixEntry p (finiteMatrixStrip p M)
        (r + (N + 1) * g) (c + (N + 1) * g) = 0 := by
    rw [finiteMatrixStrip,
      matrixEntry_ofMatrix p (zeroExtendMatrix M) (zeroExtendMatrix_upperBand hband)]
    have hm' : (N : ℤ) < (r : ℤ) + ((N + 1 : ℕ) : ℤ) * g := by exact_mod_cast hm
    have hnot : ¬ (r : ℤ) + ((N + 1 : ℕ) : ℤ) * g ≤ N := not_le_of_gt hm'
    push_cast at hnot
    simp [zeroExtendMatrix, hnot]
  have he := (hperiod.iterate (dvd_refl g) (N + 1))
    ((r : ℤ) - c) (by omega) r hprivate
  have he' :
      matrixEntry p (finiteMatrixStrip p M)
          (r + (N + 1) * g) (c + (N + 1) * g) =
        matrixEntry p (finiteMatrixStrip p M) r c := by
    unfold matrixEntry
    convert he using 1
    congr 1
    all_goals ring
  rw [hshift, finiteMatrixStrip_entry hband r c hrN hcN] at he'
  exact he'.symm

/-- A checked finite unrolling reads the actual neutral projection, not a surrogate operator. -/
theorem CompensatedUnroll.projection {N p : ℕ} {H : LambdaField⟦X⟧}
    {F F' : Reading N H} {C : Strip LambdaField}
    (h : CompensatedUnroll (p := p) F F' C) (hH : constantCoeff H ≠ 0)
    (r c : ℕ) (hr : r ≤ N) (hc : c ≤ N) :
    matrixEntry p (rightMul C (F.weight F')) r c = F.projection ⟨r, by omega⟩ ⟨c, by omega⟩ := by
  rw [h r c hr hc, ← Reading.projection_eq_compensated_mul_weight F F' hH]

/-- Scalar-space and finite-unrolling data produce every field of the promoted-period input. -/
noncomputable def promotedPeriodInputOfNeutralReading {B : Diagram} {χ : Chart} {k g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (houter : span χ.D = 2)
    (F F' : Reading (twoCopySpan (k + 1) χ.ω.width) jtSeries)
    (C : Strip LambdaField)
    (hperiod : PrivatePeriodThrough (k + 1) g g 0 C)
    (hread : UpperCompensatedReadout (p := k + 1) F F' C)
    (hseatcut : (F.rows.filter fun i => i.val ≤ χ.ω.width).card =
      (F.cols.filter fun i => i.val ≤ χ.ω.width).card)
    (geo : PrefixScalarGeometry hB hχ hch hper
      (domino_chart_profile_span hB hχ hch hper houter) F) :
    PromotedPeriodInput (1 - chartRankMatrix hB hχ hch hper) g
      (twoCopySpan (k + 1) χ.ω.width) where
  entries := fun r c => matrixEntry (k + 1) (rightMul C (F.weight F')) r c
  head := by
    intro i j hi hij
    have hm := domino_chart_profile_span hB hχ hch hper houter
    have hc : j.val ≤ twoCopySpan (k + 1) χ.ω.width := by
      have := j.isLt
      unfold twoCopySpan
      omega
    have hN : 2 * (k + 1) ≤ twoCopySpan (k + 1) χ.ω.width + 1 := by
      unfold twoCopySpan
      omega
    rw [upper_uncompensate_of_readout (by rw [constantCoeff_jtSeries]; exact one_ne_zero)
      hN hread i.val j.val i.isLt hij hc]
    exact chart_neutral_positive_head_of_prefix hB hχ hch hper hm F geo i j hi
  period := by
    intro r c t hr hrc _
    exact upper_period_of_compensated C (F.weight F') hperiod r c t hr hrc
  cut := by
    intro r c hr hc hcN
    have hm := domino_chart_profile_span hB hχ hch hper houter
    have hw := (chart_numerics hper.symm hχ).2.2.2.1
    have hN : 2 * (k + 1) ≤ twoCopySpan (k + 1) χ.ω.width + 1 := by
      unfold twoCopySpan
      omega
    rw [upper_uncompensate_of_readout (by rw [constantCoeff_jtSeries]; exact one_ne_zero)
      hN hread r c hr (by omega) hcN]
    exact chart_neutral_cut_of_seat_cut hB hχ hch hper hw hm F hseatcut geo hr hc

/-- A canonical strip's balanced head supplies the seat cut for the promoted-period input. -/
noncomputable def promotedPeriodInputOfCanonicalReading {B : Diagram} {χ : Chart} {k g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (houter : span χ.D = 2)
    (F F' : Reading (twoCopySpan (k + 1) χ.ω.width) jtSeries)
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData χ.ω.width S)
    (C : Strip LambdaField) (hperiod : PrivatePeriodThrough (k + 1) g g 0 C)
    (hread : UpperCompensatedReadout (p := k + 1) F F' C)
    (hmatch : CanonicalPrefixMatch hB hχ hch hper
      ((domino_chart_profile_span hB hχ hch hper houter).symm ▸ F) S) :
    PromotedPeriodInput (1 - chartRankMatrix hB hχ hch hper) g
      (twoCopySpan (k + 1) χ.ω.width) := by
  have hw := (chart_numerics hper.symm hχ).2.2.2.1
  have hN : χ.ω.width ≤ twoCopySpan (k + 1) χ.ω.width := by
    unfold twoCopySpan
    omega
  have hm := domino_chart_profile_span hB hχ hch hper houter
  have hcut := canonicalSeatCutAt hB hχ hch hper hm hw hN F S hmatch hS
  let geo := canonicalPrefixScalarGeometryAt hB hχ hch hper hm F S hmatch
  exact promotedPeriodInputOfNeutralReading hB hχ hch hper houter F F' C hperiod hread hcut geo

end SkewRestorationTensor
