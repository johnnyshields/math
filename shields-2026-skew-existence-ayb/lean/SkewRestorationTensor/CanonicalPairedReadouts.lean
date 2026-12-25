/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CanonicalPairedReadouts.lean (cited tensor)
import SkewRestorationTensor.CanonicalContinuation

/-!
# Paired readouts of canonical finite strips

The actual repeated phase masks and finite unrolling give the row-zero and unit-column
readouts used to compare the two compensated readings.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Words NeutralContinuation PowerSeries
open scoped Matrix

/-- Each canonical finite reading has a homogeneous mask on one side. -/
theorem canonicalFiniteReading_unit_column_zero {N k w : ℕ}
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData w S)
    (hmod : N % (k + 1) = w) (i : Fin (N + 1)) (hi : i ≠ 0) :
    (canonicalFiniteReading S hS hmod).projection i 0 = 0 := by
  let F := canonicalFiniteReading S hS hmod
  apply F.unit_column_positive_zero ?_ i hi
  cases S with
  | inp T =>
    left
    intro j hj
    have hm : (⟨j.val % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) ∈ T.I :=
      (Finset.mem_filter.mp hj).2
    have hz := coeff_eq_zero_of_phase_zero j.val ((cyclic_input_masks T.hL T.s).2 _ hm)
    change coeff j.val (jtSeries * (PowerSeries.C T.a * T.û)) = 0
    rw [show jtSeries * (PowerSeries.C T.a * T.û) =
      PowerSeries.C T.a * (jtSeries * T.û) by ring, coeff_C_mul]
    simp [DominoStrip.û, hz]
  | out T =>
    right
    intro j hj
    have hm : (⟨j.val % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) ∉ T.C := by
      intro h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hz := coeff_eq_zero_of_phase_zero j.val ((cyclic_output_masks T.hL T.r).1 _ hm)
    change coeff j.val (PowerSeries.C T.a * T.û) = 0
    rw [coeff_C_mul]
    simp [DominoStripOut.û, hz]

/-- The finite canonical projection has the actual row-zero cut and translated first head. -/
theorem canonicalFiniteReading_rowZero {k w : ℕ}
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hw : w < k + 1)
    (hS : HeadData w S)
    (hmod : twoCopySpan (k + 1) w % (k + 1) = w) :
    RowZeroReadout (k + 1) w (canonicalFiniteReading S hS hmod).projection := by
  let p := k + 1
  let N := twoCopySpan p w
  let F := canonicalFiniteReading S hS hmod
  have hp : 0 < p := by dsimp [p]; omega
  have hcut := Reading.seat_cut_of_canonical_head F S hw (by dsimp [N, twoCopySpan]; omega) hS
    (by intro i hi; simp [F, canonicalFiniteReading, readingOfRepeatedInverse,
      repeatedPhaseSeats, Nat.mod_eq_of_lt (show i.val < k + 1 by omega)])
    (by intro i hi; simp [F, canonicalFiniteReading, readingOfRepeatedInverse,
      repeatedPhaseSeats, Nat.mod_eq_of_lt (show i.val < k + 1 by omega)])
  have hhead : ∀ i j : Fin p, i.val ≤ N % p → N % p < j.val → coeff 0 (S.L i j) = 0 := by
    intro i j hi hj
    have hm : N % p = w := hmod
    apply canonical_cyclic_inverse_head_cut S hS
    · simpa [hm] using hi
    · simpa [hm] using hj
  let A := phaseMat p F.signal⁻¹ * S.L * phaseMat p (jtSeries * F.signal)
  have hunroll : unrollPhaseMatrix N hp A = F.projection := by
    change unrollPhaseMatrix N hp A =
      mulMat N F.signal⁻¹ * unrollPhaseMatrix N hp S.L * mulMat N (jtSeries * F.signal)
    exact unrollPhaseMatrix_gauged hp S.L F.signal⁻¹ (jtSeries * F.signal) hhead
  constructor
  · intro j hj
    let r : Fin (N + 1) := ⟨p, by dsimp [N, twoCopySpan]; omega⟩
    let c : Fin (N + 1) := ⟨p + j.val, by dsimp [N, twoCopySpan]; omega⟩
    rw [← hunroll]
    have hjp : j.val < p := by omega
    have hjdiv : j.val / p = 0 := Nat.div_eq_of_lt hjp
    have hjmod : j.val % p = j.val := Nat.mod_eq_of_lt hjp
    have hcdiv : c.val / p = 1 := by
      dsimp [c]
      rw [Nat.add_comm, Nat.add_div_right _ hp, hjdiv]
    have hcmod : c.val % p = j.val := by
      dsimp [c]
      rw [Nat.add_comm, Nat.add_mod_right, hjmod]
    have hrdiv : r.val / p = 1 := by dsimp [r]; exact Nat.div_self hp
    have hrmod : r.val % p = 0 := by dsimp [r]; exact Nat.mod_self p
    rw [unrollPhaseMatrix_same_block hp A 0 j (by simpa using hjdiv.symm),
      unrollPhaseMatrix_same_block hp A r c (by omega)]
    congr 2 <;> apply Fin.ext <;> simp [hjmod, hrmod, hcmod]
  · intro j hj
    exact SkewRestorationTensor.Reading.row_zero_beyond_cut F hcut hj

/-- Equal actual finite canonical weights give both common paired operator matrices. -/
theorem common_canonical_finite_pairs {k w : ℕ} (hw : w < k + 1)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData w S) (hS' : HeadData w S')
    (hT : HeadData w T) (hT' : HeadData w T')
    (hmod : twoCopySpan (k + 1) w % (k + 1) = w)
    (hW : Through (twoCopySpan (k + 1) w) (cyclicReadingWeight S S')
      (cyclicReadingWeight T T')) :
    let F := canonicalFiniteReading S hS hmod
    let F' := canonicalFiniteReading S' hS' hmod
    let G := canonicalFiniteReading T hT hmod
    let G' := canonicalFiniteReading T' hT' hmod
    F.projection + F'.projection = G.projection + G'.projection ∧
      F.compensated F' + F'.compensated F = G.compensated G' + G'.compensated G := by
  let F := canonicalFiniteReading S hS hmod
  let F' := canonicalFiniteReading S' hS' hmod
  let G := canonicalFiniteReading T hT hmod
  let G' := canonicalFiniteReading T' hT' hmod
  have hW' : Through (twoCopySpan (k + 1) w) (F.weight F') (G.weight G') := hW
  apply common_neutral_pairs (by omega) (by rw [constantCoeff_jtSeries]; exact one_ne_zero)
    F F' G G' hW' exists_full_hall_variation
    ((canonicalFiniteReading_rowZero S hw hS hmod).add
      (canonicalFiniteReading_rowZero S' hw hS' hmod))
    ((canonicalFiniteReading_rowZero T hw hT hmod).add
      (canonicalFiniteReading_rowZero T' hw hT' hmod))
  · intro i hi
    rw [Matrix.add_apply, canonicalFiniteReading_unit_column_zero S hS hmod i hi,
      canonicalFiniteReading_unit_column_zero S' hS' hmod i hi, add_zero]
  · intro i hi
    rw [Matrix.add_apply, canonicalFiniteReading_unit_column_zero T hT hmod i hi,
      canonicalFiniteReading_unit_column_zero T' hT' hmod i hi, add_zero]

/-- Schur-equal proper two-copy charts have common actual paired finite operators. -/
theorem canonical_paired_readouts_of_chart_pair {B H : Diagram} {χ θ : Chart} {k r : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T') :
    let w := χ.ω.width
    let hmod : twoCopySpan (k + 1) w % (k + 1) = w := by
      have hw : w < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
      simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
    ∃ (hS : HeadData w S) (hS' : HeadData w S')
      (hT : HeadData w T) (hT' : HeadData w T'),
      let F := canonicalFiniteReading S hS hmod
      let F' := canonicalFiniteReading S' hS' hmod
      let G := canonicalFiniteReading T hT hmod
      let G' := canonicalFiniteReading T' hT' hmod
      F.projection + F'.projection = G.projection + G'.projection ∧
        F.compensated F' + F'.compensated F = G.compensated G' + G'.compensated G := by
  let w := χ.ω.width
  have hw : w < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
  have hmod : twoCopySpan (k + 1) w % (k + 1) = w := by
    simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  have hspanB := domino_chart_profile_span hB hχ hch hp hD
  have hspanH := domino_chart_profile_span hH hθ hch' hp' hC
  have hwB : Prof.span P - 2 * (k + 1) = w := by
    rw [hP] at hspanB
    change Prof.span P = 2 * (k + 1) + w at hspanB
    omega
  have hwidth : θ.ω.width = w := by
    have he := span_eq_of_cellSchur_eq hB hH hEq
    have h1 := (chart_numerics_of_isChartOf hp.symm hχ hch).1
    have h2 := (chart_numerics_of_isChartOf hp'.symm hθ hch').1
    rw [hD] at h1
    rw [hC] at h2
    omega
  have hwH : Prof.span Q - 2 * (k + 1) = w := by
    rw [hQ] at hspanH
    change Prof.span Q = 2 * (k + 1) + θ.ω.width at hspanH
    omega
  have hc := hcanonical
  obtain ⟨_, _, _, _, _, hs, hs', ht, ht'⟩ := hc
  rw [hwB] at hs hs'
  rw [hwH] at ht ht'
  refine ⟨hs, hs', ht, ht', ?_⟩
  apply common_canonical_finite_pairs hw S S' T T' hs hs' ht ht' hmod
  exact canonical_weights_eq_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
    S S' T T' hcanonical

end SkewRestorationTensor
