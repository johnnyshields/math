/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ActualContinuationMasks.lean (cited tensor)
import SkewRestorationTensor.FiniteNeutralStrip

/-!
# Actual continuation masks

The physical mask comparison for the canonical finite reading of a two-copy chart.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Words NeutralContinuation PowerSeries
open scoped Matrix

variable {K : Type*} [Field K]

/-- A restored cyclic delta phase has no further coefficient after its first period. -/
theorem coeff_zero_of_phase_delta_after_first {p : ℕ} (hp : 0 < p) {u : K⟦X⟧}
    (k : ℕ) (hk : p ≤ k) {s : Fin p}
    (h : phase p u (k % p) = if (⟨k % p, Nat.mod_lt _ hp⟩ : Fin p) = s then 1 else 0) :
    coeff k u = 0 := by
  have hq : k / p ≠ 0 := Nat.ne_of_gt (Nat.div_pos hk hp)
  have he := congrArg (coeff (k / p)) h
  rw [coeff_phase] at he
  have hk' : k / p * p + k % p = k := by
    simpa [Nat.mul_comm] using Nat.div_add_mod k p
  rw [hk'] at he
  split_ifs at he <;> simpa [coeff_one, hq] using he

/-- In later periods the exceptional restored amplitude no longer contributes at any
forbidden input or tested output phase. -/
theorem canonicalSignal_late_masks (N : ℕ) {p : ℕ} (hp : 0 < p)
    (S : AnyStrip LambdaField p jtSeries) (i : Fin (N + 1)) (hi : p ≤ i.val) :
    (i ∉ repeatedPhaseSeats N hp (stripPhaseCols S) →
      coeffVec N (PowerSeries.C S.a * S.û) i = 0) ∧
    (i ∈ repeatedPhaseSeats N hp (stripPhaseRows S) →
      coeffVec N (jtSeries * (PowerSeries.C S.a * S.û)) i = 0) := by
  constructor
  · intro hnot
    cases S with
    | inp T =>
      have hphase : (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ T.C := by
        intro hm
        apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      have hz := coeff_zero_of_phase_delta_after_first hp i.val hi
        ((cyclic_input_masks T.hL T.s).1 _ hphase)
      change coeff i.val (PowerSeries.C T.a * T.û) = 0
      rw [coeff_C_mul]
      simp [DominoStrip.û, hz]
    | out T =>
      have hphase : (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ T.C := by
        intro hm
        apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      have hz := coeff_eq_zero_of_phase_zero i.val ((cyclic_output_masks T.hL T.r).1 _ hphase)
      change coeff i.val (PowerSeries.C T.a * T.û) = 0
      rw [coeff_C_mul]
      simp [DominoStripOut.û, hz]
  · intro hmem
    cases S with
    | inp T =>
      have hphase : (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ T.I :=
        (Finset.mem_filter.mp hmem).2
      have hz := coeff_eq_zero_of_phase_zero i.val ((cyclic_input_masks T.hL T.s).2 _ hphase)
      change coeff i.val (jtSeries * (PowerSeries.C T.a * T.û)) = 0
      rw [show jtSeries * (PowerSeries.C T.a * T.û) =
        PowerSeries.C T.a * (jtSeries * T.û) by ring, coeff_C_mul]
      simp [DominoStrip.û, hz]
    | out T =>
      have hphase : (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ T.I :=
        (Finset.mem_filter.mp hmem).2
      have hz := coeff_zero_of_phase_delta_after_first hp i.val hi
        ((cyclic_output_masks T.hL T.r).2 _ hphase)
      change coeff i.val (jtSeries * (PowerSeries.C T.a * T.û)) = 0
      rw [show jtSeries * (PowerSeries.C T.a * T.û) =
        PowerSeries.C T.a * (jtSeries * T.û) by ring, coeff_C_mul]
      simp [DominoStripOut.û, hz]

/-- The neutral and proper input signals agree through the first two complete periods. -/
theorem canonicalSignal_eq_proper_before {n p : ℕ} (P : Profile n) (hp : 0 < p)
    (S : AnyStrip LambdaField p jtSeries)
    (hproper : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) :
    ∀ j < 2 * p, coeff j (PowerSeries.C S.a * S.û) =
      coeff j (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) := by
  intro j hj
  rw [coeff_C_mul, ← S.U_eq hp j hj, hproper]

/-- Multiplication by the heat preserves the actual two-period signal agreement. -/
theorem canonicalOutput_eq_proper_before {n p : ℕ} (P : Profile n) (hp : 0 < p)
    (S : AnyStrip LambdaField p jtSeries)
    (hproper : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) :
    ∀ j < 2 * p, coeff j (jtSeries * (PowerSeries.C S.a * S.û)) =
      coeff j (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) := by
  exact coeff_mul_congr_lt (fun _ _ => rfl) (canonicalSignal_eq_proper_before P hp S hproper)

/-- On the final head, actual proper input seats lie in the repeated neutral inputs, and
nonterminal neutral output tests lie among the actual proper output tests. -/
theorem chart_last_head_mask_inclusions {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (houter : span χ.D = 2)
    (S : AnyStrip LambdaField p jtSeries)
    (hS : IsPaddedInverse (phaseMat p jtSeries) S.L
      (neutralC (cellProfile B).2 p) (neutralI (cellProfile B).2 p)) :
    let P := (cellProfile B).2
    ∀ i : Fin (Prof.span P + 1),
      (2 * p ≤ i.val → i ∈ Finset.univ.image (Prof.properCol P) →
        i ∈ repeatedPhaseSeats (Prof.span P) (by
          have := (chart_numerics hper.symm hχ).2.1
          omega) (stripPhaseCols S)) ∧
      (2 * p ≤ i.val → i.val < Prof.span P →
        i ∈ repeatedPhaseSeats (Prof.span P) (by
          have := (chart_numerics hper.symm hχ).2.1
          omega) (stripPhaseRows S) → i ∈ Finset.univ.image (Prof.properRow P)) := by
  let P := (cellProfile B).2
  have hp : 2 ≤ p := (chart_numerics hper.symm hχ).2.1
  have hp0 : 0 < p := by omega
  have hw : χ.ω.width < p := (chart_numerics hper.symm hχ).2.2.2.1
  have hNB : span B = 2 * p + χ.ω.width := by
    simpa only [houter] using (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have hNP : Prof.span P = 2 * p + χ.ω.width := by
    have hs := diagram_profile_operator_span B hB
    exact hs.trans hNB
  change Prof.span (cellProfile B).2 = 2 * p + χ.ω.width at hNP
  have hv := chart_at_most_two_slots hB hχ hch hper
  have hheads := head_word_facts hB hp hw hNB hv
  have hsets := stripPhase_eq_neutral P S hS
  dsimp only
  intro i
  have himax : i.val ≤ 2 * p + χ.ω.width := by have := i.isLt; omega
  constructor
  · intro hilast hiC
    let r := i.val - 2 * p
    have hrw : r ≤ χ.ω.width := by dsimp [r]; omega
    have hrp : r < p := by omega
    have he : 2 * p + r = i.val := by dsimp [r]; omega
    have hmod : i.val % p = r := by
      rw [← he, show 2 * p + r = r + p * 2 by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hrp]
    have hyP : wordY P.cells (2 * p + r) = 1 := by
      rw [he]
      exact ((mem_properCol_iff P i).mp hiC).1
    have hyB : wordY B (2 * p + r) = 1 :=
      (diagram_profile_words B hB _).2.symm.trans hyP
    have hymB := hheads.1 r hrw hyB
    have hymP : wordY P.cells (p + r) = 1 :=
      (diagram_profile_words B hB _).2.trans hymB
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hsets.1]
    simp only [neutralC, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [hmod] using hymP
  · intro hilast hinonterminal hiI
    let r := i.val - 2 * p
    have hrw : r < χ.ω.width := by dsimp [r]; omega
    have hrp : r < p := by omega
    have he : 2 * p + r = i.val := by dsimp [r]; omega
    have hmod : i.val % p = r := by
      rw [← he, show 2 * p + r = r + p * 2 by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hrp]
    have hphase := (Finset.mem_filter.mp hiI).2
    rw [hsets.2] at hphase
    have hxmP : wordX P.cells (p + r) = 1 := by
      simpa [neutralI, hmod] using hphase
    have hxmB : wordX B (p + r) = 1 :=
      (diagram_profile_words B hB _).1.symm.trans hxmP
    have hxB := hheads.2.1 r hrw hxmB
    have hxP : wordX P.cells i.val = 1 := by
      rw [← he]
      exact (diagram_profile_words B hB _).1.trans hxB
    apply (mem_properRow_iff P i).mpr
    refine ⟨hxP, ?_⟩
    intro hlast
    have hv := congrArg Fin.val hlast
    simp only [Fin.val_last] at hv
    change i.val = Prof.span (cellProfile B).2 at hv
    exact (Nat.ne_of_lt hinonterminal) hv

/-- The canonical two-copy strip satisfies the actual last-mask extension on the repeated
neutral seats, with the true terminal coefficient of the proper signal. -/
theorem chart_canonical_lastMaskExtension {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (houter : span χ.D = 2)
    (S : AnyStrip LambdaField p jtSeries)
    (hS : IsPaddedInverse (phaseMat p jtSeries) S.L
      (neutralC (cellProfile B).2 p) (neutralI (cellProfile B).2 p))
    (hproper : S.U = unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries) :
    let P := (cellProfile B).2
    let N := Prof.span P
    LastMaskExtension
      (repeatedPhaseSeats N (by have := (chart_numerics hper.symm hχ).2.1; omega)
        (stripPhaseCols S))
      (repeatedPhaseSeats N (by have := (chart_numerics hper.symm hχ).2.1; omega)
        (stripPhaseRows S))
      jtSeries (unitU N (Prof.properPaddedInverse P) jtSeries) (PowerSeries.C S.a * S.û)
      (coeff N (valueV N (Prof.properPaddedInverse P) jtSeries)) := by
  let P := (cellProfile B).2
  let N := Prof.span P
  let U := unitU N (Prof.properPaddedInverse P) jtSeries
  let u := PowerSeries.C S.a * S.û
  have hp : 0 < p := by have := (chart_numerics hper.symm hχ).2.1; omega
  have hN : N = 2 * p + χ.ω.width := by
    have hs := diagram_profile_operator_span B hB
    have hn := (chart_numerics_of_isChartOf hper.symm hχ hch).1
    rw [houter] at hn
    exact hs.trans hn
  have hincl := chart_last_head_mask_inclusions hB hχ hch hper houter S hS
  change LastMaskExtension (repeatedPhaseSeats N hp (stripPhaseCols S))
    (repeatedPhaseSeats N hp (stripPhaseRows S)) jtSeries U u
    (coeff N (valueV N (Prof.properPaddedInverse P) jtSeries))
  constructor
  · intro i hnot
    by_cases hfirst : i.val < 2 * p
    · have he := canonicalSignal_eq_proper_before P hp S hproper i.val hfirst
      change coeff i.val (u - U) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr he
    · have hlate := (canonicalSignal_late_masks N hp S i (by omega)).1 hnot
      have hnotC : i ∉ Finset.univ.image (Prof.properCol P) := by
        intro hiC
        exact hnot ((hincl i).1 (by omega) hiC)
      have hi0 : i ≠ 0 := by
        intro he
        have hv := congrArg Fin.val he
        simp only [Fin.val_zero] at hv
        omega
      have hUzero : coeff i.val U = 0 := Prof.unitU_support P hi0 hnotC
      change coeff i.val (u - U) = 0
      rw [map_sub]
      change coeff i.val u = 0 at hlate
      rw [hlate, hUzero, sub_self]
  · intro i hI
    by_cases hfirst : i.val < 2 * p
    · have he := canonicalOutput_eq_proper_before P hp S hproper i.val hfirst
      have hilast : i ≠ Fin.last N := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_last] at hv
        omega
      change coeff i.val (jtSeries * (u - U)) =
        -coeff N (valueV N (Prof.properPaddedInverse P) jtSeries) *
          (Pi.single (Fin.last N) (1 : LambdaField) : Fin (N + 1) → LambdaField) i
      rw [mul_sub, map_sub, Pi.single_eq_of_ne hilast, mul_zero]
      exact sub_eq_zero.mpr he
    · have hlate := (canonicalSignal_late_masks N hp S i (by omega)).2 hI
      by_cases hilast : i = Fin.last N
      · subst i
        change coeff N (jtSeries * (u - U)) =
          -coeff N (valueV N (Prof.properPaddedInverse P) jtSeries) *
            (Pi.single (Fin.last N) (1 : LambdaField) : Fin (N + 1) → LambdaField) (Fin.last N)
        rw [mul_sub, map_sub, Pi.single_eq_same, mul_one]
        change coeff N (jtSeries * u) = 0 at hlate
        rw [hlate, zero_sub]
        rfl
      · have hiN : i.val < N := by
          have hle : i.val ≤ N := by have := i.isLt; omega
          have hne : i.val ≠ N := fun he => hilast (Fin.ext (by simpa using he))
          omega
        have hproperI : i ∈ Finset.univ.image (Prof.properRow P) :=
          (hincl i).2 (by omega) hiN hI
        have hVzero := coeff_valueV_of_mem (Prof.isPaddedInverse_properPaddedInverse P) hproperI
        change coeff i.val (jtSeries * (u - U)) =
          -coeff N (valueV N (Prof.properPaddedInverse P) jtSeries) *
            (Pi.single (Fin.last N) (1 : LambdaField) : Fin (N + 1) → LambdaField) i
        rw [mul_sub, map_sub, Pi.single_eq_of_ne hilast, mul_zero]
        change coeff i.val (jtSeries * u) = 0 at hlate
        change coeff i.val (jtSeries * U) = 0 at hVzero
        rw [hlate, hVzero, sub_self]

/-- The canonical finite reading carries the actual last-mask extension. -/
theorem chart_canonicalReading_lastMaskExtension {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (houter : span χ.D = 2)
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hHead : HeadData χ.ω.width S)
    (hS : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries) :
    let P := (cellProfile B).2
    let N := Prof.span P
    let hmod : N % (k + 1) = χ.ω.width := by
      have hN := domino_chart_profile_span hB hχ hch hper houter
      have hw : χ.ω.width < k + 1 := (chart_numerics (p := k + 1) hper.symm hχ).2.2.2.1
      change Prof.span (cellProfile B).2 % (k + 1) = χ.ω.width
      rw [hN]
      simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
    let F := canonicalFiniteReading S hHead hmod
    LastMaskExtension F.cols F.rows jtSeries (unitU N (Prof.properPaddedInverse P) jtSeries)
      F.signal (coeff N (valueV N (Prof.properPaddedInverse P) jtSeries)) := by
  exact chart_canonical_lastMaskExtension hB hχ hch hper houter S hS hproper

/-- The canonical strip signal satisfies the exact terminal-column correction through the
physical horizon, with the actual proper terminal coefficient. -/
theorem chart_canonical_terminal_correction {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (houter : span χ.D = 2)
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hHead : HeadData χ.ω.width S)
    (hS : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries) :
    let P := (cellProfile B).2
    let N := Prof.span P
    let hmod : N % (k + 1) = χ.ω.width := by
      have hN := domino_chart_profile_span hB hχ hch hper houter
      have hw : χ.ω.width < k + 1 := (chart_numerics (p := k + 1) hper.symm hχ).2.2.2.1
      change Prof.span (cellProfile B).2 % (k + 1) = χ.ω.width
      rw [hN]
      simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
    let F := canonicalFiniteReading S hHead hmod
    Through N F.signal
      (unitU N (Prof.properPaddedInverse P) jtSeries -
        PowerSeries.C (coeff N (valueV N (Prof.properPaddedInverse P) jtSeries)) *
          responseCol F.inverse (Fin.last N)) := by
  let P := (cellProfile B).2
  let N := Prof.span P
  have hmod : N % (k + 1) = χ.ω.width := by
    have hN := domino_chart_profile_span hB hχ hch hper houter
    have hw : χ.ω.width < k + 1 := (chart_numerics (p := k + 1) hper.symm hχ).2.2.2.1
    change Prof.span (cellProfile B).2 % (k + 1) = χ.ω.width
    rw [hN]
    simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  let F := canonicalFiniteReading S hHead hmod
  change Through N F.signal
    (unitU N (Prof.properPaddedInverse P) jtSeries -
      PowerSeries.C (coeff N (valueV N (Prof.properPaddedInverse P) jtSeries)) *
        responseCol F.inverse (Fin.last N))
  exact last_mask_correction F.padded
    (chart_canonicalReading_lastMaskExtension hB hχ hch hper houter S hHead hS hproper)

/-- The constant cyclic inverse is the actual proper inverse on the middle period. -/
theorem chart_canonical_middle_inverse {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (houter : span χ.D = 2)
    (S : AnyStrip LambdaField p jtSeries)
    (hS : IsPaddedInverse (phaseMat p jtSeries) S.L
      (neutralC (cellProfile B).2 p) (neutralI (cellProfile B).2 p)) :
    ∃ hm : 2 * p ≤ Prof.span (cellProfile B).2,
      ∀ i j : Fin p, coeff 0 (S.L i j) =
        Prof.properPaddedInverse (cellProfile B).2
          (posMid (cellProfile B).2 hm i) (posMid (cellProfile B).2 hm j) := by
  have hp : 2 ≤ p := (chart_numerics hper.symm hχ).2.1
  have hw : χ.ω.width < p := (chart_numerics hper.symm hχ).2.2.2.1
  have hN : span B = 2 * p + χ.ω.width := by
    simpa only [houter] using (chart_numerics_of_isChartOf hper.symm hχ hch).1
  obtain ⟨hm, hmid⟩ :=
    chart_middle_block hB hp hw hN (chart_at_most_two_slots hB hχ hch hper)
  refine ⟨hm, ?_⟩
  have hmapped := isPaddedInverse_map (constantCoeff : LambdaField⟦X⟧ →+* LambdaField) hS
  change IsPaddedInverse (toeplitzBlock p) (S.L.map constantCoeff)
    (neutralC (cellProfile B).2 p) (neutralI (cellProfile B).2 p) at hmapped
  have he := hmapped.unique hmid
  intro i j
  have hij := congrArg (fun M : Matrix (Fin p) (Fin p) LambdaField => M i j) he
  simpa [Matrix.map_apply, coeff_zero_eq_constantCoeff_apply] using hij

/-- The two boundaries surrounding the middle head are genuine proper-square cuts. -/
theorem chart_proper_middle_head_cuts {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (houter : span χ.D = 2) :
    heightB (cellProfile B).2.cells (p - 1) = 1 ∧
      heightB (cellProfile B).2.cells (p + χ.ω.width) = 1 := by
  have hp : 2 ≤ p := (chart_numerics hper.symm hχ).2.1
  have hw : χ.ω.width < p := (chart_numerics hper.symm hχ).2.2.2.1
  have hN : span B = 2 * p + χ.ω.width := by
    simpa only [houter] using (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have hfirst : heightB B (p - 1) = 1 := chart_first_window_cut hB hχ hch hper
  have hD : heightB χ.D 1 = 1 := by
    have h := (closedWord_wordX_wordY hχ.1).height_pred
    change heightB χ.D (span χ.D - 1) = 1 at h
    simpa [houter] using h
  have hfacts := chart_facts hB hχ hch hper rfl hp (M := 2) le_rfl hw hN
  have hsample := hfacts.2.2.2.2 1 (by omega)
  have hmiddle : heightB B (p + χ.ω.width) = 1 := by
    simpa [hD] using hsample.1.symm
  constructor
  · rw [heightB_cellProfile hB (by omega)]
    exact hfirst
  · rw [heightB_cellProfile hB (by omega)]
    exact hmiddle

/-- Division and phase of a position in the third period. -/
theorem two_periods_divmod {p r : ℕ} (hp : 0 < p) (hr : r < p) :
    (2 * p + r) / p = 2 ∧ (2 * p + r) % p = r := by
  have he : 2 * p + r = r + 2 * p := by ring
  rw [he]
  constructor
  · rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- On the same period block, finite unrolling is the constant phase-inverse block. -/
theorem unrollPhaseMatrix_same_block {N p : ℕ} (hp : 0 < p)
    (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (r c : Fin (N + 1))
    (hblock : r.val / p = c.val / p) :
    unrollPhaseMatrix N hp L r c =
      coeff 0 (L ⟨r.val % p, Nat.mod_lt _ hp⟩ ⟨c.val % p, Nat.mod_lt _ hp⟩) := by
  simp [unrollPhaseMatrix, hblock]

/-- The actual finite neutral inverse has no terminal-column entries before its last head. -/
theorem canonicalFiniteReading_inverse_before_last {N k w : ℕ}
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hHead : HeadData w S)
    (hmod : N % (k + 1) = w) (hw : w < k + 1) (hN : N = 2 * (k + 1) + w)
    (i : Fin (N + 1)) (hi : i.val < 2 * (k + 1)) :
    (canonicalFiniteReading S hHead hmod).inverse i (Fin.last N) = 0 := by
  let hp : 0 < k + 1 := by omega
  have hc : N / (k + 1) = 2 := by
    rw [hN]
    exact (two_periods_divmod hp hw).1
  have hir : i.val / (k + 1) < 2 :=
    (Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using hi)
  change unrollPhaseMatrix N hp S.L i (Fin.last N) = 0
  unfold unrollPhaseMatrix
  simp only [Fin.val_last]
  rw [ite_eq_right (by omega : ¬ N / (k + 1) ≤ i.val / (k + 1))]

/-- The actual neutral terminal inverse column is the translated proper middle-head column. -/
theorem chart_canonical_inverse_last_head {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (houter : span χ.D = 2)
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hHead : HeadData χ.ω.width S)
    (hS : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1))) :
    let P := (cellProfile B).2
    let N := Prof.span P
    let hmod : N % (k + 1) = χ.ω.width := by
      have hN := domino_chart_profile_span hB hχ hch hper houter
      have hw : χ.ω.width < k + 1 := (chart_numerics (p := k + 1) hper.symm hχ).2.2.2.1
      change Prof.span (cellProfile B).2 % (k + 1) = χ.ω.width
      rw [hN]
      simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
    let F := canonicalFiniteReading S hHead hmod
    ∀ i : Fin (N + 1), (hi1 : k + 1 ≤ i.val) → (hi2 : i.val ≤ k + 1 + χ.ω.width) →
      F.inverse ⟨i.val + (k + 1), by
        have hN := domino_chart_profile_span hB hχ hch hper houter
        unfold twoCopySpan at hN
        change Prof.span (cellProfile B).2 = _ at hN
        change i.val + (k + 1) < Prof.span (cellProfile B).2 + 1
        omega⟩ (Fin.last N) =
      Prof.properPaddedInverse P i ⟨k + 1 + χ.ω.width, by
        have hN := domino_chart_profile_span hB hχ hch hper houter
        unfold twoCopySpan at hN
        change Prof.span (cellProfile B).2 = _ at hN
        change k + 1 + χ.ω.width < Prof.span (cellProfile B).2 + 1
        omega⟩ := by
  let P := (cellProfile B).2
  let N := Prof.span P
  let p := k + 1
  let w := χ.ω.width
  have hp : 0 < p := by dsimp [p]; omega
  have hw : w < p := (chart_numerics (p := p) hper.symm hχ).2.2.2.1
  have hN : N = 2 * p + w := by
    exact domino_chart_profile_span hB hχ hch hper houter
  have hmod : N % p = w := by
    rw [hN]
    exact (two_periods_divmod hp hw).2
  obtain ⟨hm, hmiddle⟩ := chart_canonical_middle_inverse hB hχ hch hper houter S hS
  let F := canonicalFiniteReading S hHead hmod
  change ∀ i : Fin (N + 1), (hi1 : p ≤ i.val) → (hi2 : i.val ≤ p + w) →
    F.inverse ⟨i.val + p, by omega⟩ (Fin.last N) =
      Prof.properPaddedInverse P i ⟨p + w, by omega⟩
  intro i hi1 hi2
  let a : Fin p := ⟨i.val - p, by omega⟩
  let b : Fin p := ⟨w, hw⟩
  let r : Fin (N + 1) := ⟨i.val + p, by omega⟩
  have ha : a.val < p := a.isLt
  have hrow : r.val = 2 * p + a.val := by dsimp [r, a]; omega
  have hrdiv : r.val / p = 2 := by rw [hrow]; exact (two_periods_divmod hp ha).1
  have hrmod : r.val % p = a.val := by rw [hrow]; exact (two_periods_divmod hp ha).2
  have hNdiv : N / p = 2 := by rw [hN]; exact (two_periods_divmod hp hw).1
  have hrphase : (⟨r.val % p, Nat.mod_lt _ hp⟩ : Fin p) = a := Fin.ext hrmod
  have hcphase : (⟨(Fin.last N).val % p, Nat.mod_lt _ hp⟩ : Fin p) = b := by
    apply Fin.ext
    simp [hmod, b]
  have hmidrow : posMid P hm a = i := by
    apply Fin.ext
    change p + a.val = i.val
    dsimp [a]
    omega
  have hmidcol : posMid P hm b = (⟨p + w, by omega⟩ : Fin (N + 1)) := by
    apply Fin.ext
    change p + b.val = p + w
    rfl
  change unrollPhaseMatrix N hp S.L r (Fin.last N) = _
  rw [unrollPhaseMatrix_same_block hp S.L r (Fin.last N) (by
    change r.val / p = N / p
    omega), hrphase, hcphase, hmiddle a b, hmidrow, hmidcol]

/-- The inverse-block readout on a board identified with the physical two-copy span. -/
theorem last_readout_of_inverse_blocks_at {m p w : ℕ}
    (hm : m = twoCopySpan p w)
    {L L₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {H U u : K⟦X⟧} (hH : constantCoeff H = 1)
    (hU : constantCoeff U = 1) (hu : constantCoeff u = 1) (gauges : Through w u U)
    (beforeLast : ∀ i : Fin (m + 1), i.val < 2 * p → L i (Fin.last m) = 0)
    (beforeProper : ∀ i : Fin (m + 1), i.val < p →
      L₀ i ⟨p + w, by rw [hm]; unfold twoCopySpan; omega⟩ = 0)
    (afterProper : ∀ i j : Fin (m + 1), i.val ≤ p + w → p + w < j.val → L₀ i j = 0)
    (block : ∀ (i : Fin (m + 1)) (_ : p ≤ i.val) (hi : i.val ≤ p + w),
      L ⟨i.val + p, by have hh := hm; unfold twoCopySpan at hh; omega⟩ (Fin.last m) =
        L₀ i ⟨p + w, by rw [hm]; unfold twoCopySpan; omega⟩) :
    LastColumnReadout p w (hm ▸ projOpOf L H u) (hm ▸ projOpOf L₀ H U) := by
  subst m
  apply last_readout_of_inverse_blocks hH hU hu gauges beforeLast
  · simpa [middleColumn] using beforeProper
  · simpa [middleColumn, Fin.le_def, Fin.lt_def] using afterProper
  · simpa [middleColumn] using block

/-- The actual proper and neutral terminal projection columns satisfy the translated
two-copy readout, without a separate readout hypothesis. -/
theorem chart_canonical_lastColumnReadout {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (houter : span χ.D = 2)
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hHead : HeadData χ.ω.width S)
    (hS : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries) :
    let P := (cellProfile B).2
    let N := Prof.span P
    let hm : N = twoCopySpan (k + 1) χ.ω.width :=
      domino_chart_profile_span hB hχ hch hper houter
    let hmod : N % (k + 1) = χ.ω.width := by
      rw [hm]
      have hw : χ.ω.width < k + 1 := (chart_numerics hper.symm hχ).2.2.2.1
      simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
    let F := canonicalFiniteReading S hHead hmod
    LastColumnReadout (k + 1) χ.ω.width
      (hm ▸ projOpOf F.inverse jtSeries F.signal)
      (hm ▸ projOpOf (Prof.properPaddedInverse P) jtSeries
        (unitU N (Prof.properPaddedInverse P) jtSeries)) := by
  let P := (cellProfile B).2
  let N := Prof.span P
  let p := k + 1
  let w := χ.ω.width
  have hp : 0 < p := by dsimp [p]; omega
  have hw : w < p := (chart_numerics (p := p) hper.symm hχ).2.2.2.1
  have hm : N = twoCopySpan p w := domino_chart_profile_span hB hχ hch hper houter
  have hN : N = 2 * p + w := hm
  have hmod : N % p = w := by rw [hN]; exact (two_periods_divmod hp hw).2
  let F := canonicalFiniteReading S hHead hmod
  change LastColumnReadout p w (hm ▸ projOpOf F.inverse jtSeries F.signal)
    (hm ▸ projOpOf (Prof.properPaddedInverse P) jtSeries
      (unitU N (Prof.properPaddedInverse P) jtSeries))
  have hlow := canonicalSignal_eq_proper_before P hp S hproper
  have hu : constantCoeff F.signal = 1 := by
    have h := hlow 0 (by omega)
    change coeff 0 F.signal = _ at h
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      Prof.unitU_zero] at h
    exact h
  have hU : constantCoeff (unitU N (Prof.properPaddedInverse P) jtSeries) = 1 :=
    Prof.unitU_zero P
  have hg : Through w F.signal (unitU N (Prof.properPaddedInverse P) jtSeries) := by
    intro j hj
    exact hlow j (by omega)
  have hcuts := chart_proper_middle_head_cuts hB hχ hch hper houter
  apply last_readout_of_inverse_blocks_at hm constantCoeff_jtSeries hU hu hg
  · exact canonicalFiniteReading_inverse_before_last S hHead hmod hw hN
  · intro i hi
    apply proper_inverse_crossing P (k := p - 1) (by omega) hcuts.1
    · omega
    · change p - 1 < p + w
      omega
  · intro i j hi hj
    exact proper_inverse_crossing P (k := p + w) (by omega) hcuts.2 i j hi hj
  · exact chart_canonical_inverse_last_head hB hχ hch hper houter S hHead hS

/-- The actual proper terminal coefficient is unchanged by exchanging the two readings. -/
theorem proper_terminal_eq_turned {m : ℕ}
    {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m H) L C I)
    (h0 : 0 ∉ C) (hlast : Fin.last m ∉ I) :
    coeff m (valueV m L H) = coeff m (valueV m (antiT L) H) := by
  have hturn := hL.antiT
  rw [antiT_mulMat] at hturn
  have hlast' : Fin.last m ∉ C.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]
    simpa using h0
  have h1 := SkewRestorationClock.Ribbon.coeff_W_eq_chi hL hlast
  have h2 := SkewRestorationClock.Ribbon.coeff_W_eq_chi hturn hlast'
  have hinv : antiT (antiT L) = L := by
    ext i j
    simp [antiT]
  rw [hinv] at h2
  rw [← h1, ← h2]
  congr 1
  ring

end SkewRestorationTensor
