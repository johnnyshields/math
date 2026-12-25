/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/EndWindowDetection.lean (cited tensor)
import SkewRestorationTensor.PrefixProjection
import SkewRestorationTensor.WindowWords
import SkewRestorationTensor.PairedProper

/-!
# Detecting chart end windows

The actual proper-square projection on a chart's first window agrees with that
of its inner diagram, and analogously for the turned reading.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino PowerSeries
open scoped Matrix

/-- The actual operator-board span equals the span of a connected diagram. -/
theorem diagram_profile_operator_span (B : Diagram) (hB : IsConnectedSkew B) :
    Prof.span (cellProfile B).2 = span B := by
  let P := (cellProfile B).2
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  have hsp : span P.cells = span B := by
    simpa only [SkewGluing.span_translate] using (congrArg span hv).symm
  have he : Prof.span P = span P.cells := by
    simpa [Prof.span] using (congrArg Int.toNat P.span_cells).symm
  exact he.trans hsp

/-- Passing from a connected diagram to its normalized profile preserves both words. -/
theorem diagram_profile_words (B : Diagram) (hB : IsConnectedSkew B) (k : ℕ) :
    wordX (cellProfile B).2.cells k = wordX B k ∧
      wordY (cellProfile B).2.cells k = wordY B k := by
  let P := (cellProfile B).2
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  have hx := SkewRestorationClock.Operators.wordX_translate v P.isConnectedSkew_cells k
  have hy := SkewRestorationClock.Operators.wordY_translate v P.isConnectedSkew_cells k
  exact ⟨hx.symm.trans (congrArg (fun D => wordX D k) hv.symm),
    hy.symm.trans (congrArg (fun D => wordY D k) hv.symm)⟩

/-- Equal words through a position have equal height there. -/
theorem height_eq_of_initial_words {B C : Diagram} {k : ℕ}
    (h : ∀ j ≤ k, wordX B j = wordX C j ∧ wordY B j = wordY C j) :
    heightB B k = heightB C k := by
  unfold heightB wordHeight
  apply Finset.sum_congr rfl
  intro j hj
  have he := h j (by have := Finset.mem_range.mp hj; omega)
  rw [he.1, he.2]

/-- The actual proper projection, cropped through the indicated cut. -/
noncomputable def diagramProjectionPrefix (B : Diagram) (k : ℕ)
    (hk : k < Prof.span (cellProfile B).2) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) LambdaField :=
  prefixBoard (Nat.le_of_lt hk) (projOp (Prof.span (cellProfile B).2)
    (Prof.properPaddedInverse (cellProfile B).2) jtSeries)

/-- Identical actual boundary words through a common height-one cut give
identical actual projection prefixes, independently of the full spans. -/
theorem diagram_projection_prefix_eq_of_words {B C : Diagram} {k : ℕ}
    (hB : IsConnectedSkew B) (hC : IsConnectedSkew C)
    (hkB : k < Prof.span (cellProfile B).2) (hkC : k < Prof.span (cellProfile C).2)
    (hcutB : heightB B k = 1) (hcutC : heightB C k = 1)
    (hwords : ∀ j ≤ k, wordX B j = wordX C j ∧ wordY B j = wordY C j) :
    diagramProjectionPrefix B k hkB = diagramProjectionPrefix C k hkC := by
  let P := (cellProfile B).2
  let Q := (cellProfile C).2
  have hP : heightB P.cells k = 1 := by
    rw [height_eq_of_initial_words (fun j _ => diagram_profile_words B hB j)]
    exact hcutB
  have hQ : heightB Q.cells k = 1 := by
    rw [height_eq_of_initial_words (fun j _ => diagram_profile_words C hC j)]
    exact hcutC
  have hX : ∀ j ≤ k, wordX P.cells j = wordX Q.cells j := by
    intro j hj
    exact (diagram_profile_words B hB j).1 |>.trans
      ((hwords j hj).1.trans (diagram_profile_words C hC j).1.symm)
  have hY : ∀ j ≤ k, wordY P.cells j = wordY Q.cells j := by
    intro j hj
    exact (diagram_profile_words B hB j).2 |>.trans
      ((hwords j hj).2.trans (diagram_profile_words C hC j).2.symm)
  obtain ⟨hflagsC, hflagsI⟩ := proper_prefix_flags_eq_of_words P Q hkB hkC hX hY
  exact proper_projection_prefix_eq P Q hkB hkC hP hQ hflagsC hflagsI

/-- The first window lies strictly inside both actual operator boards. -/
theorem chart_window_bounds {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) :
    p - 1 < Prof.span (cellProfile B).2 ∧
      p - 1 < Prof.span (cellProfile χ.ω.E).2 := by
  obtain ⟨_, hp, hM, _, _, _, hE, _⟩ := chart_numerics hper.symm hχ
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have hm := Nat.mul_le_mul_right p hM
  rw [diagram_profile_operator_span B hB,
    diagram_profile_operator_span χ.ω.E hχ.2.2.2.1.1, hN, hE]
  omega

/-- The first pitch window of a proper chart has a height-one cut. -/
theorem chart_first_window_cut {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) : heightB B (p - 1) = 1 := by
  obtain ⟨_, hp, hM, hw, _, _, _, _⟩ := chart_numerics hper.symm hχ
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have h := chart_facts hB hχ hch hper rfl hp hM hw hN
  have hzero : heightB χ.D 0 = 1 := by
    simp [heightB, wordHeight_zero, wordY_zero, wordX_zero]
  have hs := h.2.2.2.2 0 (by omega)
  simpa only [zero_mul, zero_add, one_mul, hzero] using
    (hs.1.trans hs.2.1).symm

/-- A chart's inner and parent have identical boundary words on the first pitch window. -/
theorem chart_first_window_words {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (j : ℕ) (hj : j < p) :
    wordX χ.ω.E j = wordX B j ∧ wordY χ.ω.E j = wordY B j := by
  obtain ⟨_, hp, hM, hw, _, _, _, _⟩ := chart_numerics hper.symm hχ
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  exact chart_inner_first_window hB hχ hch hper rfl hp hM hw hN hj

/-- In the first reading, the proper projection window of a chart's parent
equals the actual proper projection window of its inner diagram. -/
theorem chart_projection_first_window {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) :
    diagramProjectionPrefix B (p - 1) (chart_window_bounds hB hχ hch hper).1 =
      diagramProjectionPrefix χ.ω.E (p - 1) (chart_window_bounds hB hχ hch hper).2 := by
  have hp : 2 ≤ p := (chart_numerics hper.symm hχ).2.1
  have hword : ∀ j ≤ p - 1, wordX B j = wordX χ.ω.E j ∧
      wordY B j = wordY χ.ω.E j := by
    intro j hj
    have hh := chart_first_window_words hB hχ hch hper j (by omega)
    exact ⟨hh.1.symm, hh.2.symm⟩
  have hcutB := chart_first_window_cut hB hχ hch hper
  have hcutE : heightB χ.ω.E (p - 1) = 1 := by
    rw [← height_eq_of_initial_words hword]
    exact hcutB
  exact diagram_projection_prefix_eq_of_words hB hχ.2.2.2.1.1
    (chart_window_bounds hB hχ hch hper).1 (chart_window_bounds hB hχ hch hper).2
    hcutB hcutE hword

/-- The turned chart has the same pitch. -/
theorem chart_turn_period {χ : Chart} {p : ℕ} (hper : χ.period = p) :
    χ.rotate.period = p := by
  change χ.ω.rotate.period = p
  rw [MarkedInner.period_rotate]
  exact hper

/-- In the opposite reading, the turned parent and turned inner likewise have
identical actual proper projection windows. -/
theorem chart_projection_turned_window {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) :
    let hBr := isConnectedSkew_rotate hB
    let hχr := hχ.rotate
    let hchr := TwoRoots.chart_rotate hχ hch
    let hperr := chart_turn_period hper
    diagramProjectionPrefix (rotate B) (p - 1)
        (chart_window_bounds hBr hχr hchr hperr).1 =
      diagramProjectionPrefix (rotate χ.ω.E) (p - 1)
        (chart_window_bounds hBr hχr hchr hperr).2 := by
  exact chart_projection_first_window (isConnectedSkew_rotate hB) hχ.rotate
    (TwoRoots.chart_rotate hχ hch) (chart_turn_period hper)

/-- Upper-triangular agreement gives identical restricted suffix rows. -/
theorem suffix_eq_of_upper_eq {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K)
    (upper : ∀ i j, i ≤ j → A i j = B i j) (i j : Fin n) (hji : j ≤ i) :
    rowSuffix i (A j) = rowSuffix i (B j) := by
  funext c
  by_cases hc : i ≤ c
  · simp only [rowSuffix, ite_eq_left hc]
    exact upper j c (hji.trans hc)
  · simp [rowSuffix, hc]

/-- The row-span flag test depends only on the upper triangle. -/
theorem flags_eq_of_upper_eq {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K)
    (upper : ∀ i j, i ≤ j → A i j = B i j) (i : Fin n) :
    (rowSuffix i (A i) ∉ priorRows A i ↔ rowSuffix i (B i) ∉ priorRows B i) := by
  have hs : rowSuffix i (A i) = rowSuffix i (B i) :=
    suffix_eq_of_upper_eq A B upper i i le_rfl
  have hp : priorRows A i = priorRows B i := by
    unfold priorRows
    congr 1
    ext r
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, suffix_eq_of_upper_eq A B upper i j hj.le⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, (suffix_eq_of_upper_eq A B upper i j hj.le).symm⟩
  rw [hs, hp]

/-- A padded projection whose selected columns omit zero has zero first row. -/
theorem padded_projection_row_zero {K : Type*} [Field K] {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧)
    (C I : Finset (Fin (m + 1))) (hL : IsPaddedInverse (mulMat m H) L C I)
    (h0 : 0 ∉ C) (hH : constantCoeff H = 1) :
    ∀ j, projOp m L H 0 j = 0 := by
  let A := projOp m L H
  have prior : priorRows A 0 = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, _⟩
    exact ((not_lt_of_ge (Fin.zero_le j)) hj).elim
  have hflag := (padded_projection_flag_tests hL h0 hH 0).1
  have hmem : rowSuffix 0 (A 0) ∈ priorRows A 0 := by
    by_contra hn
    exact h0 (hflag.mp hn)
  rw [prior] at hmem
  have hzero : rowSuffix 0 (A 0) = 0 := hmem
  intro j
  have hj := congrFun hzero j
  simpa [rowSuffix] using hj

/-- Positive upper-triangular agreement of two actual proper projection
prefixes recovers both boundary words through their common interior cut. -/
theorem proper_words_of_positive_upper {n n' k : ℕ} (P : Profile n) (Q : Profile n')
    (hp : k < Prof.span P) (hq : k < Prof.span Q)
    (hcutP : heightB P.cells k = 1) (hcutQ : heightB Q.cells k = 1)
    (upper : ∀ i j : Fin (k + 1), 0 < (i : ℕ) → i ≤ j →
      prefixBoard (Nat.le_of_lt hp)
          (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) i j =
        prefixBoard (Nat.le_of_lt hq)
          (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) i j) :
    ∀ a, a ≤ k → wordX P.cells a = wordX Q.cells a ∧
      wordY P.cells a = wordY Q.cells a := by
  classical
  let LP := prefixBoard (Nat.le_of_lt hp) (Prof.properPaddedInverse P)
  let LQ := prefixBoard (Nat.le_of_lt hq) (Prof.properPaddedInverse Q)
  let A := projOp k LP jtSeries
  let B := projOp k LQ jtSeries
  have hLP := proper_inverse_prefix P hp hcutP
  have hLQ := proper_inverse_prefix Q hq hcutQ
  have hzP : (0 : Fin (k + 1)) ∉
      prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properCol P)) := by
    intro hz
    have hh := (Finset.mem_filter.mp hz).2
    have he : prefixSeat (Nat.le_of_lt hp) 0 = 0 := Fin.ext rfl
    rw [he] at hh
    exact Prof.properPadded_zero_notMem P hh
  have hzQ : (0 : Fin (k + 1)) ∉
      prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properCol Q)) := by
    intro hz
    have hh := (Finset.mem_filter.mp hz).2
    have he : prefixSeat (Nat.le_of_lt hq) 0 = 0 := Fin.ext rfl
    rw [he] at hh
    exact Prof.properPadded_zero_notMem Q hh
  have hzeroP : ∀ j, A 0 j = 0 :=
    padded_projection_row_zero LP jtSeries _ _ hLP hzP constantCoeff_jtSeries
  have hzeroQ : ∀ j, B 0 j = 0 :=
    padded_projection_row_zero LQ jtSeries _ _ hLQ hzQ constantCoeff_jtSeries
  have hu : ∀ i j : Fin (k + 1), i ≤ j → A i j = B i j := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      rw [hzeroP, hzeroQ]
    · have hip : 0 < (i : ℕ) := by
        have hn : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        omega
      have he := upper i j hip hij
      rw [proper_projection_prefix P hp hcutP, proper_projection_prefix Q hq hcutQ] at he
      exact he
  have hu' : ∀ i j : Fin (k + 1), i ≤ j → (1 - A) i j = (1 - B) i j := by
    intro i j hij
    simp only [Matrix.sub_apply, hu i j hij]
  intro a ha
  by_cases ha0 : a = 0
  · subst a
    simp [wordX_zero, wordY_zero]
  · let i : Fin (k + 1) := ⟨a, by omega⟩
    have hflagP := padded_projection_flag_tests hLP hzP constantCoeff_jtSeries i
    have hflagQ := padded_projection_flag_tests hLQ hzQ constantCoeff_jtSeries i
    have hf := flags_eq_of_upper_eq A B hu i
    have hf' := flags_eq_of_upper_eq (1 - A) (1 - B) hu' i
    have hC : i ∈ prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properCol P)) ↔
        i ∈ prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properCol Q)) :=
      hflagP.1.symm.trans (hf.trans hflagQ.1)
    have hI : i ∉ prefixSelection (Nat.le_of_lt hp) (Finset.univ.image (Prof.properRow P)) ↔
        i ∉ prefixSelection (Nat.le_of_lt hq) (Finset.univ.image (Prof.properRow Q)) :=
      hflagP.2.symm.trans (hf'.trans hflagQ.2)
    have hnotP : prefixSeat (Nat.le_of_lt hp) i ≠ Fin.last (Prof.span P) := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_last] at hv
      change a = Prof.span P at hv
      omega
    have hnotQ : prefixSeat (Nat.le_of_lt hq) i ≠ Fin.last (Prof.span Q) := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_last] at hv
      change a = Prof.span Q at hv
      omega
    have hzeroP' : prefixSeat (Nat.le_of_lt hp) i ≠ 0 := by
      intro he
      have hv := congrArg (fun z : Fin (Prof.span P + 1) => z.val) he
      change a = 0 at hv
      exact ha0 hv
    have hzeroQ' : prefixSeat (Nat.le_of_lt hq) i ≠ 0 := by
      intro he
      have hv := congrArg (fun z : Fin (Prof.span Q + 1) => z.val) he
      change a = 0 at hv
      exact ha0 hv
    have hcol : (wordY P.cells a = 1) ↔ (wordY Q.cells a = 1) := by
      simp only [prefixSelection, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_properCol_iff] at hC
      change (wordY P.cells a = 1 ∧ prefixSeat (Nat.le_of_lt hp) i ≠ 0 ↔
        wordY Q.cells a = 1 ∧ prefixSeat (Nat.le_of_lt hq) i ≠ 0) at hC
      constructor
      · intro hp'
        exact (hC.mp ⟨hp', hzeroP'⟩).1
      · intro hq'
        exact (hC.mpr ⟨hq', hzeroQ'⟩).1
    have hrow : (wordX P.cells a ≠ 1) ↔ (wordX Q.cells a ≠ 1) := by
      simp only [prefixSelection, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_properRow_iff] at hI
      change (¬ (wordX P.cells a = 1 ∧
        prefixSeat (Nat.le_of_lt hp) i ≠ Fin.last (Prof.span P)) ↔
        ¬ (wordX Q.cells a = 1 ∧
        prefixSeat (Nat.le_of_lt hq) i ≠ Fin.last (Prof.span Q))) at hI
      constructor
      · intro hp' hq'
        have hh := hI.mp (fun h => hp' h.1)
        exact hh ⟨hq', hnotQ⟩
      · intro hq' hp'
        have hh := hI.mpr (fun h => hq' h.1)
        exact hh ⟨hp', hnotP⟩
    have hspanP : a ≤ span P.cells := by
      have hs : span P.cells = Prof.span P := by
        simpa [Prof.span] using congrArg Int.toNat P.span_cells
      omega
    have hspanQ : a ≤ span Q.cells := by
      have hs : span Q.cells = Prof.span Q := by
        simpa [Prof.span] using congrArg Int.toNat Q.span_cells
      omega
    obtain ⟨hxP, hyP⟩ := (closedWord_wordX_wordY P.isConnectedSkew_cells).binary_le hspanP
    obtain ⟨hxQ, hyQ⟩ := (closedWord_wordX_wordY Q.isConnectedSkew_cells).binary_le hspanQ
    rcases hxP with hxP | hxP <;> rcases hxQ with hxQ | hxQ <;>
      rcases hyP with hyP | hyP <;> rcases hyQ with hyQ | hyQ <;> simp_all

/-- Cropped projections commute with transport of the full board size. -/
private theorem projection_prefix_transport {m m' k : ℕ} (h : m' = m)
    (L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField)
    (hk : k < m) (hk' : k < m') :
    prefixBoard (Nat.le_of_lt hk) (projOp m (h ▸ L) jtSeries) =
      prefixBoard (Nat.le_of_lt hk') (projOp m' L jtSeries) := by
  subst m'
  rfl

/-- The antidiagonal-transposed inverse has the actual rotated profile's
projection prefix. -/
theorem turned_projection_prefix {n k : ℕ} (P : Profile n)
    (hk : k < Prof.span P) (hkr : k < Prof.span P.rotate) :
    prefixBoard (Nat.le_of_lt hk)
      (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) =
    prefixBoard (Nat.le_of_lt hkr)
      (projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries) := by
  rw [← proper_padded_inverse_rotate P]
  exact projection_prefix_transport (operator_span_rotate P) _ hk hkr

/-- For Schur-equal profiles, agreement in one actual positive upper window
implies the same agreement for their rotated profiles. -/
theorem schur_equal_opposite_upper {n n' k : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur)
    (hp : k < Prof.span P) (hq : k < Prof.span Q)
    (hpr : k < Prof.span P.rotate) (hqr : k < Prof.span Q.rotate)
    (upper : ∀ i j : Fin (k + 1), 0 < (i : ℕ) → i ≤ j →
      prefixBoard (Nat.le_of_lt hp)
          (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) i j =
        prefixBoard (Nat.le_of_lt hq)
          (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) i j) :
    ∀ i j : Fin (k + 1), 0 < (i : ℕ) → i ≤ j →
      prefixBoard (Nat.le_of_lt hpr)
          (projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries) i j =
        prefixBoard (Nat.le_of_lt hqr)
          (projOp (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries) i j := by
  let e : Prof.span Q = Prof.span P := (operator_span_eq_of_schur_eq P Q hs).symm
  let er : Prof.span Q.rotate = Prof.span P := (operator_span_rotate Q).trans e
  have hQ := projection_prefix_transport e (Prof.properPaddedInverse Q) hp hq
  have hQr := projection_prefix_transport er (Prof.properPaddedInverse Q.rotate) hp hqr
  have hPr := turned_projection_prefix P hp hpr
  have hpair := (schur_eq_actual_paired_proper P Q hs).2
  rw [proper_padded_inverse_rotate P] at hpair
  intro i j hi hij
  have hforward := upper i j hi hij
  rw [← hQ] at hforward
  rw [← hPr, ← hQr]
  have hsum := congrArg
    (fun A : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField =>
      A (prefixSeat (Nat.le_of_lt hp) i) (prefixSeat (Nat.le_of_lt hp) j)) hpair
  simp only [Matrix.add_apply] at hsum
  change (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (prefixSeat (Nat.le_of_lt hp) i) (prefixSeat (Nat.le_of_lt hp) j) =
    (projOp (Prof.span P) (e ▸ Prof.properPaddedInverse Q) jtSeries)
      (prefixSeat (Nat.le_of_lt hp) i) (prefixSeat (Nat.le_of_lt hp) j) at hforward
  change (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
      (prefixSeat (Nat.le_of_lt hp) i) (prefixSeat (Nat.le_of_lt hp) j) =
    (projOp (Prof.span P) (er ▸ Prof.properPaddedInverse Q.rotate) jtSeries)
      (prefixSeat (Nat.le_of_lt hp) i) (prefixSeat (Nat.le_of_lt hp) j)
  linear_combination hsum - hforward

/-- The turned normalized profile has the turned diagram's boundary words. -/
theorem diagram_profile_turned_words (B : Diagram) (hB : IsConnectedSkew B) (j : ℕ) :
    wordX (cellProfile B).2.rotate.cells j = wordX (rotate B) j ∧
      wordY (cellProfile B).2.rotate.cells j = wordY (rotate B) j := by
  have he := congrArg (fun q => q.2.cells) (cellProfile_rotate hB)
  have hw := diagram_profile_words (rotate B) (isConnectedSkew_rotate hB) j
  rw [he] at hw
  exact hw

/-- A connected diagram and its normalized profile have the same boundary height. -/
theorem diagram_profile_height (B : Diagram) (hB : IsConnectedSkew B) (j : ℕ) :
    heightB (cellProfile B).2.cells j = heightB B j :=
  height_eq_of_initial_words (fun t _ => diagram_profile_words B hB t)

/-- For Schur-equal connected chart parents, one common positive upper window
determines their two inner diagrams up to translation. -/
theorem chart_inner_translate_of_positive_upper {B C : Diagram} {χ ψ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hC : IsConnectedSkew C)
    (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hχB : χ.IsChartOf B) (hψC : ψ.IsChartOf C)
    (hχp : χ.period = p) (hψp : ψ.period = p)
    (hSchur : cellSchur B = cellSchur C)
    (upper : ∀ i j : Fin (p - 1 + 1), 0 < (i : ℕ) → i ≤ j →
      diagramProjectionPrefix B (p - 1) (chart_window_bounds hB hχ hχB hχp).1 i j =
        diagramProjectionPrefix C (p - 1) (chart_window_bounds hC hψ hψC hψp).1 i j) :
    ∃ v, ψ.ω.E = translate v χ.ω.E := by
  let P := (cellProfile B).2
  let Q := (cellProfile C).2
  have hs : P.schur = Q.schur := by
    change (cellProfile B).2.schur = (cellProfile C).2.schur
    rw [← cellSchur_of_isConnectedSkew hB, ← cellSchur_of_isConnectedSkew hC]
    exact hSchur
  have hp := (chart_window_bounds hB hχ hχB hχp).1
  have hq := (chart_window_bounds hC hψ hψC hψp).1
  have hpr : p - 1 < Prof.span P.rotate := by rw [operator_span_rotate]; exact hp
  have hqr : p - 1 < Prof.span Q.rotate := by rw [operator_span_rotate]; exact hq
  have hpCut : heightB P.cells (p - 1) = 1 := by
    rw [diagram_profile_height B hB]
    exact chart_first_window_cut hB hχ hχB hχp
  have hqCut : heightB Q.cells (p - 1) = 1 := by
    rw [diagram_profile_height C hC]
    exact chart_first_window_cut hC hψ hψC hψp
  have hpRCut : heightB P.rotate.cells (p - 1) = 1 := by
    have he : heightB P.rotate.cells (p - 1) = heightB (rotate B) (p - 1) :=
      height_eq_of_initial_words (fun j _ => diagram_profile_turned_words B hB j)
    rw [he]
    exact chart_first_window_cut (isConnectedSkew_rotate hB) hχ.rotate
      (TwoRoots.chart_rotate hχ hχB) (chart_turn_period hχp)
  have hqRCut : heightB Q.rotate.cells (p - 1) = 1 := by
    have he : heightB Q.rotate.cells (p - 1) = heightB (rotate C) (p - 1) :=
      height_eq_of_initial_words (fun j _ => diagram_profile_turned_words C hC j)
    rw [he]
    exact chart_first_window_cut (isConnectedSkew_rotate hC) hψ.rotate
      (TwoRoots.chart_rotate hψ hψC) (chart_turn_period hψp)
  have hu : ∀ i j : Fin (p - 1 + 1), 0 < (i : ℕ) → i ≤ j →
      prefixBoard (Nat.le_of_lt hp) (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
          i j =
        prefixBoard (Nat.le_of_lt hq) (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)
          i j := upper
  have hur := schur_equal_opposite_upper P Q hs hp hq hpr hqr hu
  have hfirstP := proper_words_of_positive_upper P Q hp hq hpCut hqCut hu
  have hturnP := proper_words_of_positive_upper P.rotate Q.rotate hpr hqr hpRCut hqRCut hur
  have hfirst : ∀ j, j < p → wordX B j = wordX C j ∧ wordY B j = wordY C j := by
    intro j hj
    have hp2 : 2 ≤ p := (chart_numerics hχp.symm hχ).2.1
    have hh := hfirstP j (by omega)
    have hB' := diagram_profile_words B hB j
    have hC' := diagram_profile_words C hC j
    exact ⟨hB'.1.symm.trans (hh.1.trans hC'.1), hB'.2.symm.trans (hh.2.trans hC'.2)⟩
  have hturned : ∀ j, j < p →
      wordX (rotate B) j = wordX (rotate C) j ∧
        wordY (rotate B) j = wordY (rotate C) j := by
    intro j hj
    have hp2 : 2 ≤ p := (chart_numerics hχp.symm hχ).2.1
    have hh := hturnP j (by omega)
    have hB' := diagram_profile_turned_words B hB j
    have hC' := diagram_profile_turned_words C hC j
    exact ⟨hB'.1.symm.trans (hh.1.trans hC'.1), hB'.2.symm.trans (hh.2.trans hC'.2)⟩
  have hspan : span B = span C := by
    exact span_eq_of_cellSchur_eq hB hC hSchur
  obtain ⟨_, hp2, hM, hw, _, _, _, _⟩ := chart_numerics hχp.symm hχ
  obtain ⟨_, _, hL, _, _, _, _, _⟩ := chart_numerics hψp.symm hψ
  have hBN := (chart_numerics_of_isChartOf hχp.symm hχ hχB).1
  have hCN := (chart_numerics_of_isChartOf hψp.symm hψ hψC).1
  have hwEq : ψ.ω.width = χ.ω.width := by
    rw [(chart_numerics_of_isChartOf hψp.symm hψ hψC).2.1,
      (chart_numerics_of_isChartOf hχp.symm hχ hχB).2.1, hspan]
  apply chart_inners_translate_of_windows hB hC hχ hψ hχB hψC hχp hψp rfl hwEq
    hp2 hM hL hw hBN
  · simpa only [hwEq] using hCN
  · exact hfirst
  · exact hturned

private theorem profile_prefix_congr {s t : Σ n, Profile n} (h : s = t) (k : ℕ)
    (hs : k < Prof.span s.2) (ht : k < Prof.span t.2) :
    prefixBoard (Nat.le_of_lt hs)
      (projOp (Prof.span s.2) (Prof.properPaddedInverse s.2) jtSeries) =
    prefixBoard (Nat.le_of_lt ht)
      (projOp (Prof.span t.2) (Prof.properPaddedInverse t.2) jtSeries) := by
  subst t
  rfl

private theorem diagram_prefix_congr {B C : Diagram} (h : B = C) (k : ℕ)
    (hB : k < Prof.span (cellProfile B).2) (hC : k < Prof.span (cellProfile C).2) :
    diagramProjectionPrefix B k hB = diagramProjectionPrefix C k hC := by
  subst C
  rfl

/-- The actual projection prefix is invariant under translating the diagram. -/
theorem diagram_projection_prefix_translate {B : Diagram} (hB : IsConnectedSkew B)
    (t : ℤ × ℤ) (k : ℕ) (h1 : k < Prof.span (cellProfile B).2)
    (h2 : k < Prof.span (cellProfile (translate t B)).2) :
    diagramProjectionPrefix (translate t B) k h2 = diagramProjectionPrefix B k h1 := by
  exact profile_prefix_congr (cellProfile_translate hB t) k h2 h1

/-- Translated inners have identical first projection windows, hence so do
their chart parents. -/
theorem chart_positive_upper_of_inner_translate {B C : Diagram} {χ ψ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hC : IsConnectedSkew C)
    (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hχB : χ.IsChartOf B) (hψC : ψ.IsChartOf C)
    (hχp : χ.period = p) (hψp : ψ.period = p)
    (same : ∃ v, ψ.ω.E = translate v χ.ω.E) :
    ∀ i j : Fin (p - 1 + 1), 0 < (i : ℕ) → i ≤ j →
      diagramProjectionPrefix B (p - 1) (chart_window_bounds hB hχ hχB hχp).1 i j =
        diagramProjectionPrefix C (p - 1) (chart_window_bounds hC hψ hψC hψp).1 i j := by
  obtain ⟨v, hv⟩ := same
  have hInner :
      diagramProjectionPrefix χ.ω.E (p - 1) (chart_window_bounds hB hχ hχB hχp).2 =
        diagramProjectionPrefix ψ.ω.E (p - 1) (chart_window_bounds hC hψ hψC hψp).2 := by
    have h := diagram_projection_prefix_translate hχ.2.2.2.1.1 v (p - 1)
      (chart_window_bounds hB hχ hχB hχp).2
      (by rw [← hv]; exact (chart_window_bounds hC hψ hψC hψp).2)
    exact h.symm.trans (diagram_prefix_congr hv.symm (p - 1)
      (by rw [← hv]; exact (chart_window_bounds hC hψ hψC hψp).2)
      (chart_window_bounds hC hψ hψC hψp).2)
  have hP := chart_projection_first_window hB hχ hχB hχp
  have hQ := chart_projection_first_window hC hψ hψC hψp
  have he := hP.trans (hInner.trans hQ.symm)
  intro i j _ _
  exact congrFun (congrFun he i) j

/-- The window test for proper charts: one positive upper triangle agrees
if and only if the literal inners agree up to translation in that orientation. -/
theorem chart_windows_test {B C : Diagram} {χ ψ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hC : IsConnectedSkew C)
    (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hχB : χ.IsChartOf B) (hψC : ψ.IsChartOf C)
    (hχp : χ.period = p) (hψp : ψ.period = p)
    (hSchur : cellSchur B = cellSchur C) :
    (∀ i j : Fin (p - 1 + 1), 0 < (i : ℕ) → i ≤ j →
      diagramProjectionPrefix B (p - 1) (chart_window_bounds hB hχ hχB hχp).1 i j =
        diagramProjectionPrefix C (p - 1) (chart_window_bounds hC hψ hψC hψp).1 i j) ↔
      ∃ v, ψ.ω.E = translate v χ.ω.E := by
  constructor
  · exact chart_inner_translate_of_positive_upper hB hC hχ hψ hχB hψC hχp hψp hSchur
  · exact chart_positive_upper_of_inner_translate hB hC hχ hψ hχB hψC hχp hψp

end SkewRestorationTensor
