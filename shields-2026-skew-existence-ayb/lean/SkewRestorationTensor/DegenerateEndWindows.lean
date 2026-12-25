/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DegenerateEndWindows.lean (cited tensor)
import SkewRestorationTensor.EndWindowDetection

/-!
# End windows for one-cell factors

The one-cell cases of the end-window test, using legal connected charts without
requiring both factors to be proper.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
open scoped Matrix

/-- The span and narrowness formulas of a legal connected chart, without
assuming either factor has at least two cells. -/
theorem legal_chart_numerics {B : Diagram} {χ : Chart} {p : ℕ}
    (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = p) :
    0 < p ∧ χ.ω.width < p ∧ 0 < span χ.D ∧
      span χ.ω.E = p + χ.ω.width ∧
      span B = span χ.D * p + χ.ω.width := by
  have hp : 0 < p := by
    have hn := hω.2.2.1.2
    have heper : χ.ω.period = (p : ℤ) := hper
    omega
  have hw : χ.ω.width < p := by
    have hn := hω.2.2.1.2
    have heper : χ.ω.period = (p : ℤ) := hper
    exact_mod_cast (show (χ.ω.width : ℤ) < (p : ℤ) by omega)
  have hd := SkewRestorationClock.Words.span_pos hD
  have hE : span χ.ω.E = p + χ.ω.width := by
    have h := hω.1.span_eq
    change χ.ω.period = (p : ℤ) at hper
    rw [hper] at h
    exact_mod_cast h
  have hN : span B = span χ.D * p + χ.ω.width := by
    obtain ⟨t, ht⟩ := hch
    change B = translate t (χ.ω.compose χ.D) at ht
    have h := MarkedInner.span_compose hD hω
    change χ.ω.period = (p : ℤ) at hper
    rw [hper] at h
    have hspan : span B = span (χ.ω.compose χ.D) := by
      simpa only [SkewGluing.span_translate] using congrArg span ht
    rw [hspan]
    exact_mod_cast h
  exact ⟨hp, hw, hd, hE, hN⟩

/-- A connected legal chart parent and its inner have valid first-window boards. -/
theorem legal_chart_window_bounds {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = p) :
    p - 1 < Prof.span (cellProfile B).2 ∧
      p - 1 < Prof.span (cellProfile χ.ω.E).2 := by
  obtain ⟨hp, _, hd, hE, hN⟩ := legal_chart_numerics hD hω hch hper
  have hm := Nat.mul_le_mul_right p hd
  rw [diagram_profile_operator_span B hB, diagram_profile_operator_span χ.ω.E hω.1.1, hN, hE]
  omega

/-- A singleton outer gives a translate of the marked inner. -/
theorem singleton_outer_parent_translate {B : Diagram} {χ : Chart}
    (hch : χ.IsChartOf B) (hD : χ.D.card = 1) :
    ∃ t, B = translate t χ.ω.E := by
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hD
  obtain ⟨u, hu⟩ := hch
  refine ⟨u + χ.ω.origin {d} d, ?_⟩
  rw [hu]
  change translate u (χ.ω.compose χ.D) = _
  rw [hd, MarkedInner.compose_singleton', translate_translate]

/-- An inner singleton has pitch one and width zero. -/
theorem legal_singleton_inner_pitch {χ : Chart} {p : ℕ}
    (hω : χ.ω.IsLegal) (hper : χ.period = p) (hone : χ.ω.E.card = 1) :
    p = 1 ∧ χ.ω.width = 0 := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hone
  have he : span χ.ω.E = 1 := by rw [hc]; simp [span, contents]
  have h := hω.1.span_eq
  change χ.ω.period = (p : ℤ) at hper
  rw [hper, he] at h
  have hw := hω.2.2.1.2
  rw [hper] at hw
  omega

/-- The cut before the pitch is present for every legal connected chart,
including a one-cell outer or inner. -/
theorem legal_chart_first_cut {B : Diagram} {χ : Chart} {p : ℕ}
    (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = p) : heightB B (p - 1) = 1 := by
  obtain ⟨hp, _, hd, _, hN⟩ := legal_chart_numerics hD hω hch hper
  by_cases hp1 : p = 1
  · subst p
    simp [heightB, wordHeight_zero, wordY_zero, wordX_zero]
  · have hp2 : 2 ≤ p := by omega
    have hcomp : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
    have hperiod : χ.ω.period = (p : ℤ) := hper
    have hpriv := (hω.hwd_compose_private (show 2 ≤ χ.ω.period by omega)
      hD (j := 0) (by omega) (by exact_mod_cast hd)).2
    simp only [zero_mul, zero_add, hperiod] at hpriv
    have hparent : p - 1 ≤ span (χ.ω.compose χ.D) := by
      obtain ⟨v, hv⟩ := hch
      change B = translate v (χ.ω.compose χ.D) at hv
      have hs : span B = span (χ.ω.compose χ.D) := by
        simpa only [SkewGluing.span_translate] using congrArg span hv
      have hm := Nat.mul_le_mul_right p hd
      omega
    have hd0 : hwd χ.D 0 = 1 := by
      have hh := hwd_eq_heightB hD (k := 0) (by omega)
      simpa [heightB, wordHeight_zero, wordY_zero, wordX_zero] using hh
    have hcast : (((p - 1 : ℕ) : ℤ)) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      simp
    have hpriv' : hwd (χ.ω.compose χ.D) ((p - 1 : ℕ) : ℤ) = hwd χ.D 0 := by
      simpa only [hcast] using hpriv
    rw [hwd_eq_heightB hcomp hparent, hd0] at hpriv'
    obtain ⟨v, hv⟩ := hch
    change B = translate v (χ.ω.compose χ.D) at hv
    rw [hv, heightB_translate hcomp v hparent]
    exact hpriv'

/-- Every legal connected chart has the inner's first pitch window, including
singleton factors. -/
theorem legal_chart_first_words {B : Diagram} {χ : Chart} {p : ℕ}
    (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = p)
    (k : ℕ) (hk : k < p) :
    wordX χ.ω.E k = wordX B k ∧ wordY χ.ω.E k = wordY B k := by
  obtain ⟨hp, _, hd, hE, hN⟩ := legal_chart_numerics hD hω hch hper
  have hm := Nat.mul_le_mul_right p hd
  have hcomp := hω.isConnectedSkew_compose hD
  obtain ⟨u, hu⟩ := hch
  change B = translate u (χ.ω.compose χ.D) at hu
  have hspanC : span (χ.ω.compose χ.D) = span B := by
    simpa only [SkewGluing.span_translate] using (congrArg span hu).symm
  have hBwords : wordX B k = wordX (χ.ω.compose χ.D) k ∧
      wordY B k = wordY (χ.ω.compose χ.D) k := by
    constructor
    · calc
        wordX B k = wordX (translate u (χ.ω.compose χ.D)) k := congrArg (fun A => wordX A k) hu
        _ = _ := SkewRestorationClock.Operators.wordX_translate u hcomp k
    · calc
        wordY B k = wordY (translate u (χ.ω.compose χ.D)) k := congrArg (fun A => wordY A k) hu
        _ = _ := SkewRestorationClock.Operators.wordY_translate u hcomp k
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [wordX_zero, wordY_zero]
  · have hperω : χ.ω.period = (p : ℤ) := hper
    have hw := words_compose_first hω hD (k := (k : ℤ)) (by exact_mod_cast hk0)
      (by rw [hperω]; omega)
    rw [hBwords.1, hBwords.2]
    rw [wordX_internal hk0 (by omega), wordY_internal hk0 (by omega),
      wordX_internal hk0 (by omega), wordY_internal hk0 (by omega)]
    exact ⟨hw.2.symm, hw.1.symm⟩

/-- The actual first projection window agrees with the inner window for every
legal chart, without properness assumptions. -/
theorem legal_chart_projection_first_window {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = p) :
    diagramProjectionPrefix B (p - 1) (legal_chart_window_bounds hB hD hω hch hper).1 =
      diagramProjectionPrefix χ.ω.E (p - 1) (legal_chart_window_bounds hB hD hω hch hper).2 := by
  have hp := (legal_chart_numerics hD hω hch hper).1
  have hword : ∀ j ≤ p - 1, wordX B j = wordX χ.ω.E j ∧
      wordY B j = wordY χ.ω.E j := by
    intro j hj
    have hh := legal_chart_first_words hD hω hch hper j (by omega)
    exact ⟨hh.1.symm, hh.2.symm⟩
  have hcutB := legal_chart_first_cut hD hω hch hper
  have hcutE : heightB χ.ω.E (p - 1) = 1 := by
    rw [← height_eq_of_initial_words hword]
    exact hcutB
  exact diagram_projection_prefix_eq_of_words hB hω.1.1
    (legal_chart_window_bounds hB hD hω hch hper).1
    (legal_chart_window_bounds hB hD hω hch hper).2 hcutB hcutE hword

/-- Rotation transports any legal connected chart, including singleton factors. -/
theorem legal_chart_rotate {B : Diagram} {χ : Chart}
    (hD : IsConnectedSkew χ.D) (hch : χ.IsChartOf B) :
    χ.rotate.IsChartOf (rotate B) := by
  obtain ⟨t, ht⟩ := hch
  refine ⟨-t, ?_⟩
  rw [ht, rotate_translate_eq]
  change translate (-t) (rotate (χ.ω.compose χ.D)) =
    translate (-t) (χ.ω.rotate.compose (rotate χ.D))
  rw [MarkedInner.rotate_compose hD.2.1]

/-- The opposite-reading projection window also agrees for every legal chart. -/
theorem legal_chart_projection_turned_window {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = p) :
    let hBr := isConnectedSkew_rotate hB
    let hDr := isConnectedSkew_rotate hD
    let hωr := MarkedInner.isLegal_rotate hω
    let hchr := legal_chart_rotate hD hch
    let hperr := chart_turn_period hper
    diagramProjectionPrefix (rotate B) (p - 1)
        (legal_chart_window_bounds hBr hDr hωr hchr hperr).1 =
      diagramProjectionPrefix (rotate χ.ω.E) (p - 1)
        (legal_chart_window_bounds hBr hDr hωr hchr hperr).2 := by
  exact legal_chart_projection_first_window (isConnectedSkew_rotate hB)
    (isConnectedSkew_rotate hD) (MarkedInner.isLegal_rotate hω)
    (legal_chart_rotate hD hch) (chart_turn_period hper)

/-- Matching one positive upper window of two Schur-equal legal chart parents
determines their literal inners, including singleton factors. -/
theorem legal_chart_inner_translate_of_upper {B C : Diagram} {χ ψ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hC : IsConnectedSkew C)
    (hDχ : IsConnectedSkew χ.D) (hωχ : χ.ω.IsLegal)
    (hDψ : IsConnectedSkew ψ.D) (hωψ : ψ.ω.IsLegal)
    (hχB : χ.IsChartOf B) (hψC : ψ.IsChartOf C)
    (hχp : χ.period = p) (hψp : ψ.period = p)
    (hSchur : cellSchur B = cellSchur C)
    (upper : ∀ i j : Fin (p - 1 + 1), 0 < (i : ℕ) → i ≤ j →
      diagramProjectionPrefix B (p - 1) (legal_chart_window_bounds hB hDχ hωχ hχB hχp).1 i j =
        diagramProjectionPrefix C (p - 1) (legal_chart_window_bounds hC hDψ hωψ hψC hψp).1 i j) :
    ∃ v, ψ.ω.E = translate v χ.ω.E := by
  let P := (cellProfile B).2
  let Q := (cellProfile C).2
  have hs : P.schur = Q.schur := by
    change (cellProfile B).2.schur = (cellProfile C).2.schur
    rw [← cellSchur_of_isConnectedSkew hB, ← cellSchur_of_isConnectedSkew hC]
    exact hSchur
  have hp := (legal_chart_window_bounds hB hDχ hωχ hχB hχp).1
  have hq := (legal_chart_window_bounds hC hDψ hωψ hψC hψp).1
  have hpr : p - 1 < Prof.span P.rotate := by rw [operator_span_rotate]; exact hp
  have hqr : p - 1 < Prof.span Q.rotate := by rw [operator_span_rotate]; exact hq
  have hpCut : heightB P.cells (p - 1) = 1 := by
    rw [diagram_profile_height B hB]
    exact legal_chart_first_cut hDχ hωχ hχB hχp
  have hqCut : heightB Q.cells (p - 1) = 1 := by
    rw [diagram_profile_height C hC]
    exact legal_chart_first_cut hDψ hωψ hψC hψp
  have hpRCut : heightB P.rotate.cells (p - 1) = 1 := by
    have he : heightB P.rotate.cells (p - 1) = heightB (rotate B) (p - 1) :=
      height_eq_of_initial_words (fun j _ => diagram_profile_turned_words B hB j)
    rw [he]
    exact legal_chart_first_cut (isConnectedSkew_rotate hDχ) (MarkedInner.isLegal_rotate hωχ)
      (legal_chart_rotate hDχ hχB) (chart_turn_period hχp)
  have hqRCut : heightB Q.rotate.cells (p - 1) = 1 := by
    have he : heightB Q.rotate.cells (p - 1) = heightB (rotate C) (p - 1) :=
      height_eq_of_initial_words (fun j _ => diagram_profile_turned_words C hC j)
    rw [he]
    exact legal_chart_first_cut (isConnectedSkew_rotate hDψ) (MarkedInner.isLegal_rotate hωψ)
      (legal_chart_rotate hDψ hψC) (chart_turn_period hψp)
  have hu : ∀ i j : Fin (p - 1 + 1), 0 < (i : ℕ) → i ≤ j →
      prefixBoard (Nat.le_of_lt hp) (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
          i j =
        prefixBoard (Nat.le_of_lt hq) (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)
          i j := upper
  have hur := schur_equal_opposite_upper P Q hs hp hq hpr hqr hu
  have hfirstP := proper_words_of_positive_upper P Q hp hq hpCut hqCut hu
  have hturnP := proper_words_of_positive_upper P.rotate Q.rotate hpr hqr hpRCut hqRCut hur
  have hpos := (legal_chart_numerics hDχ hωχ hχB hχp).1
  have hfirst : ∀ j, j < p → wordX B j = wordX C j ∧ wordY B j = wordY C j := by
    intro j hj
    have hh := hfirstP j (by omega)
    have hB' := diagram_profile_words B hB j
    have hC' := diagram_profile_words C hC j
    exact ⟨hB'.1.symm.trans (hh.1.trans hC'.1), hB'.2.symm.trans (hh.2.trans hC'.2)⟩
  have hturned : ∀ j, j < p →
      wordX (rotate B) j = wordX (rotate C) j ∧
        wordY (rotate B) j = wordY (rotate C) j := by
    intro j hj
    have hh := hturnP j (by omega)
    have hB' := diagram_profile_turned_words B hB j
    have hC' := diagram_profile_turned_words C hC j
    exact ⟨hB'.1.symm.trans (hh.1.trans hC'.1), hB'.2.symm.trans (hh.2.trans hC'.2)⟩
  have hspan : span B = span C := span_eq_of_cellSchur_eq hB hC hSchur
  obtain ⟨_, hwχ, _, hEχ, hNχ⟩ := legal_chart_numerics hDχ hωχ hχB hχp
  obtain ⟨_, hwψ, _, hEψ, hNψ⟩ := legal_chart_numerics hDψ hωψ hψC hψp
  have hwidthχ : span B % p = χ.ω.width := by
    rw [hNχ]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hwχ]
  have hwidthψ : span C % p = ψ.ω.width := by
    rw [hNψ]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hwψ]
  have hwidth : χ.ω.width = ψ.ω.width := hwidthχ.symm.trans (hspan ▸ hwidthψ)
  have hspanE : span χ.ω.E = span ψ.ω.E := by rw [hEχ, hEψ, hwidth]
  have hshort : span χ.ω.E < 2 * p := by rw [hEχ]; omega
  apply translate_of_two_readings (g := p) hωχ.1.1 hωψ.1.1 hspanE hshort
  · intro j hj _
    have h1 := legal_chart_first_words hDχ hωχ hχB hχp j hj
    have h2 := legal_chart_first_words hDψ hωψ hψC hψp j hj
    have h3 := hfirst j hj
    exact ⟨h1.1.trans (h3.1.trans h2.1.symm), h1.2.trans (h3.2.trans h2.2.symm)⟩
  · intro j hj _
    have h1 := legal_chart_first_words (isConnectedSkew_rotate hDχ)
      (MarkedInner.isLegal_rotate hωχ) (legal_chart_rotate hDχ hχB) (chart_turn_period hχp) j hj
    have h2 := legal_chart_first_words (isConnectedSkew_rotate hDψ)
      (MarkedInner.isLegal_rotate hωψ) (legal_chart_rotate hDψ hψC) (chart_turn_period hψp) j hj
    have h3 := hturned j hj
    exact ⟨h1.1.trans (h3.1.trans h2.1.symm), h1.2.trans (h3.2.trans h2.2.symm)⟩

private theorem diagram_prefix_congr' {B C : Diagram} (h : B = C) (k : ℕ)
    (hB : k < Prof.span (cellProfile B).2) (hC : k < Prof.span (cellProfile C).2) :
    diagramProjectionPrefix B k hB = diagramProjectionPrefix C k hC := by
  subst C
  rfl

/-- Translated inners give the same first window for all legal connected charts. -/
theorem legal_chart_upper_of_inner_translate {B C : Diagram} {χ ψ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hC : IsConnectedSkew C)
    (hDχ : IsConnectedSkew χ.D) (hωχ : χ.ω.IsLegal)
    (hDψ : IsConnectedSkew ψ.D) (hωψ : ψ.ω.IsLegal)
    (hχB : χ.IsChartOf B) (hψC : ψ.IsChartOf C)
    (hχp : χ.period = p) (hψp : ψ.period = p)
    (same : ∃ v, ψ.ω.E = translate v χ.ω.E) :
    ∀ i j : Fin (p - 1 + 1), 0 < (i : ℕ) → i ≤ j →
      diagramProjectionPrefix B (p - 1) (legal_chart_window_bounds hB hDχ hωχ hχB hχp).1 i j =
        diagramProjectionPrefix C (p - 1) (legal_chart_window_bounds hC hDψ hωψ hψC hψp).1 i j := by
  obtain ⟨v, hv⟩ := same
  have hInner :
      diagramProjectionPrefix χ.ω.E (p - 1)
          (legal_chart_window_bounds hB hDχ hωχ hχB hχp).2 =
        diagramProjectionPrefix ψ.ω.E (p - 1)
          (legal_chart_window_bounds hC hDψ hωψ hψC hψp).2 := by
    have h := diagram_projection_prefix_translate hωχ.1.1 v (p - 1)
      (legal_chart_window_bounds hB hDχ hωχ hχB hχp).2
      (by rw [← hv]; exact (legal_chart_window_bounds hC hDψ hωψ hψC hψp).2)
    exact h.symm.trans (diagram_prefix_congr' hv.symm (p - 1)
      (by rw [← hv]; exact (legal_chart_window_bounds hC hDψ hωψ hψC hψp).2)
      (legal_chart_window_bounds hC hDψ hωψ hψC hψp).2)
  have hP := legal_chart_projection_first_window hB hDχ hωχ hχB hχp
  have hQ := legal_chart_projection_first_window hC hDψ hωψ hψC hψp
  have he := hP.trans (hInner.trans hQ.symm)
  intro i j _ _
  exact congrFun (congrFun he i) j

/-- The end-window test for all legal connected charts, including one-cell
inner and outer factors. -/
theorem legal_chart_windows_test {B C : Diagram} {χ ψ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hC : IsConnectedSkew C)
    (hDχ : IsConnectedSkew χ.D) (hωχ : χ.ω.IsLegal)
    (hDψ : IsConnectedSkew ψ.D) (hωψ : ψ.ω.IsLegal)
    (hχB : χ.IsChartOf B) (hψC : ψ.IsChartOf C)
    (hχp : χ.period = p) (hψp : ψ.period = p)
    (hSchur : cellSchur B = cellSchur C) :
    (∀ i j : Fin (p - 1 + 1), 0 < (i : ℕ) → i ≤ j →
      diagramProjectionPrefix B (p - 1) (legal_chart_window_bounds hB hDχ hωχ hχB hχp).1 i j =
        diagramProjectionPrefix C (p - 1) (legal_chart_window_bounds hC hDψ hωψ hψC hψp).1 i j) ↔
      ∃ v, ψ.ω.E = translate v χ.ω.E := by
  constructor
  · exact legal_chart_inner_translate_of_upper hB hC hDχ hωχ hDψ hωψ hχB hψC hχp hψp hSchur
  · exact legal_chart_upper_of_inner_translate hB hC hDχ hωχ hDψ hωψ hχB hψC hχp hψp

/-- Every legal inner at pitch one is a single cell. -/
theorem legal_pitch_one_inner_singleton {χ : Chart}
    (hω : χ.ω.IsLegal) (hper : χ.period = 1) : χ.ω.E.card = 1 := by
  have hspan : span χ.ω.E = 1 := by
    have hs := hω.1.span_eq
    have hn := hω.2.2.1.2
    have he : χ.ω.period = 1 := hper
    rw [he] at hs hn
    omega
  have hle := card_le_one_of_span_le_one hω.1.1 (by omega)
  have hpos := Finset.card_pos.mpr hω.1.1.2.1
  omega

/-- If one legal chart has a singleton inner, any legal chart at its pitch
has a translated singleton inner. -/
theorem legal_singleton_inner_translate {χ ψ : Chart} {p : ℕ}
    (hωχ : χ.ω.IsLegal) (hωψ : ψ.ω.IsLegal)
    (hχp : χ.period = p) (hψp : ψ.period = p) (hone : χ.ω.E.card = 1) :
    p = 1 ∧ ∃ v, ψ.ω.E = translate v χ.ω.E := by
  have hp := (legal_singleton_inner_pitch hωχ hχp hone).1
  have hψone : ψ.ω.E.card = 1 := legal_pitch_one_inner_singleton hωψ (by rw [hψp, hp]; norm_num)
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hone
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hψone
  refine ⟨hp, ⟨y - x, ?_⟩⟩
  rw [hx, hy]
  simp [SkewGluing.translate]

/-- Equal parent spans and equal pitches force the other outer to be a
singleton when one outer is a singleton. -/
theorem singleton_outer_forces_other {B C : Diagram} {χ ψ : Chart} {p : ℕ}
    (hDχ : IsConnectedSkew χ.D) (hωχ : χ.ω.IsLegal)
    (hDψ : IsConnectedSkew ψ.D) (hωψ : ψ.ω.IsLegal)
    (hχB : χ.IsChartOf B) (hψC : ψ.IsChartOf C)
    (hχp : χ.period = p) (hψp : ψ.period = p)
    (hspan : span B = span C) (hone : χ.D.card = 1) : ψ.D.card = 1 := by
  obtain ⟨hp, hwχ, _, _, hNχ⟩ := legal_chart_numerics hDχ hωχ hχB hχp
  obtain ⟨_, hwψ, _, _, hNψ⟩ := legal_chart_numerics hDψ hωψ hψC hψp
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hone
  have hDspan : span χ.D = 1 := by rw [hd]; simp [span, contents]
  have hwidthχ : span B % p = χ.ω.width := by
    rw [hNχ]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hwχ]
  have hwidthψ : span C % p = ψ.ω.width := by
    rw [hNψ]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hwψ]
  have hw : χ.ω.width = ψ.ω.width := hwidthχ.symm.trans (hspan ▸ hwidthψ)
  have he : span ψ.D = 1 := by
    rw [hDspan, one_mul, hw] at hNχ
    have heq : span ψ.D * p = 1 * p := by omega
    exact Nat.eq_of_mul_eq_mul_right hp heq
  obtain ⟨z, hz⟩ := MarkedInner.eq_singleton_of_span_one hDψ he
  rw [hz]
  simp

/-- At pitch one there are no positive rows in the first-window triangle. -/
theorem pitch_one_positive_window_empty (i : Fin (1 - 1 + 1)) : ¬ 0 < (i : ℕ) := by
  have hi := i.isLt
  omega

end SkewRestorationTensor
