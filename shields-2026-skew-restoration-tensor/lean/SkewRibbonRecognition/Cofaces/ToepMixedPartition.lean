-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedPartition.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedPartition.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedPartition.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpChartMixedSupp
import SkewRibbonRecognition.Cofaces.AmpCoeff2
import SkewRibbonRecognition.Cofaces.MixedZCoframes

/-!
# The numerator coordinates of the mixed amplified chart fill the non-rows of `Z`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` (mixed dense chart):
at a case-(d) finer, a position `e ≤ 2r + v` is a row of `Z` exactly when no numerator coordinate
of the amplified chart sits there, the numerator coordinates being the low and outside non-rows of
`J` and the waves at `r + o`.

* `mixed_row_partition`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

theorem mixed_row_partition {e : ℤ} (h0 : 0 ≤ e) (h1 : e ≤ 2 * μ.period + μ.width) :
    e ∈ mixRows μ ↔
      ¬ ((e < (μ.width : ℤ) + 1 ∧ e ∉ betaX μ.E) ∨
        (((μ.width : ℤ) < e ∧ e < (span μ.E : ℤ)) ∧ e ∉ betaX μ.E) ∨
        (μ.period ≤ e ∧ e - μ.period ∈ availableRows μ.E μ.width)) := by
  classical
  have hE : IsConnectedSkew μ.E := hl.1.1
  have hZ : IsConnectedSkew (twoCopy μ) := hl.isConnectedSkew_compose row2_connected
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hspZ : (span (twoCopy μ) : ℤ) = 2 * μ.period + μ.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hhigh := fun x (a : 0 ≤ x) (b : x ≤ (μ.width : ℤ)) => mixed_Xw_high hl hc hph a b
  have hXN : Xw μ.E (span μ.E : ℤ) = 1 := Xw_span (span_pos hE)
  have hX := mem_betaX_iff_Xw hE
  have hr0 : Xw μ.E μ.period = 0 := by
    have := hhigh 0 le_rfl (by omega); rwa [add_zero, Xw_zero] at this
  rw [← betaX_twoCopy_d_eq hl hc hph, mem_betaX_iff_Xw hZ, hspZ,
    Xw_twoCopy_d hl hc hph h0 h1]
  unfold availableRows
  simp only [Finset.mem_filter, Finset.mem_Ioo, hX]
  have hb := fun x (a : 0 ≤ x) (b : x ≤ (span μ.E : ℤ)) => Xw_bit hE a b
  have hN1 : e = (span μ.E : ℤ) → Xw μ.E e = 1 := fun h => by rw [h]; exact hXN
  have hN2 : e - μ.period = (span μ.E : ℤ) → Xw μ.E (e - μ.period) = 1 := fun h => by
    rw [h]; exact hXN
  by_cases hA : e ≤ μ.period
  · rw [if_pos hA]
    by_cases hB : e ≤ (μ.width : ℤ)
    · have := hb e h0 (by omega)
      omega
    · have := hb e h0 (by omega)
      by_cases hC : e = μ.period
      · subst hC; omega
      · omega
  · rw [if_neg hA]
    have := hb (e - μ.period) (by omega) (by omega)
    by_cases hB : e - μ.period ≤ (μ.width : ℤ)
    · have h2 := hhigh (e - μ.period) (by omega) hB
      rw [show μ.period + (e - μ.period) = e by ring] at h2
      have := hb e h0 (by omega)
      omega
    · omega

section Coeff

variable {A : Type*} [CommRing A]

theorem coeff_ampPcm_spec2 (Pt Gt Rt : ℕ → A) (s : ℕ) (e : ℕ) :
    (ampPcm μ 2 (ampSpec μ 2 Pt Gt Rt) s).coeff e =
      (if e ∈ ampLowP μ then Pt e else 0) +
        (if (e : ℤ) ∈ availableRows μ.E μ.width then Pt e else 0) +
        (if μ.period.toNat ≤ e ∧ ((e - μ.period.toNat : ℕ) : ℤ) ∈
          availableRows μ.E μ.width then Pt e else 0) := by
  unfold ampPcm
  rw [coeff_sub, coeff_ampPc_spec2]
  have : (returnedShift 2 μ.period.toNat s (fun m => ampSpec μ 2 Pt Gt Rt (.inr (.inr (.inr m))))).coeff e
      = (if e = s + μ.period.toNat then Rt 1 else 0) +
        (if e = s + 2 * μ.period.toNat then Rt 2 else 0) := by
    rw [coeff_returned2]; rfl
  rw [this]
  ring


theorem mixed_numer_coeff {s t : ℕ} (hph' : μ.HasPhases (s : ℤ) (t : ℤ)) (Pt Gt Rt : ℕ → A)
    (hrows : ∀ x ∈ mixRows μ, Pt x.toNat = 0) {e : ℕ} (he : (e : ℤ) ≤ 2 * μ.period + μ.width) :
    (ampPcm μ 2 (ampSpec μ 2 Pt Gt Rt) s).coeff e = Pt e := by
  classical
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hpart := mixed_row_partition hl hc hph' (e := (e : ℤ)) (by positivity) he
  rw [coeff_ampPcm_spec2 (hl := hl) (hc := hc) (hph := hph')]
  have mLP : e ∈ ampLowP μ ↔ e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E := by
    simp only [ampLowP, Finset.mem_filter, Finset.mem_range]
  have mAR : ∀ y : ℤ, y ∈ availableRows μ.E μ.width ↔
      ((μ.width : ℤ) < y ∧ y < span μ.E) ∧ y ∉ betaX μ.E :=
    fun y => by simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo]
  have hwave : (μ.period.toNat ≤ e ∧ ((e - μ.period.toNat : ℕ) : ℤ) ∈ availableRows μ.E μ.width) ↔
      (μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width) := by
    have key : μ.period.toNat ≤ e → ((e - μ.period.toNat : ℕ) : ℤ) = (e : ℤ) - μ.period :=
      fun h => by push_cast [h]; omega
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by rwa [key h1] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by rwa [key (by omega)]⟩
  rw [if_congr mLP rfl rfl, if_congr hwave rfl rfl, if_congr (mAR _) rfl rfl]
  by_cases hin : (e : ℤ) ∈ mixRows μ
  · have hz : Pt e = 0 := by simpa using hrows (e : ℤ) hin
    have hn := hpart.mp hin
    rw [if_neg (fun h : e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E => hn (Or.inl ⟨by omega, h.2⟩)),
      if_neg (fun h : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∉ betaX μ.E =>
        hn (Or.inr (Or.inl h))),
      if_neg (fun h : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width =>
        hn (Or.inr (Or.inr h))), hz]
    simp
  · have hn' : (e : ℤ) < (μ.width : ℤ) + 1 ∧ (e : ℤ) ∉ betaX μ.E ∨
        ((μ.width : ℤ) < e ∧ (e : ℤ) < (span μ.E : ℤ)) ∧ (e : ℤ) ∉ betaX μ.E ∨
        (μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width) :=
      not_not.mp fun h => hin (hpart.mpr h)
    rcases hn' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos (⟨by omega, h2⟩ : e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E),
        if_neg (fun h : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∉ betaX μ.E =>
          by have := h.1.1; omega),
        if_neg (fun h : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width =>
          by have := ((mAR _).mp h.2).1.1; omega)]
      simp
    · rw [if_neg (fun h : e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E => by have := h1.1; omega),
        if_pos (⟨h1, h2⟩ : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∉ betaX μ.E),
        if_neg (fun h : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width =>
          by have := ((mAR _).mp h.2).1.1; have := h1.2; omega)]
      simp
    · have h2' := (mAR _).mp h2
      rw [if_neg (fun h : e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E => by have := h2'.1.1; omega),
        if_neg (fun h : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∉ betaX μ.E =>
          by have := h2'.1.1; omega),
        if_pos (⟨h1, h2⟩ : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width)]
      simp

set_option maxHeartbeats 2000000 in
theorem mixed_col_partition {e : ℤ} (h0 : 0 ≤ e) (h1 : e ≤ 2 * μ.period + μ.width) :
    e ∈ mixCols μ s t ↔
      ((e < (μ.width : ℤ) + 1 ∧ e ≠ t ∧ e ∈ betaY μ.E) ∨
        (((μ.width : ℤ) < e ∧ e < (span μ.E : ℤ)) ∧ e ∈ betaY μ.E) ∨
        (μ.period ≤ e ∧ e - μ.period ∈ availableCols μ.E μ.width) ∨
        e = μ.period + s ∨ e = 2 * μ.period + s) := by
  classical
  have hE : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hY1, hY2, hY3, hY4⟩ := mixed_slots hl hc hph
  have hhigh := fun x (a : 0 ≤ x) (b : x ≤ (μ.width : ℤ)) => mixed_Yw_high hl hc hph a b
  have hH : ∀ y, μ.period ≤ y → y ≤ μ.period + μ.width →
      ((y - μ.period = s ∨ y - μ.period = t) → Yw μ.E y = 0) ∧
      (¬ (y - μ.period = s ∨ y - μ.period = t) → Yw μ.E y = Yw μ.E (y - μ.period)) := by
    intro y hy1 hy2
    have := hhigh (y - μ.period) (by omega) (by omega)
    rw [show μ.period + (y - μ.period) = y by ring] at this
    constructor
    · intro h; rw [if_pos h] at this; exact this
    · intro h; rw [if_neg h] at this; exact this
  have hYN : Yw μ.E (span μ.E : ℤ) = 0 := Yw_span (span_pos hE)
  have hY0 : Yw μ.E 0 = 1 := Yw_zero _
  have hbit := fun x (a : 0 ≤ x) (b : x ≤ (span μ.E : ℤ)) => Yw_bit hE a b
  have hY := mem_betaY_iff_Yw hE
  rw [mem_mixCols hl hc hph]
  unfold availableCols
  simp only [Finset.mem_filter, Finset.mem_Ioo, hY, mem_mixCp, mem_ordCm]
  have hr0 : (t = 0 → Yw μ.E μ.period = 0) ∧ (t ≠ 0 → Yw μ.E μ.period = 1) := by
    have := hH μ.period le_rfl (by omega)
    rw [sub_self] at this
    obtain ⟨a, b⟩ := this
    constructor
    · intro h; exact a (Or.inr h.symm)
    · intro h
      have := b (by omega)
      rw [this, hY0]
  have hsE : e = s → Yw μ.E e = 1 := fun h => by rw [h]; exact hY1
  have htE : e = t → Yw μ.E e = 1 := fun h => by rw [h]; exact hY2
  have hsE1 : e - μ.period = s → Yw μ.E (e - μ.period) = 1 := fun h => by rw [h]; exact hY1
  have htE1 : e - μ.period = t → Yw μ.E (e - μ.period) = 1 := fun h => by rw [h]; exact hY2
  have hsE2 : e - 2 * μ.period = s → Yw μ.E (e - 2 * μ.period) = 1 := fun h => by
    rw [h]; exact hY1
  have htE2 : e - 2 * μ.period = t → Yw μ.E (e - 2 * μ.period) = 1 := fun h => by
    rw [h]; exact hY2
  have hb0 := hbit e (by omega)
  by_cases c1 : e ≤ (μ.width : ℤ)
  · have := hb0 (by omega)
    omega
  by_cases c2 : e < μ.period
  · have := hb0 (by omega)
    omega
  by_cases c3 : e = μ.period
  · subst c3
    have := hbit μ.period (by omega) (by omega)
    simp only [sub_self] at *
    omega
  by_cases c4 : e < μ.period + μ.width
  · have h4 := hH e (by omega) (by omega)
    have := hb0 (by omega)
    have := hbit (e - μ.period) (by omega) (by omega)
    omega
  by_cases c5 : e = μ.period + μ.width
  · have h4 := hH e (by omega) (by omega)
    have hN : Yw μ.E e = 0 := by rw [c5, ← hsp]; exact hYN
    have := hbit (e - μ.period) (by omega) (by omega)
    omega
  by_cases c6 : e < 2 * μ.period
  · have := hbit (e - μ.period) (by omega) (by omega)
    omega
  by_cases c7 : e = 2 * μ.period
  · have h7 := hH (e - μ.period) (by omega) (by omega)
    rw [show e - μ.period - μ.period = 0 by omega] at h7
    have := hbit (e - μ.period) (by omega) (by omega)
    have g := hr0
    have hz : Yw μ.E (e - 2 * μ.period) = 1 := by
      rw [show e - 2 * μ.period = 0 by omega]; exact hY0
    rw [show e - μ.period = μ.period by omega] at h7 this ⊢
    clear hhigh hH hbit hY
    omega
  · have h8 := hH (e - μ.period) (by omega) (by omega)
    rw [show e - μ.period - μ.period = e - 2 * μ.period by ring] at h8
    have := hbit (e - μ.period) (by omega) (by omega)
    have := hbit (e - 2 * μ.period) (by omega) (by omega)
    by_cases c8 : e - μ.period = μ.period + μ.width
    · have hN : Yw μ.E (e - μ.period) = 0 := by rw [c8, ← hsp]; exact hYN
      clear hhigh hH hbit hY
      omega
    · clear hhigh hH hbit hY
      omega

theorem coeff_ampGcm_spec2 (Pt Gt Rt : ℕ → A) (s t : ℕ) (e : ℕ) :
    (ampGcm μ 2 (ampSpec μ 2 Pt Gt Rt) s t).coeff e =
      (if e = t then 1 else 0) + (if e ∈ ampLowG μ t then Gt e else 0) +
        (if (e : ℤ) ∈ availableCols μ.E μ.width then Gt e else 0) +
        (if μ.period.toNat ≤ e ∧ ((e - μ.period.toNat : ℕ) : ℤ) ∈
          availableCols μ.E μ.width then Gt e else 0) -
        ((if e = s + μ.period.toNat then Rt 1 else 0) +
          (if e = s + 2 * μ.period.toNat then Rt 2 else 0)) := by
  unfold ampGcm
  rw [coeff_sub, coeff_ampGc_spec2]
  have : (returnedShift 2 μ.period.toNat s (fun m => ampSpec μ 2 Pt Gt Rt (.inr (.inr (.inr m))))).coeff e
      = (if e = s + μ.period.toNat then Rt 1 else 0) +
        (if e = s + 2 * μ.period.toNat then Rt 2 else 0) := by
    rw [coeff_returned2]; rfl
  rw [this]

set_option maxHeartbeats 2000000 in
theorem mixed_denom_coeff {s t : ℕ} (hph' : μ.HasPhases (s : ℤ) (t : ℤ)) (Pt Gt Rt : ℕ → A)
    (hsupp : ∀ y : ℕ, (y : ℤ) ∉ mixCols μ s t → Gt y = 0)
    (hR1 : Rt 1 = -Gt (s + μ.period.toNat)) (hR2 : Rt 2 = -Gt (s + 2 * μ.period.toNat))
    {e : ℕ} (he : (e : ℤ) ≤ 2 * μ.period + μ.width) :
    (ampGcm μ 2 (ampSpec μ 2 Pt Gt Rt) s t).coeff e = (if e = t then 1 else 0) + Gt e := by
  classical
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph'
  obtain ⟨hY1, hY2, hY3, hY4⟩ := mixed_slots hl hc hph'
  have hE : IsConnectedSkew μ.E := hl.1.1
  have hY := mem_betaY_iff_Yw hE
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hpart := mixed_col_partition hl hc hph' (e := (e : ℤ)) (by positivity) he
  have htm := t_notMem_mixCols hl hc hph'
  obtain ⟨hret1, hret2⟩ := mem_mixCols_returned hl hc hph'
  rw [coeff_ampGcm_spec2 (hl := hl) (hc := hc) (hph := hph'), hR1, hR2]
  have mLG : e ∈ ampLowG μ t ↔ e < μ.width + 1 ∧ e ≠ t ∧ (e : ℤ) ∈ betaY μ.E := by
    simp only [ampLowG, Finset.mem_filter, Finset.mem_range]
  have mAC : ∀ y : ℤ, y ∈ availableCols μ.E μ.width ↔
      ((μ.width : ℤ) < y ∧ y < span μ.E) ∧ y ∈ betaY μ.E :=
    fun y => by simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo]
  have hwave : (μ.period.toNat ≤ e ∧ ((e - μ.period.toNat : ℕ) : ℤ) ∈ availableCols μ.E μ.width) ↔
      (μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableCols μ.E μ.width) := by
    have key : μ.period.toNat ≤ e → ((e - μ.period.toNat : ℕ) : ℤ) = (e : ℤ) - μ.period :=
      fun h => by push_cast [h]; omega
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by rwa [key h1] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by rwa [key (by omega)]⟩
  have hs1 : ∀ k : ℕ, k = s + μ.period.toNat ↔ (k : ℤ) = μ.period + s := fun k => by omega
  have hs2 : ∀ k : ℕ, k = s + 2 * μ.period.toNat ↔ (k : ℤ) = 2 * μ.period + s := fun k => by omega
  rw [if_congr mLG rfl rfl, if_congr hwave rfl rfl, if_congr (mAC _) rfl rfl,
    if_congr (hs1 e) rfl rfl, if_congr (hs2 e) rfl rfl]
  by_cases hin : (e : ℤ) ∈ mixCols μ s t
  · have hnt : e ≠ t := fun h => by
      have h' : ((e : ℕ) : ℤ) = (t : ℤ) := by exact_mod_cast h
      exact htm (by rwa [h'] at hin)
    have hne : ¬ ((e : ℤ) = t) := by exact_mod_cast hnt
    rw [if_neg hnt]
    -- exclusivity facts
    have hY3' : (μ.period + s) ∉ betaY μ.E := fun h => by
      have := ((hY _).mp h).2.2; omega
    rcases hpart.mp hin with h | h | h | h | h
    · obtain ⟨h1, h2, h3⟩ := h
      rw [if_pos (⟨by omega, hnt, h3⟩ : e < μ.width + 1 ∧ e ≠ t ∧ (e : ℤ) ∈ betaY μ.E),
        if_neg (fun h' : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∈ betaY μ.E => by
          have := h'.1.1; omega),
        if_neg (fun h' : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableCols μ.E μ.width =>
          by have := h'.1; omega),
        if_neg (fun h' : (e : ℤ) = μ.period + s => by omega),
        if_neg (fun h' : (e : ℤ) = 2 * μ.period + s => by omega)]
      simp
    · obtain ⟨h1, h3⟩ := h
      rw [if_neg (fun h' : e < μ.width + 1 ∧ e ≠ t ∧ (e : ℤ) ∈ betaY μ.E => by
          have := h1.1; omega),
        if_pos (⟨h1, h3⟩ : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∈ betaY μ.E),
        if_neg (fun h' : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableCols μ.E μ.width =>
          by have := ((mAC _).mp h'.2).1.1; have := h1.2; omega),
        if_neg (fun h' : (e : ℤ) = μ.period + s => by
          rw [h'] at h3; exact hY3' h3),
        if_neg (fun h' : (e : ℤ) = 2 * μ.period + s => by omega)]
      simp
    · obtain ⟨h1, h2⟩ := h
      have h2' := (mAC _).mp h2
      rw [if_neg (fun h' : e < μ.width + 1 ∧ e ≠ t ∧ (e : ℤ) ∈ betaY μ.E => by
          have := h2'.1.1; omega),
        if_neg (fun h' : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∈ betaY μ.E => by
          have := h2'.1.1; have := h'.1.2; omega),
        if_pos (⟨h1, h2⟩ : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableCols μ.E μ.width),
        if_neg (fun h' : (e : ℤ) = μ.period + s => by omega),
        if_neg (fun h' : (e : ℤ) = 2 * μ.period + s => by
          have := h2'.2
          rw [show (e : ℤ) - μ.period = μ.period + s by omega] at this
          exact hY3' this)]
      simp
    · rw [if_neg (fun h' : e < μ.width + 1 ∧ e ≠ t ∧ (e : ℤ) ∈ betaY μ.E => by omega),
        if_neg (fun h' : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∈ betaY μ.E => by
          rw [h] at h'; exact hY3' h'.2),
        if_neg (fun h' : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableCols μ.E μ.width =>
          by have := ((mAC _).mp h'.2).1.1; omega),
        if_pos h, if_neg (fun h' : (e : ℤ) = 2 * μ.period + s => by omega)]
      have he' : e = s + μ.period.toNat := (hs1 e).mpr h
      rw [he']
      simp
    · rw [if_neg (fun h' : e < μ.width + 1 ∧ e ≠ t ∧ (e : ℤ) ∈ betaY μ.E => by omega),
        if_neg (fun h' : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∈ betaY μ.E => by
          have := h'.1.2; omega),
        if_neg (fun h' : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableCols μ.E μ.width =>
          by
            have := h'.2
            rw [show (e : ℤ) - μ.period = μ.period + s by omega] at this
            exact hY3' ((mAC _).mp this).2),
        if_neg (fun h' : (e : ℤ) = μ.period + s => by omega), if_pos h]
      have he' : e = s + 2 * μ.period.toNat := (hs2 e).mpr h
      rw [he']
      simp
  · have hz : Gt e = 0 := hsupp e hin
    rw [hz]
    have hq1 : ¬ ((e : ℤ) = μ.period + s) := fun h => hin (by rw [h]; exact hret1)
    have hq2 : ¬ ((e : ℤ) = 2 * μ.period + s) := fun h => hin (by rw [h]; exact hret2)
    rw [if_neg hq1, if_neg hq2]
    simp

end Coeff

end SkewRibbonRecognition
