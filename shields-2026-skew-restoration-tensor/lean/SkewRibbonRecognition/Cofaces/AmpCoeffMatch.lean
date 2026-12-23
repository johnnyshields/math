-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpCoeffMatch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpCoeffMatch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpCoeffMatch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpCoeff2

/-!
# The amplified chart reproduces its fixed-word data in every degree up to `2r + v`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("The actual `D₂`
solve recovers every source coefficient"): at the assignment `ampSpec Pt Gt Rt` with `Pt e = 0` on
the rows `ampRows` and `Gt` supported on the columns `ampCols`,

* `amp_numer_coeff`: `[z^e] P_full = Pt e` for every `e ≤ 2r + v`;
* `amp_denom_coeff`: `[z^e] G_full = [e = t] + Gt e` for every `e ≤ 2r + v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {A : Type*} [CommRing A] {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty)
  (hca : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
include hl hW hca hph

theorem amp_numer_coeff (Pt Gt Rt : ℕ → A) (hrows : ∀ x ∈ ampRows μ s, Pt x.toNat = 0)
    (hR1 : Rt 1 = Pt (s.toNat + μ.period.toNat)) (hR2 : Rt 2 = Pt (s.toNat + 2 * μ.period.toNat))
    {e : ℕ} (he : (e : ℤ) ≤ 2 * μ.period + μ.width) :
    (ampPc μ 2 (ampSpec μ 2 Pt Gt Rt) s.toNat).coeff e = Pt e := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hca hph
  obtain ⟨-, -, -, -, hWX⟩ := ordinary_row_flag hl hW hca hph
  have hrsX : μ.period + s ∈ betaX μ.E := hWX s (mem_ordMarkRows.2 (Or.inl rfl))
  have hN : (span μ.E : ℤ) = μ.period + μ.width := hsp
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hpart := amp_row_partition hl hW hca hph (e := (e : ℤ)) (by omega) he
  rw [coeff_ampPc_spec2, hR1, hR2]
  have mLP : e ∈ ampLowP μ ↔ e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E := by
    simp only [ampLowP, Finset.mem_filter, Finset.mem_range]
  have mAR : ∀ y : ℤ, y ∈ availableRows μ.E μ.width ↔
      ((μ.width : ℤ) < y ∧ y < span μ.E) ∧ y ∉ betaX μ.E :=
    fun y => by simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo]
  have hwave : (μ.period.toNat ≤ e ∧ ((e - μ.period.toNat : ℕ) : ℤ) ∈ availableRows μ.E μ.width) ↔
      (μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      have : ((e - μ.period.toNat : ℕ) : ℤ) = (e : ℤ) - μ.period := by push_cast [h1]; omega
      rwa [this] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      have : ((e - μ.period.toNat : ℕ) : ℤ) = (e : ℤ) - μ.period := by
        have : μ.period.toNat ≤ e := by omega
        push_cast [this]; omega
      rwa [this]
  rw [if_congr mLP rfl rfl, if_congr hwave rfl rfl, if_congr (mAR _) rfl rfl]
  have hrs' : ∀ k : ℕ, k = s.toNat + μ.period.toNat ↔ (k : ℤ) = μ.period + s := fun k => by omega
  have hrs2 : ∀ k : ℕ, k = s.toNat + 2 * μ.period.toNat ↔ (k : ℤ) = 2 * μ.period + s := fun k => by omega
  rw [if_congr (hrs' e) rfl rfl, if_congr (hrs2 e) rfl rfl]
  have hrsm : ((e : ℤ) = μ.period + s) → (e : ℤ) ∈ betaX μ.E := fun h => by rw [h]; exact hrsX
  have hr2m : ∀ k : ℤ, k = μ.period + s → k ∈ betaX μ.E := fun k h => by rw [h]; exact hrsX
  by_cases hin : (e : ℤ) ∈ ampRows μ s
  · have hz : Pt e = 0 := by simpa using hrows (e : ℤ) hin
    have hn := hpart.mp hin
    have n1 : ¬ ((e : ℤ) < (span μ.E : ℤ) ∧ (e : ℤ) ∉ betaX μ.E) := fun h => hn (Or.inl h)
    have n2 : ¬ (μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width) :=
      fun h => hn (Or.inr (Or.inl h))
    have n3 : ¬ ((e : ℤ) = μ.period + s) := fun h => hn (Or.inr (Or.inr (Or.inl h)))
    have n4 : ¬ ((e : ℤ) = 2 * μ.period + s) := fun h => hn (Or.inr (Or.inr (Or.inr h)))
    rw [if_neg (fun h : e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E => n1 ⟨by omega, h.2⟩),
      if_neg (fun h : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∉ betaX μ.E =>
        n1 ⟨h.1.2, h.2⟩), if_neg n3, if_neg n4, if_neg n2, hz]
    simp
  · have hn : ¬ ¬ ((e : ℤ) < (span μ.E : ℤ) ∧ (e : ℤ) ∉ betaX μ.E ∨
        (μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width) ∨
        (e : ℤ) = μ.period + s ∨ (e : ℤ) = 2 * μ.period + s) := fun h => hin (hpart.mpr h)
    have hn' := not_not.mp hn
    rcases hn' with ⟨hlt, hnX⟩ | ⟨hr, hav⟩ | h3 | h4
    · rw [if_neg (fun h : (e : ℤ) = μ.period + s => hnX (hrsm h)),
        if_neg (fun h : (e : ℤ) = 2 * μ.period + s => by omega),
        if_neg (fun h : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width => by
          have := ((mAR _).mp h.2).1.1; omega)]
      by_cases hle : e < μ.width + 1
      · rw [if_pos ⟨hle, hnX⟩, if_neg (fun h : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧
          (e : ℤ) ∉ betaX μ.E => by have := h.1.1; omega)]
        simp
      · rw [if_neg (fun h : e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E => hle h.1),
          if_pos ⟨⟨by omega, hlt⟩, hnX⟩]
        simp
    · have hav' := (mAR _).mp hav
      rw [if_neg (fun h : e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E => by
          have := hav'.1.2; omega),
        if_neg (fun h : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∉ betaX μ.E => by
          have := hav'.1.2; omega),
        if_neg (fun h : (e : ℤ) = μ.period + s => by have := hav'.1.1; omega),
        if_neg (fun h : (e : ℤ) = 2 * μ.period + s => hav'.2 (hr2m _ (by omega))),
        if_pos ⟨hr, hav⟩]
      simp
    · have hX' := hrsm h3
      have e1 : s.toNat + μ.period.toNat = e := by omega
      rw [if_neg (fun h : e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E => h.2 hX'),
        if_neg (fun h : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∉ betaX μ.E => h.2 hX'),
        if_pos h3, if_neg (fun h : (e : ℤ) = 2 * μ.period + s => by omega),
        if_neg (fun h : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width => by
          have := ((mAR _).mp h.2).1.1; omega), e1]
      simp
    · have e1 : s.toNat + 2 * μ.period.toNat = e := by omega
      rw [if_neg (fun h : e < μ.width + 1 ∧ (e : ℤ) ∉ betaX μ.E => by omega),
        if_neg (fun h : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∉ betaX μ.E => by
          have := h.1.2; omega),
        if_neg (fun h : (e : ℤ) = μ.period + s => by omega), if_pos h4,
        if_neg (fun h : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableRows μ.E μ.width =>
          ((mAR _).mp h.2).2 (hr2m _ (by omega))), e1]
      simp

theorem amp_denom_coeff (Pt Gt Rt : ℕ → A) (hsupp : ∀ y : ℕ, (y : ℤ) ∉ ampCols μ t t → Gt y = 0)
    {e : ℕ} (he : (e : ℤ) ≤ 2 * μ.period + μ.width) :
    (ampGc μ 2 (ampSpec μ 2 Pt Gt Rt) s.toNat t.toNat).coeff e =
      (if e = t.toNat then 1 else 0) + Gt e := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hca hph
  have hN : (span μ.E : ℤ) = μ.period + μ.width := hsp
  have hY := mem_betaY_iff_Yw hJ
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hpart := amp_col_partition hl hW hca hph (e := (e : ℤ)) (by omega) he
  rw [coeff_ampGc_spec2]
  have mLG : e ∈ ampLowG μ t.toNat ↔ e < μ.width + 1 ∧ e ≠ t.toNat ∧ (e : ℤ) ∈ betaY μ.E := by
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
  rw [if_congr mLG rfl rfl, if_congr hwave rfl rfl, if_congr (mAC _) rfl rfl]
  by_cases hin : (e : ℤ) ∈ ampCols μ t t
  · rcases hpart.mp hin with ⟨hYe, hne⟩ | ⟨hr, hav⟩
    · have hY' := (hY _).mp hYe
      have hne' : e ≠ t.toNat := fun h => hne (by omega)
      rw [if_neg (fun h : μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableCols μ.E μ.width =>
        by have := ((mAC _).mp h.2).1.1; omega)]
      by_cases hle : e < μ.width + 1
      · rw [if_pos (c := e < μ.width + 1 ∧ e ≠ t.toNat ∧ (e : ℤ) ∈ betaY μ.E) ⟨hle, hne', hYe⟩, if_neg (fun h : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧
          (e : ℤ) ∈ betaY μ.E => by have := h.1.1; omega)]
        have : e ≠ t.toNat := hne'
        rw [if_neg this]; ring
      · rw [if_neg (fun h : e < μ.width + 1 ∧ e ≠ t.toNat ∧ (e : ℤ) ∈ betaY μ.E => hle h.1),
          if_pos (c := ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∈ betaY μ.E)
            ⟨⟨by omega, hY'.2.1⟩, hYe⟩, if_neg hne']
        ring
    · have hav' := (mAC _).mp hav
      have hne' : e ≠ t.toNat := by omega
      rw [if_neg (fun h : e < μ.width + 1 ∧ e ≠ t.toNat ∧ (e : ℤ) ∈ betaY μ.E => by
          have := hav'.1.2; omega),
        if_neg (fun h : ((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∈ betaY μ.E => by
          have := hav'.1.2; omega),
        if_pos (c := μ.period ≤ (e : ℤ) ∧ (e : ℤ) - μ.period ∈ availableCols μ.E μ.width)
          ⟨hr, hav⟩, if_neg hne']
      ring
  · have hz : Gt e = 0 := hsupp e hin
    have hn := fun h => hin (hpart.mpr h)
    rw [hz]
    have c1 : ¬ (e < μ.width + 1 ∧ e ≠ t.toNat ∧ (e : ℤ) ∈ betaY μ.E) := fun h =>
      hn (Or.inl ⟨h.2.2, fun h' => h.2.1 (by omega)⟩)
    have c2 : ¬ (((μ.width : ℤ) < e ∧ (e : ℤ) < span μ.E) ∧ (e : ℤ) ∈ betaY μ.E) := fun h =>
      hn (Or.inl ⟨h.2, fun h' => by
        have := (hY _).mp h.2
        have : (e : ℤ) = t := h'
        have h3 := h.1.1
        omega⟩)
    have c3 := fun h => hn (Or.inr h)
    rw [if_neg c1, if_neg c2, if_neg c3]
    simp

end SkewRibbonRecognition
