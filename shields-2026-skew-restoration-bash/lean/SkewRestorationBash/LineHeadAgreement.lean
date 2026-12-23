/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Lines.InnerLine
import SkewGluing.FoldSupplied.HypAnti
import SkewRestorationBash.WideWordRead
import SkewAreaInduction.MarkedFlagCalibration

/-!
# The straight upper mark over a nondividing line

The affine row lift constrains every actual full beta flag, including the
true exterior flags. Nondivisibility forbids simultaneous flags across the
original mark. The signed contact table then forces parallel attachments
and equal complete source heads (`a26wide:line-refinement`).
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

private theorem full_row_lift_residues {η : MarkedInner} (hη : η.IsLegal)
    (hline : IsRowDiagram η.E) (hq : 2 ≤ η.period)
    {A E : Diagram} (hA : IsConnectedSkew A) {v : ℤ × ℤ}
    (hE : E = SkewGluing.translate v (η.compose A)) :
    (∀ k, 0 ≤ k → k ≤ (span E : ℤ) → Xw E k = 1 → ∃ j : ℤ, k = η.period * j + η.widthZ) ∧
    (∀ k, 0 ≤ k → k ≤ (span E : ℤ) → Yw E k = 1 → η.period ∣ k) := by
  obtain ⟨a, ha⟩ := hline
  obtain ⟨lo, hi, hlo, _, _, hr⟩ := exists_eq_translate_rowCells hη.1.1.1 hη.1.1.2.1 ha
  let n := (hi - lo + 1).toNat
  have hnZ : (n : ℤ) = hi - lo + 1 := Int.toNat_of_nonneg (by omega)
  have hr' : η.E = SkewGluing.translate (a, lo) (rowCells 0 n) := by rwa [hnZ]
  have hN : (span η.E : ℤ) = (n : ℤ) := by
    rw [hr, span_translate, span_rowCells, sub_zero]
  have hs := hη.1.span_eq
  have hwidth : 0 ≤ (η.width : ℤ) := Int.natCast_nonneg _
  have hn : 2 ≤ n := by omega
  obtain ⟨shift, hRM⟩ := hη.exists_isRowMark hr' hn
  have hw : η.widthZ = (shift.w : ℤ) := by
    change (η.width : ℤ) = (shift.w : ℤ)
    exact_mod_cast hRM.width
  have hEc : IsConnectedSkew E := hE ▸ isConnectedSkew_translate v (hη.isConnectedSkew_compose hA)
  have hP : cellProfile E = ⟨(cellProfile A).1, (cellProfile A).2.lift shift⟩ := by
    rw [hE, cellProfile_translate (hη.isConnectedSkew_compose hA), (hRM.cellProfile_compose hA).2]
  constructor
  · intro k hk₀ hk₁ hb
    have hx := (native_beta_words hEc hk₀ hk₁).1.mpr hb
    rw [SkewRibbonPeriod.betaX, hP] at hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    change ((cellProfile A).2.lift shift).xi i = k at hi
    rw [Profile.xi_lift] at hi
    exact ⟨(cellProfile A).2.xi i, by rw [hw, hRM.period]; exact hi.symm⟩
  · intro k hk₀ hk₁ hb
    have hy := (native_beta_words hEc hk₀ hk₁).2.mpr hb
    rw [SkewRibbonPeriod.betaY, hP] at hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
    change ((cellProfile A).2.lift shift).zeta i = k at hi
    rw [Profile.zeta_lift] at hi
    exact ⟨(cellProfile A).2.zeta i, by rw [hRM.period]; exact hi.symm⟩

private theorem seat_bit (a x : ℤ) : seat a x = 0 ∨ seat a x = 1 := by
  by_cases h : x = a <;> simp [seat, h]

/-- Under a nondividing actual lower row chart the original upper mark is a
row overlap with two horizontal attachments; both complete end heads agree. -/
theorem row_refinement_forces_parallel_heads {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hη : η.IsLegal) (hline : IsRowDiagram η.E) (hq : 2 ≤ η.period)
    {A : Diagram} (hA : IsConnectedSkew A) {v : ℤ × ℤ}
    (hE : ω.E = SkewGluing.translate v (η.compose A)) (hnd : ¬ η.period ∣ ω.period) :
    ω.case = .a ∧ IsRowDiagram ω.W ∧
    ∀ k : ℕ, k ≤ ω.width → Xw ω.E (k : ℤ) = Xw (SkewGluing.rotate ω.E) (k : ℤ) ∧
      Yw ω.E (k : ℤ) = Yw (SkewGluing.rotate ω.E) (k : ℤ) := by
  have hK := hω.isConnectedSkew_E
  have hp := hω.1.period_pos
  have hw := hω.width_pos
  have hN : (span ω.E : ℤ) = ω.period + ω.widthZ := hω.span_eq
  obtain ⟨rows, cols⟩ := full_row_lift_residues hη hline hq hA hE
  have hX (x : ℤ) (h₀ : 0 ≤ x) (h₁ : x ≤ ω.widthZ) :
      ¬ (Xw ω.E x = 1 ∧ Xw ω.E (ω.period + x) = 1) := by
    rintro ⟨hl, hu⟩
    obtain ⟨l, hl'⟩ := rows x h₀ (by omega) hl
    obtain ⟨u, hu'⟩ := rows (ω.period + x) (by omega) (by omega) hu
    refine hnd ⟨u - l, ?_⟩
    linear_combination hu' - hl'
  have hY (x : ℤ) (h₀ : 0 ≤ x) (h₁ : x ≤ ω.widthZ) :
      ¬ (Yw ω.E x = 1 ∧ Yw ω.E (ω.period + x) = 1) := by
    rintro ⟨hl, hu⟩
    have hd := dvd_sub (cols (ω.period + x) (by omega) (by omega) hu)
      (cols x h₀ (by omega) hl)
    rw [add_sub_cancel_right] at hd
    exact hnd hd
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  have ht := hph.2.2.2.1
  have hXu : Xw ω.E (ω.period + ω.widthZ) = 1 := by rw [← hN, Xw_span (span_pos hK)]
  have hXl : Xw ω.E ω.widthZ = 0 := by
    rcases Xw_bit hK (k := ω.widthZ) (by omega) (by omega) with h0 | h1
    · exact h0
    · exact (hX ω.widthZ (by omega) le_rfl ⟨h1, hXu⟩).elim
  have hYl : Yw ω.E 0 = 1 := Yw_zero _
  have hYu : Yw ω.E ω.period = 0 := by
    rcases Yw_bit hK (k := ω.period) (by omega) (by omega) with h0 | h1
    · exact h0
    · exact (hY 0 (by omega) (by omega) ⟨hYl, by simpa only [add_zero] using h1⟩).elim
  have hrowTop := (actual_mark_comparison hω hph (x := ω.widthZ) (by omega) le_rfl).1
  rw [hXu, hXl, sub_zero] at hrowTop
  have hcolBot := (actual_mark_comparison hω hph (x := 0) (by omega) (by omega)).2
  rw [add_zero, hYu, hYl, zero_sub] at hcolBot
  have hc : ω.case = .a := by
    cases hcase : ω.case with
    | a => rfl
    | b => simp [hcase, upperRowChange, seat, ne_of_gt ht] at hrowTop
    | c => simp [hcase, upperColChange] at hcolBot
    | d => simp [hcase, upperRowChange] at hrowTop
  have hs : s = ω.widthZ := by
    have he : ω.widthZ = s := by simpa [hc, upperRowChange, seat] using hrowTop
    exact he.symm
  have ht' : t = 0 := by
    have he : 0 = t := by simpa [hc, upperColChange, seat] using hcolBot
    exact he.symm
  have all (x : ℤ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ ω.widthZ) :
      Xw ω.E x = 0 ∧ Yw ω.E x = seat 0 x ∧
      Xw ω.E (ω.period + x) = seat ω.widthZ x ∧ Yw ω.E (ω.period + x) = 0 := by
    obtain ⟨hR, hC⟩ := actual_mark_comparison hω hph hx₀ hx₁
    rw [hc, upperRowChange, hs] at hR
    rw [hc, upperColChange, ht'] at hC
    have h₁ := Xw_bit hK hx₀ (by omega : x ≤ (span ω.E : ℤ))
    have h₂ := Yw_bit hK hx₀ (by omega : x ≤ (span ω.E : ℤ))
    have h₃ := Xw_bit hK (k := ω.period + x) (by omega) (by omega)
    have h₄ := Yw_bit hK (k := ω.period + x) (by omega) (by omega)
    have h₅ := hX x hx₀ hx₁
    have h₆ := hY x hx₀ hx₁
    have h₇ := seat_bit ω.widthZ x
    have h₈ := seat_bit 0 x
    omega
  have inner_low (k : ℤ) (hk₀ : 1 ≤ k) (hk₁ : k ≤ ω.widthZ) :
      Xw ω.E k = 0 ∧ Yw ω.E k = 0 := by
    obtain ⟨h₁, h₂, _, _⟩ := all k (by omega) hk₁
    exact ⟨h₁, by simpa [seat, show k ≠ 0 by omega] using h₂⟩
  have inner_high (k : ℤ) (hk₀ : 1 ≤ k) (hk₁ : k ≤ ω.widthZ) :
      Xw (SkewGluing.rotate ω.E) k = 0 ∧ Yw (SkewGluing.rotate ω.E) k = 0 := by
    have hx := all (ω.widthZ - k) (by omega) (by omega)
    have hr : (span (SkewGluing.rotate ω.E) : ℤ) = (span ω.E : ℤ) := by rw [span_rotate]
    have hkr : k < (span (SkewGluing.rotate ω.E) : ℤ) := by omega
    have hkE : 1 ≤ (span ω.E : ℤ) - k := by omega
    have hkE' : (span ω.E : ℤ) - k < (span ω.E : ℤ) := by omega
    have he : (span ω.E : ℤ) - k = ω.period + (ω.widthZ - k) := by omega
    constructor
    · rw [Xw_of_mem hk₀ hkr, wordB_rotate hK, ← Yw_of_mem hkE hkE', he]
      exact hx.2.2.2
    · rw [Yw_of_mem hk₀ hkr, wordA_rotate hK, ← Xw_of_mem hkE hkE', he,
        hx.2.2.1, seat, ite_eq_right (by omega)]
  refine ⟨hc, ?_, ?_⟩
  · have hbits : ∀ k ∈ Finset.Icc (1 : ℤ) (((ω.width + 1 : ℕ) : ℤ) - 1),
        wordA ω.E k = 0 ∧ wordB ω.E k = 0 := by
      intro k hk
      obtain ⟨hk₀, hk₁⟩ := Finset.mem_Icc.mp hk
      have hwk : k ≤ ω.widthZ := by
        change k ≤ (ω.width : ℤ)
        push_cast at hk₁
        omega
      have h := inner_low k hk₀ hwk
      rw [Xw_of_mem hk₀ (by omega), Yw_of_mem hk₀ (by omega)] at h
      exact ⟨h.2, h.1⟩
    refine ⟨diagLo ω.E (minContent ω.E), fun x hx => ?_⟩
    apply Lines.first_window_row (q := ω.width + 1) hK hbits x (hω.nonemptyMark.2.2.1 hx)
    have h := ((hω.nonemptyMark.content_bounds hK).1 x hx).2
    push_cast
    omega
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · simp only [Nat.cast_zero, Xw_zero, Yw_zero, and_self]
    have h₀ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk₀
    have h₁ : (k : ℤ) ≤ ω.widthZ := by
      change (k : ℤ) ≤ (ω.width : ℤ)
      exact_mod_cast hk
    have h := inner_low k h₀ h₁
    have hr := inner_high k h₀ h₁
    exact ⟨h.1.trans hr.1.symm, h.2.trans hr.2.symm⟩

private theorem rotate_anti_comm (D : Diagram) :
    SkewGluing.rotate (antitranspose D) = antitranspose (SkewGluing.rotate D) := by
  have h := rotate_antitranspose_rotate (SkewGluing.rotate D)
  rwa [SkewGluing.rotate_rotate] at h

/-- The same conclusion for an actual lower column, after a whole comparison
antitransposition. The EMPTY case uses its true horizontal gauge on the
antitransposed inner and the antitransposed outer. -/
theorem column_refinement_forces_parallel_heads {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (hη : η.IsLegal) (hline : IsColumnDiagram η.E) (hq : 2 ≤ η.period)
    {A : Diagram} (hA : IsConnectedSkew A) {v : ℤ × ℤ}
    (hE : ω.E = SkewGluing.translate v (η.compose A)) (hnd : ¬ η.period ∣ ω.period) :
    ω.case = .b ∧ IsColumnDiagram ω.W ∧
    ∀ k : ℕ, k ≤ ω.width → Xw ω.E (k : ℤ) = Xw (SkewGluing.rotate ω.E) (k : ℤ) ∧
      Yw ω.E (k : ℤ) = Yw (SkewGluing.rotate ω.E) (k : ℤ) := by
  have hωa : ω.anti.IsLegalNonempty :=
    ⟨isLegal_anti hω.1 hω.2, antitranspose_nonempty_iff.mpr hω.2⟩
  have hRow := isRowDiagram_antitranspose hline
  have hEanti : ω.anti.E = SkewGluing.translate (atVec v) (η.anti.compose A) := by
    rw [anti_E, hE, antitranspose_translate, antitranspose_compose_of_isLegal hη hA]
  obtain ⟨hc, hl, hh⟩ : ω.anti.case = .a ∧ IsRowDiagram ω.anti.W ∧
      ∀ k : ℕ, k ≤ ω.anti.width →
        Xw ω.anti.E (k : ℤ) = Xw (SkewGluing.rotate ω.anti.E) (k : ℤ) ∧
        Yw ω.anti.E (k : ℤ) = Yw (SkewGluing.rotate ω.anti.E) (k : ℤ) := by
    by_cases hW : η.W = ∅
    · have he : η.IsLegalEmpty := ⟨hη, hW⟩
      have hC := hη.1.1
      let ξ := emptyMarkH (antitranspose η.E)
      have hξ : ξ.IsLegal := emptyMarkH_isLegal (isConnectedSkew_antitranspose hC)
      have hper : ξ.period = η.period := by
        change (emptyMarkH (antitranspose η.E)).period = η.period
        rw [OrdinaryFold.emptyMarkH_period (isConnectedSkew_antitranspose hC), span_antitranspose]
        exact he.span_eq
      have hηa : η.anti = emptyMarkV (antitranspose η.E) :=
        (congrArg MarkedInner.anti (MarkedInner.eq_emptyMarkH he.isEmptyMark)).trans
          (emptyMarkH_anti hC)
      have hG := compose_emptyMarks_antitranspose (antitranspose_nonempty_iff.mpr hA.2.1)
        (antitranspose η.E)
      change ξ.compose (antitranspose A) = _ at hG
      rw [antitranspose_antitranspose] at hG
      rw [hηa, ← hG] at hEanti
      exact row_refinement_forces_parallel_heads hωa hξ hRow (by rwa [hper])
        (isConnectedSkew_antitranspose hA) hEanti (by rwa [hper, period_anti])
    · have hηa := isLegal_anti hη (Finset.nonempty_iff_ne_empty.mpr hW)
      exact row_refinement_forces_parallel_heads hωa hηa hRow (by rwa [period_anti])
        hA hEanti (by rwa [period_anti η, period_anti ω])
  refine ⟨?_, ?_, ?_⟩
  · cases he : ω.case <;> simp_all [MarkedInner.anti, AttachCase.anti]
  · obtain ⟨r, hr⟩ := hl
    refine ⟨-r, fun x hx => ?_⟩
    have hx' : atVec x ∈ ω.anti.W := by
      change atVec x ∈ antitranspose ω.W
      rwa [mem_antitranspose', atVec_atVec]
    have h := hr (atVec x) hx'
    simp only [atVec] at h
    omega
  · intro k hk
    have ha : k ≤ ω.anti.width := by
      change k ≤ span (antitranspose ω.W)
      rw [span_antitranspose]
      exact hk
    have h := hh k ha
    rw [anti_E, rotate_anti_comm] at h
    have hK := hω.isConnectedSkew_E
    have hR := isConnectedSkew_rotate hK
    have hN := hω.span_eq
    have hs : (span (SkewGluing.rotate ω.E) : ℤ) = (span ω.E : ℤ) := by rw [span_rotate]
    have hp := hω.1.period_pos
    have h₀ : 0 ≤ (k : ℤ) := Int.natCast_nonneg _
    have h₁ : (k : ℤ) ≤ (span ω.E : ℤ) := by
      have hk' : (k : ℤ) ≤ ω.widthZ := by
        change (k : ℤ) ≤ (ω.width : ℤ)
        exact_mod_cast hk
      omega
    have h₂ : (k : ℤ) ≤ (span (SkewGluing.rotate ω.E) : ℤ) := h₁.trans_eq hs.symm
    rw [Xw_antitranspose hK h₀ h₁, Xw_antitranspose hR h₀ h₂,
      Yw_antitranspose hK h₀ h₁, Yw_antitranspose hR h₀ h₂] at h
    omega

end SkewRestorationBash
