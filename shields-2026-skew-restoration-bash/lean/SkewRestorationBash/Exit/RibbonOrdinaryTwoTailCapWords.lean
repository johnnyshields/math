/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailEntrance
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCase

/-!
# Terminal words of the two source caps of an ordinary two-tail mark

For a mark with both tails, \(s<w\) and \(0<t\), both literal initial caps of the source retain the
terminal row \(w\): the forward cap by the lower phase and the turned cap by the upper phase.  The
product of the two cap slopes is therefore not forced to vanish, in contrast with one tail.

The forward words follow `ordinary_one_tail_source_cap_words`, whose statement and proof are
generalized here from \(t=0\) to \(0<t\).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

-- TODO-COPIED: `one_tail_XY_translate` (private in OrdinaryOneTailEntrance).
private theorem two_tail_XY_translate {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {k : ℤ} (hk : 0 ≤ k) (hkw : k ≤ (span D : ℤ)) :
    Xw (translate v D) k = Xw D k ∧ Yw (translate v D) k = Yw D k := by
  by_cases h0 : k = 0
  · subst k
    simp only [Xw_zero, Yw_zero, and_self]
  by_cases he : k = (span D : ℤ)
  · subst k
    have hsp := span_pos hD
    have htr := span_pos (isConnectedSkew_translate v hD)
    have hx := Xw_span htr
    have hy := Yw_span htr
    rw [span_translate] at hx hy
    exact ⟨hx.trans (Xw_span hsp).symm, hy.trans (Yw_span hsp).symm⟩
  have h1 : 1 ≤ k := by omega
  have hlt : k < (span D : ℤ) := by omega
  have hlt' : k < (span (translate v D) : ℤ) := by rwa [span_translate]
  rw [Xw_of_mem h1 hlt', Xw_of_mem h1 hlt, Yw_of_mem h1 hlt', Yw_of_mem h1 hlt]
  exact ⟨wordB_translate hD v h1 hlt, wordA_translate hD v h1 hlt⟩

-- TODO-COPIED: `ordinary_one_tail_source_cap_words`, generalized from `t = 0` to `0 < t`.
/-- Both source caps of an ordinary two-tail mark retain their terminal row: the forward cap has
the row flag at \(w\) and no column flag there, and the turned cap has the row flag at \(w\). -/
theorem two_tail_source_cap_words {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (hs : s < χ.ω.widthZ) (ht : 0 < t) :
    Xw F χ.ω.width = 1 ∧ Yw F χ.ω.width = 0 ∧ Xw (rotate F) χ.ω.width = 1 := by
  have hl : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hl.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD := hχ.1.1
  have hparent : IsConnectedSkew (χ.ω.compose χ.D) := hl.1.isConnectedSkew_compose hD
  have hmark := hl.nonemptyMark.2.1
  have hw : 0 < χ.ω.width := hl.1.width_pos_of_nonempty hW
  have hWZ : (span χ.ω.W : ℤ) = χ.ω.widthZ := rfl
  have hz : 0 ≤ χ.ω.widthZ := by have := hl.width_pos; omega
  have hd := (ordinary_source_marked_square_cuts hl hp hD).1
  have hdZ : χ.ω.widthZ ≤ (span (χ.ω.compose χ.D) : ℤ) := by
    change (χ.ω.width : ℤ) ≤ _
    exact_mod_cast hd.le
  have hdrZ : χ.ω.widthZ ≤ (span (rotate (χ.ω.compose χ.D)) : ℤ) := by
    rwa [span_rotate]
  obtain ⟨v, hF⟩ := hχ.2.1
  have hfor := ordinary_first_mark_closed_words hl hHH hp hph hD
    (k := χ.ω.widthZ) hz le_rfl
  have hrev := (ordinary_turned_first_mark_closed_words hl hHH hp hph hD
    (k := 0) le_rfl hz).1
  have hx : Xw χ.ω.W χ.ω.widthZ = 1 := by rw [← hWZ]; exact Xw_span (span_pos hmark)
  have hy : Yw χ.ω.W χ.ω.widthZ = 0 := by rw [← hWZ]; exact Yw_span (span_pos hmark)
  have hs' : χ.ω.widthZ ≠ s := ne_of_gt hs
  have ht' : (0 : ℤ) ≠ t := ne_of_lt ht
  rw [hx, hy, ite_eq_right hs', sub_zero] at hfor
  simp only [sub_zero, Yw_zero, ite_eq_right ht'] at hrev
  have hf := two_tail_XY_translate hparent v hz hdZ
  have hr := two_tail_XY_translate (isConnectedSkew_rotate hparent) (-v) hz hdrZ
  rw [hF, rotate_translate_eq]
  exact ⟨hf.1.trans hfor.1, hf.2.trans hfor.2, hr.1.trans (by simpa using hrev)⟩


open SkewCoframeRigidity.Coframe in
-- TODO-COPIED: `ordinary_one_tail_original_cap_product`, product clause only.  The quadratic
-- clause of the one-tail statement is not asserted: for two tails the product of the two true
-- slopes need not vanish.
/-- The inclusive paired affine-cap product of the original source and mate agree through the
marked width, for any ordinary mark. -/
theorem two_tail_original_cap_product {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H)
    (α : markedCapLowerField χ.ω.width) :
    let w := χ.ω.width
    let d (D : Diagram) := directedMarkedCapSlope D w
    let c (D : Diagram) := ordinaryRawCoframe α (directedMarkedCapCenter D w α) (d D)
    ∀ k ≤ w, (c F * c (rotate F)).coeff k = (c H * c (rotate H)).coeff k := by
  intro w d c
  obtain ⟨hM, hw, hp, hFspan, hHspan, cf, cfr, ch, chr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hwhole
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hpr : 0 < χ.ω.period.toNat := by omega
  have hpos := Nat.mul_pos (show 0 < span χ.D by omega) hpr
  have hwF : w < span F := by change χ.ω.width < span F; omega
  have hwH : w < span H := by change χ.ω.width < span H; omega
  have hwFr : w < span (rotate F) := by rwa [span_rotate]
  have hwHr : w < span (rotate H) := by rwa [span_rotate]
  have z (D : Diagram) (hD : IsConnectedSkew D) (hh : w < span D)
      (cut : OrdinaryRibbonGridCuts D (span χ.D) χ.ω.period.toNat w) : hwd D w = 1 := by
    apply (physical_square_cut_after_iff_word_height hD hh).mp
    simpa only [Nat.zero_mul, Nat.zero_add] using cut.2 0 (show 0 < span χ.D by omega)
  exact inclusive_actual_affine_cap_product hF hH hwhole hw hwF (z F hF hwF cf)
    (z (rotate F) (isConnectedSkew_rotate hF) hwFr cfr) (z H hH hwH ch)
    (z (rotate H) (isConnectedSkew_rotate hH) hwHr chr) α

end SkewRestorationBash
