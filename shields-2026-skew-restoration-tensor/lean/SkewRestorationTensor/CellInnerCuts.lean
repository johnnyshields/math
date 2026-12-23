/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinInnerHeights.lean (end)
import SkewRestorationClock.Grid.ComponentLocalization
import SkewRestorationClock.Words.Decode
import SkewRestorationTensor.CutTransfer

/-!
# The two cell cuts transfer from the source mark

The two private end diagonals of a legal inner have height one. The paired proper operators
transfer both height-one cuts to every Schur mate of that inner.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Ribbon

private theorem legal_inner_end_heights {ω : MarkedInner} {p : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) :
    heightB ω.E ω.width = 1 ∧ heightB ω.E (p - 1) = 1 := by
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspan : span ω.E = p + ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp] at h
    exact_mod_cast h
  have hpos := hω.period_pos
  rw [hp] at hpos
  have hw : (ω.width : ℤ) = ω.widthZ := rfl
  constructor
  · have h : hwd ω.E (ω.width : ℤ) = 1 := by
      rw [hwd_eq_height hE (by omega) (by omega), hw]
      change ω.hi ω.widthZ - ω.lo ω.widthZ + 1 = 1
      rw [hω.private_singletons.1, sub_self, zero_add]
    rw [← hwd_eq_heightB hE (by omega)]
    exact h
  · have hd : ((p - 1 : ℕ) : ℤ) = ω.period - 1 := by
      rw [hp, Nat.cast_sub (by omega : 1 ≤ p)]
      norm_num
    have h : hwd ω.E ((p - 1 : ℕ) : ℤ) = 1 := by
      rw [hwd_eq_height hE (by omega) (by omega), hd]
      change ω.hi (ω.period - 1) - ω.lo (ω.period - 1) + 1 = 1
      rw [hω.private_singletons.2, sub_self, zero_add]
    rw [← hwd_eq_heightB hE (by omega)]
    exact h

private theorem profile_balanced_of_height_one {n p : ℕ} (K : Profile n)
    (hp : 0 < p) (hfit : p - 1 < Prof.span K) (h : heightB K.cells (p - 1) = 1) :
    Bal (profRows K) (profCols K) p := by
  have hc := (SkewRestorationClock.Domino.cut_iff_heightB K hfit).mpr h
  have hs (i : ℕ) : i < p ↔ i ≤ p - 1 := by omega
  have h0 : hAt (profRows K, profCols K) p = 0 := by
    rw [hAt_profile]
    simp only [hs, hc, sub_self]
  rw [hAt_eq_card] at h0
  unfold Bal below
  dsimp only at h0
  omega

/-- The two private singleton heights depend only on the Schur function of the marked inner. -/
theorem cell_mate_singletons_of_source_mark {p : ℕ} {K : Diagram} {ω : MarkedInner}
    (hK : IsConnectedSkew K) (hω : ω.IsLegal) (hp : ω.period = p)
    (hS : cellSchur K = cellSchur ω.E) :
    span K = p + ω.width ∧ heightB K ω.width = 1 ∧ heightB K (p - 1) = 1 := by
  have hE := hω.1.1
  have hp0 : 0 < p := by have := hω.period_pos; rw [hp] at this; omega
  have hspanE : span ω.E = p + ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp] at h
    exact_mod_cast h
  have hspanK : span K = p + ω.width :=
    (span_eq_of_cellSchur_eq hK hE hS).trans hspanE
  have hfit : p - 1 < span ω.E := by omega
  obtain ⟨hw, hlast⟩ := legal_inner_end_heights hω hp
  have hturn : heightB (rotate ω.E) (p - 1) = 1 := by
    rw [heightB_rotate_reflect hE hfit, show span ω.E - 1 - (p - 1) = ω.width by omega]
    exact hw
  obtain ⟨hKlast, hKR⟩ := paired_diagram_cut_transfer hE hK hS.symm hfit hlast hturn
  have hrK : heightB (rotate K) (p - 1) = heightB K ω.width := by
    rw [heightB_rotate_reflect hK (by omega), show span K - 1 - (p - 1) = ω.width by omega]
  exact ⟨hspanK, hrK.symm.trans hKR, hKlast⟩

/-- Any profile with the Schur function of a legal inner has its span and the cut before
`p` in both orientations. No legal mark on the mate is assumed. -/
theorem cell_mate_cuts_of_source_mark {n p : ℕ} (K : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hS : K.schur = cellSchur ω.E) :
    Prof.span K = p + ω.width ∧ Bal (profRows K) (profCols K) p ∧
      Bal (profRows K.rotate) (profCols K.rotate) p := by
  have hp0 : 0 < p := by have := hω.period_pos; rw [hp] at this; omega
  obtain ⟨hspanK, hw, hK⟩ := cell_mate_singletons_of_source_mark K.isConnectedSkew_cells
    hω hp ((cellSchur_cells K).trans hS)
  have hKR : heightB (rotate K.cells) (p - 1) = 1 := by
    rw [heightB_rotate_reflect K.isConnectedSkew_cells (by omega),
      show span K.cells - 1 - (p - 1) = ω.width by omega]
    exact hw
  have hspan : Prof.span K = p + ω.width := (Prof.span_cells (P := K)).symm.trans hspanK
  have hKR' : heightB K.rotate.cells (p - 1) = 1 := by
    rw [K.cells_rotate, heightB_translate (isConnectedSkew_rotate K.isConnectedSkew_cells)]
    · exact hKR
    · rw [span_rotate]; omega
  exact ⟨hspan, profile_balanced_of_height_one K hp0 (by omega) hK,
    profile_balanced_of_height_one K.rotate hp0 (by rw [operator_span_rotate]; omega) hKR'⟩

end SkewRestorationTensor
