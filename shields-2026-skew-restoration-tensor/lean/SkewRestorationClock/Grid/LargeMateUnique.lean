/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LargeMateUnique.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadDevLarge
import SkewRestorationClock.Grid.FreeHeadNativeFlags

/-!
# The large components of a mate do not depend on the profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid».

Two profiles whose cells are translates of one another have the same row and column flags
(`profRows_eq_of_cells`, `profCols_eq_of_cells`), so the same large components:
`largeMateComp_iff`: `LargeMateComp H p w a l` is `LargeComp PH p w a l` for any profile `PH` of `H`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Domino

theorem profRows_eq_of_cells {n n' : ℕ} (P : Profile n) (P' : Profile n') (v : ℤ × ℤ)
    (h : P.cells = translate v P'.cells) : profRows P = profRows P' := by
  have hsp : Prof.span P = Prof.span P' := by
    exact ((Prof.span_cells (P := P)).symm.trans (by rw [h, SkewGluing.span_translate])).trans
      (Prof.span_cells (P := P'))
  ext k
  by_cases hk : k < Prof.span P
  · have h1 := wordX_one_iff P hk.le
    have h2 := wordX_one_iff P' (hsp ▸ hk.le)
    have h5 : k ≤ Prof.span P' := by rw [← hsp]; exact hk.le
    have h6 : k ≤ SkewGluing.span P'.cells := by rw [Prof.span_cells]; exact h5
    have h3 : wordX P.cells k = wordX P'.cells k := by
      rw [h]; exact wordX_translate P'.isConnectedSkew_cells v h6
    constructor
    · intro hm
      have : wordX P'.cells k = 1 := by rw [← h3]; exact h1.2 (Or.inl hm)
      rcases h2.1 this with h4 | h4
      · exact h4
      · omega
    · intro hm
      have : wordX P.cells k = 1 := by rw [h3]; exact h2.2 (Or.inl hm)
      rcases h1.1 this with h4 | h4
      · exact h4
      · omega
  · constructor
    · intro hm; exact absurd (rows_lt_span P hm) hk
    · intro hm; exact absurd (hsp ▸ rows_lt_span P' hm) hk

theorem profCols_eq_of_cells {n n' : ℕ} (P : Profile n) (P' : Profile n') (v : ℤ × ℤ)
    (h : P.cells = translate v P'.cells) : profCols P = profCols P' := by
  have hsp : Prof.span P = Prof.span P' := by
    exact ((Prof.span_cells (P := P)).symm.trans (by rw [h, SkewGluing.span_translate])).trans
      (Prof.span_cells (P := P'))
  ext k
  by_cases hk : k < Prof.span P
  · have h1 := wordY_one_iff P hk.le
    have h2 := wordY_one_iff P' (hsp ▸ hk.le)
    have h5 : k ≤ Prof.span P' := by rw [← hsp]; exact hk.le
    have h6 : k ≤ SkewGluing.span P'.cells := by rw [Prof.span_cells]; exact h5
    have h3 : wordY P.cells k = wordY P'.cells k := by
      rw [h]; exact wordY_translate P'.isConnectedSkew_cells v h6
    constructor
    · intro hm
      have : wordY P'.cells k = 1 := by rw [← h3]; exact h1.2 (Or.inl hm)
      rcases h2.1 this with h4 | h4
      · exact h4
      · have := cols_pos P hm; omega
    · intro hm
      have : wordY P.cells k = 1 := by rw [h3]; exact h2.2 (Or.inl hm)
      rcases h1.1 this with h4 | h4
      · exact h4
      · have := cols_pos P' hm; omega
  · constructor
    · intro hm; exact absurd (cols_lt_span P hm) hk
    · intro hm; exact absurd (hsp ▸ cols_lt_span P' hm) hk

theorem largeComp_iff_of_cells {n n' p w a l : ℕ} (P : Profile n) (P' : Profile n') (v : ℤ × ℤ)
    (h : P.cells = translate v P'.cells) : LargeComp P p w a l ↔ LargeComp P' p w a l := by
  unfold LargeComp
  rw [profRows_eq_of_cells P P' v h, profCols_eq_of_cells P P' v h]

theorem largeMateComp_iff {r : ℕ} (PH : Profile (r + 1)) {H : Diagram} {v : ℤ × ℤ}
    (hHv : H = translate v PH.cells) (p w a l : ℕ) :
    LargeMateComp H p w a l ↔ LargeComp PH p w a l := by
  constructor
  · rintro ⟨r', P', v', hH', hc⟩
    have h : P'.cells = translate (v - v') PH.cells := by
      have h1 : translate v' P'.cells = translate v PH.cells := hH'.symm.trans hHv
      have := congrArg (SkewGluing.translate (-v')) h1
      rw [translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero,
        translate_translate_eq] at this
      rw [this]; congr 1; abel
    have := (largeComp_iff_of_cells P' PH (v - v') h (p := p) (w := w) (a := a) (l := l)).1
    obtain ⟨A, B, hc', hl, hA, hB⟩ := hc
    exact this ⟨A, B, hc', hl, hA, hB⟩
  · intro hc
    obtain ⟨A, B, hc', hl, hA, hB⟩ := hc
    exact ⟨r, PH, v, hHv, A, B, hc', hl, hA, hB⟩

end SkewRestorationClock.Grid
