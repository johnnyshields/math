/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/InitTurned.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.InitPlain

/-!
# The initial block of the turned mate board from the agreement of the inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`) with `lem:windows`.

`UAgreeBelow p PF PH` gives, through `endSelAgree_of_uAgree`, the agreement of the selections of the
half-turned profiles in the positions `1, ..., w` (`colR`, `rowR`).  The first window of the board
of
`antiT` is the reflection of the last window of the board, so the initial principal projection
blocks
of `antiT L_PH` and `antiT L_PF` are equal (`initBlock_turned_of_uAgree`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows
  PowerSeries Matrix

theorem mem_posSet_rev_iff {m c : ℕ} (S : Finset (Fin (m + 1))) :
    c ∈ posSet (S.map Fin.revPerm.toEmbedding) ↔
      ∃ h : c < m + 1, (⟨m - c, by omega⟩ : Fin (m + 1)) ∈ S := by
  constructor
  · rintro ⟨h, hmem⟩
    refine ⟨h, ?_⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply] at hmem
    obtain ⟨x, hx, hxc⟩ := hmem
    have : x = ⟨m - c, by omega⟩ := by
      apply Fin.ext
      have := congrArg Fin.val hxc
      have hx2 := x.2
      simp only [Fin.val_rev] at this
      simp only
      omega
    rwa [← this]
  · rintro ⟨h, hmem⟩
    refine ⟨h, ?_⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact ⟨⟨m - c, by omega⟩, hmem, Fin.ext (by simp only [Fin.val_rev]; omega)⟩

theorem exists_rev_row_iff {n m c : ℕ} (P : Profile n) (hm : Prof.span P = m)
    (IH : Finset (Fin (m + 1))) (hi : natSet IH = natSet (Finset.univ.image (Prof.properRow P)))
    (hc : c < m + 1) :
    (∃ h : c < m + 1, (⟨m - c, by omega⟩ : Fin (m + 1)) ∈ IH) ↔ ColAt P.rotate c := by
  subst hm
  have e1 : (∃ h : c < Prof.span P + 1,
      (⟨Prof.span P - c, by omega⟩ : Fin (Prof.span P + 1)) ∈ IH) ↔
      Prof.span P - c ∈ natSet IH := by
    rw [mem_natSet]
    constructor
    · rintro ⟨-, hmem⟩; exact ⟨_, hmem, rfl⟩
    · rintro ⟨x, hx, hxe⟩
      refine ⟨hc, ?_⟩
      have : x = ⟨Prof.span P - c, by omega⟩ := Fin.ext hxe
      rwa [← this]
  rw [e1, hi, ← mem_posSet_iff_natSet, posSet_row, rowAt_span_sub (by omega)]

theorem exists_rev_col_iff {n m c : ℕ} (P : Profile n) (hm : Prof.span P = m)
    (CH : Finset (Fin (m + 1))) (hi : natSet CH = natSet (Finset.univ.image (Prof.properCol P)))
    (hc : c < m + 1) :
    (∃ h : c < m + 1, (⟨m - c, by omega⟩ : Fin (m + 1)) ∈ CH) ↔ RowAt P.rotate c := by
  subst hm
  have e1 : (∃ h : c < Prof.span P + 1,
      (⟨Prof.span P - c, by omega⟩ : Fin (Prof.span P + 1)) ∈ CH) ↔
      Prof.span P - c ∈ natSet CH := by
    rw [mem_natSet]
    constructor
    · rintro ⟨-, hmem⟩; exact ⟨_, hmem, rfl⟩
    · rintro ⟨x, hx, hxe⟩
      refine ⟨hc, ?_⟩
      have : x = ⟨Prof.span P - c, by omega⟩ := Fin.ext hxe
      rwa [← this]
  rw [e1, hi, ← mem_posSet_iff_natSet, posSet_col, colAt_span_sub (by omega)]

/-- **The initial principal projection block of the turned mate board is that of the turned source
board.** -/
theorem initBlock_turned_of_uAgree {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {p w : ℕ} (hwp : w < p)
    (hwF : w < Prof.span PF) (hU : UAgreeBelow p PF PH)
    (hc₁ : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (0 + (w + 1)))
    (hc₂ : IsCut (antiT (Prof.properPaddedInverse PF)) (0 + (w + 1)))
    (hw : 0 + (w + 1) ≤ Prof.span PF + 1) :
    blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0 (w + 1) =
      blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) 0 0 (w + 1) := by
  classical
  have hE := endSelAgree_of_uAgree hwp hwF (by omega) hU
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  subst e1 e2
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlH
  obtain ⟨hF', h0F', -⟩ := board_antiT hF h0F hlF
  refine blk_projOp_zero_eq_of_posSet hH' hF' h0H' h0F' hw hc₁ hc₂ ?_ ?_
  · intro c hc
    rw [mem_posSet_rev_iff, mem_posSet_rev_iff]
    have hcm : c < Prof.span PF + 1 := by omega
    rw [exists_rev_row_iff PH hm IH hi' hcm, exists_rev_row_iff PF rfl _ rfl hcm]
    by_cases h0 : c = 0
    · subst h0
      exact ⟨fun h => absurd h (not_colAt_zero _), fun h => absurd h (not_colAt_zero _)⟩
    · exact (hE.colR c (by omega) (by omega)).symm
  · intro c hc
    rw [mem_posSet_rev_iff, mem_posSet_rev_iff]
    have hcm : c < Prof.span PF + 1 := by omega
    rw [exists_rev_col_iff PH hm CH hc' hcm, exists_rev_col_iff PF rfl _ rfl hcm]
    by_cases h0 : c = 0
    · subst h0
      exact ⟨fun h => absurd h (not_rowAt_zero _), fun h => absurd h (not_rowAt_zero _)⟩
    · exact (hE.rowR c (by omega) (by omega)).symm

end SkewRestorationClock.Domino
