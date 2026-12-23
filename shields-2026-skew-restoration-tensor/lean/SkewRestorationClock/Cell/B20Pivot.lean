/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20Pivot.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.B20RotHfree
import SkewRestorationClock.Cell.Pivot
import SkewRestorationClock.Compensation.Comp2B20Terminal
import SkewRestorationClock.Compensation.Comp2DiffGen

/-!
# `eq:pivot` at the first internal head of the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`, proof; `eq:pivot`).

`b20Mate_pivot`: with `D = A_+ - A_-` the difference of the initial heads of the two reads,
`D e_w` has order at least `c = 1` and `[z^c] D e_w = -(B_1^+ - B_1^-)[0, d]`, `d = 1`.  Inputs, all
proved: `eq:free-first` in both reads (`b20_hfree`, `b20Mate_hfree_minus`), the vanishing corners of
the heads at `3` and `18`, and `T_σ = A_{-σ}^*` through the end heads `b20E K`
(`Cell.pivot_of_first_rows`, `Cell.first_row_of_free`).


It witnesses `eq:pivot` (`hpiv0`, `hpivc`) at the pair. The conclusion of the first-head argument at
`b20Mate` is `b20Mate_firstHeadBetween_direct` (`N20bFirstDirect`), by computation; the hypotheses
of the consumers are what an instance tests.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino SkewRestorationClock.Compensation
  SkewRestorationClock.Grid SkewRestorationClock.Strip SkewRestorationClock.Words PowerSeries
  Matrix Finset MvPolynomial

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
  jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span b20Mate)
  (antiT (Prof.properPaddedInverse b20Mate)) jtSeries)

/-- The corners `[0, 2]` of the heads of the turned board at `3` and `18` vanish. -/
theorem b20Mate_turn_corners : PM 3 3 (2 + 1) 0 2 = 0 ∧ PM 18 18 (2 + 1) 0 2 = 0 := by
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  have u0 := unit_const_one_turn b20Mate
  refine ⟨?_, ?_⟩
  · have h := projBlk_corner (antiT (Prof.properPaddedInverse b20Mate)) (a := 3)
      (by rw [hsp]; norm_num) b20F_cuts.2.2.2.1 b20F_cuts.2.2.2.2 u0
    rw [h]
    exact b20Mate_corner_zero.2
  · have c18 : IsCut (antiT (Prof.properPaddedInverse b20Mate)) 18 :=
      isCut_antiT_of (Prof.properPaddedInverse b20Mate) (d := 18)
        (by rw [show Prof.span b20Mate + 1 - 18 = 3 by rw [hsp]]; exact b20F_cuts.1)
    have ctop : IsCut (antiT (Prof.properPaddedInverse b20Mate)) (18 + (2 + 1)) := by
      have e : 18 + (2 + 1) = Prof.span b20Mate + 1 := by rw [hsp]
      rw [e]
      intro k l hk hl
      unfold Operators.ext
      rw [dite_eq_right_iff]
      intro h
      omega
    have h := projBlk_corner (antiT (Prof.properPaddedInverse b20Mate)) (a := 18)
      b20F_hws18 c18 ctop u0
    rw [h]
    simp only [Operators.blk, Matrix.of_apply]
    change Operators.ext (antiT (Prof.properPaddedInverse b20Mate)) 18 20 = 0
    simp only [Operators.ext, antiT_apply]
    exact (Prof.isPaddedInverse_properPaddedInverse b20Mate).row_eq_zero 0
      (Prof.properPadded_zero_notMem b20Mate) _

/-- The turn relations of the heads of a child board of the mate. -/
theorem b20Mate_end_heads {O₂ : ProfileOcc b20Mate pairF 5}
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY) :
    adj (gram 2 b20W) (cellNp K) = PM 0 0 (2 + 1) ∧
      adj (gram 2 b20W) (cellN0 K) = PM 18 18 (2 + 1) := by
  obtain ⟨hhead, hgram⟩ := b20G_window_heads O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  have hcut := b20G_childCuts O₂ O₂.r_pos hK
  have hcutT : IsCut (antiT K) 3 := isCut_antiT_of K (by simpa using hcut)
  have hG := isUnit_det_gram (w := 2) b20W_const
  have hs := gram_symm (w := 2) (K := LambdaField) b20W
  have hb : boardW 5 (antiT K) jtSeries = boardW 5 K jtSeries := by
    unfold boardW wOf; rw [Operators.antiT_antiT]; ring
  have hgK : gram 2 (boardW 5 K jtSeries) = gram 2 b20W := gram_congr hgram
  have hgK0 : gram 2 (boardW 5 (antiT K) jtSeries) = gram 2 b20W := by rw [hb, hgK]
  have ta := child_turn_head (w := 2) (p := 3) (s := 5) rfl hK.1 h0Y hlY hcut hcut
  have h0' : (0 : Fin (5 + 1)) ∉ IY.map Fin.revPerm.toEmbedding := by
    intro hm; rw [mem_map_rev, Fin.rev_zero] at hm; exact hlY hm
  have hl' : Fin.last 5 ∉ CY.map Fin.revPerm.toEmbedding := by
    intro hm; rw [mem_map_rev, Fin.rev_last] at hm; exact h0Y hm
  have tb := child_turn_head (w := 2) (p := 3) (s := 5) rfl (isPaddedInverse_antiT hK.1) h0' hl'
    hcutT hcutT
  rw [Operators.antiT_antiT] at tb
  rw [hgK] at ta
  rw [hgK0] at tb
  refine ⟨?_, ?_⟩
  · rw [b20G_window_heads_turn O₂ O₂.r_pos hK]
    change adj (gram 2 b20W) (Operators.blk (projOp 5 K jtSeries) 3 3 (2 + 1)) =
      Operators.blk (projOp 5 (antiT K) jtSeries) 0 0 (2 + 1)
    rw [tb, adj_adj hG hs]
  · rw [b20G_T_minus O₂ O₂.r_pos hK]
    exact ta.symm

/-- **`eq:pivot` at the first internal head of the mate.** -/
theorem b20Mate_pivot :
    Vz ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) 1 ∧
      ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) ⟨1, by omega⟩ =
        -(PB 3 3 (2 + 1) 0 ⟨1, by omega⟩ - PM 3 3 (2 + 1) 0 ⟨1, by omega⟩) := by
  obtain ⟨O₂, -⟩ := b20Mate_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := b20G_childBoard_exists O₂ O₂.r_pos
  have hp := b20_hpaired hK
  obtain ⟨hAm, hTm⟩ := b20Mate_end_heads hK
  obtain ⟨hhead, -⟩ := b20G_window_heads O₂ O₂.r_pos hK
  have hTp := b20G_T_plus O₂ O₂.r_pos hK
  obtain ⟨-, -, hcornerP⟩ := b20Mate_terminal_enter.choose_spec
  obtain ⟨cP, hcP⟩ := matrix_form_of_free b20W_const (PB 3 3 (2 + 1) - PB 18 18 (2 + 1))
    (fun x hx => by rw [Matrix.sub_mulVec, b20_hfree x hx, sub_self])
  obtain ⟨cM, hcM⟩ := matrix_form_of_free b20W_const (PM 3 3 (2 + 1) - PM 18 18 (2 + 1))
    (fun x hx => by rw [Matrix.sub_mulVec, b20Mate_hfree_minus x hx, sub_self])
  obtain ⟨tc3, tc18⟩ := b20Mate_turn_corners
  have fP : ∀ j, PB 3 3 (2 + 1) 0 j = PB 18 18 (2 + 1) 0 j := fun j =>
    first_row_of_free b20W_const (PB 3 3 (2 + 1)) (PB 18 18 (2 + 1)) cP hcP hcornerP j
  have fM : ∀ j, PM 3 3 (2 + 1) 0 j = PM 18 18 (2 + 1) 0 j := fun j =>
    first_row_of_free b20W_const (PM 3 3 (2 + 1)) (PM 18 18 (2 + 1)) cM hcM
      (by rw [show Fin.last 2 = 2 from rfl, tc3, tc18]) j
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hA1 : (b20E K hp).A 1 = PB 0 0 (2 + 1) := by simp [b20E, hhead]
  have hAm' : (b20E K hp).A (-1) = PM 0 0 (2 + 1) := by simp [b20E, hne, hAm]
  have hT1 : (b20E K hp).T 1 = PB 18 18 (2 + 1) := by simp [b20E, hTp]
  have hTm' : (b20E K hp).T (-1) = PM 18 18 (2 + 1) := by simp [b20E, hne, hTm]
  have hr0 : ∀ j : Fin (2 + 1), 1 < (j : ℕ) →
      (fun (σ : ℤˣ) (j : Fin (2 + 1)) => (b20E K hp).T σ 0 j) 1 j -
        (fun (σ : ℤˣ) (j : Fin (2 + 1)) => (b20E K hp).T σ 0 j) (-1) j = 0 := by
    intro j hj
    have : j = Fin.last 2 := by ext; simp; omega
    subst this
    simp only [hT1, hTm']
    rw [show Fin.last 2 = 2 from rfl, tc18, show (0 : LambdaField) = 0 from rfl]
    have := b20Mate_terminal_corner
    rw [show Fin.last 2 = 2 from rfl] at this
    rw [this, sub_zero]
  obtain ⟨p0, pc⟩ := pivot_of_first_rows b20W_const (b20E K hp)
    (fun σ j => (b20E K hp).T σ 0 j) (fun _ _ => rfl) (d := 1) (c := 1) (by norm_num) hr0
  rw [hA1, hAm'] at p0 pc
  refine ⟨p0, ?_⟩
  rw [pc]
  simp only [hT1, hTm']
  rw [← fP, ← fM]

end SkewRestorationClock.Cell
