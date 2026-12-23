/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymHeightCap

/-!
# The height of the half-turn of a beta board

For a normalized board of span `w`, the height of its half-turn at `k < w` is the height of the
board at `w - 1 - k`.
-/

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)

variable {n : ℕ}

theorem heightU_rotation (U : BetaDiagram (n + 1)) {w k : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hk : k < w) :
    heightU U.rotation k = heightU U (w - 1 - k) := by
  classical
  have hlab : U.largestLabel = (w : ℤ) := by
    unfold BetaDiagram.largestLabel; omega
  have hc : (Finset.univ.filter fun i : Fin (n + 1) =>
        U.rotation.col i - U.rotation.col (Fin.last n) ≤ (k : ℤ)).card =
      (Finset.univ.filter fun j : Fin (n + 1) =>
        ¬ (U.row j - U.col (Fin.last n) ≤ ((w - 1 - k : ℕ) : ℤ))).card := by
    refine Finset.card_equiv Fin.revPerm (fun i => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply,
      BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_rev]
    have : ((w - 1 - k : ℕ) : ℤ) = (w : ℤ) - 1 - k := by omega
    omega
  have hr : (Finset.univ.filter fun i : Fin (n + 1) =>
        U.rotation.row i - U.rotation.col (Fin.last n) ≤ (k : ℤ)).card =
      (Finset.univ.filter fun j : Fin (n + 1) =>
        ¬ (U.col j - U.col (Fin.last n) ≤ ((w - 1 - k : ℕ) : ℤ))).card := by
    refine Finset.card_equiv Fin.revPerm (fun i => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply,
      BetaDiagram.rotation_row, BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_rev]
    have : ((w - 1 - k : ℕ) : ℤ) = (w : ℤ) - 1 - k := by omega
    omega
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun j => U.row j - U.col (Fin.last n) ≤ ((w - 1 - k : ℕ) : ℤ))
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun j => U.col j - U.col (Fin.last n) ≤ ((w - 1 - k : ℕ) : ℤ))
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  unfold heightU
  rw [hc, hr]
  omega

open Polynomial

/-- **The two omitted slots separate at a genuine pin, over a beta board.**  Let `U` be a connected
board of span `w`.  The cap deleting column zero and row `s'` has terminal slope with least output
`kmax + 1`, and the reflected cap deleting row `w - t'` of the half-turn has least output
`w - k₀`.  If the product of the two slopes vanishes through `w`, then `t' ≤ k₀ < s'`, so
`t' < s'`, and the board that deletes row `s'` and column `t'` has nonnegative prefix charge. -/
theorem e11_assemble (U : BetaDiagram (n + 1)) (hU : U.Connected) {w s' t' k0 kmax : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hs' : (s' : ℤ) ∈ Xpos U) (hsw : s' < w)
    (ht0 : 0 < t') (htw : t' < w)
    (hsR : ((w - t' : ℕ) : ℤ) ∈ Xpos U.rotation)
    (hmax : IsGreatest {k : ℕ | k < s' ∧ heightU U k = 1} kmax)
    (hmin : IsLeast {k : ℕ | t' ≤ k ∧ heightU U k = 1} k0)
    (Bm : Matrix ↥((Ypos U).erase 0) ↥((Xpos U).erase (s' : ℤ)) (markedCapLowerField w))
    (hMBm : ordinaryCapMatrix (markedCapLowerRaw w) ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase 0) *
      Bm = 1)
    (hBMm : Bm * ordinaryCapMatrix (markedCapLowerRaw w) ((Xpos U).erase (s' : ℤ))
      ((Ypos U).erase 0) = 1)
    (Bp : Matrix ↥((Ypos U.rotation).erase 0) ↥((Xpos U.rotation).erase ((w - t' : ℕ) : ℤ))
      (markedCapLowerField w))
    (hMBp : ordinaryCapMatrix (markedCapLowerRaw w) ((Xpos U.rotation).erase ((w - t' : ℕ) : ℤ))
      ((Ypos U.rotation).erase 0) * Bp = 1)
    (hBMp : Bp * ordinaryCapMatrix (markedCapLowerRaw w)
      ((Xpos U.rotation).erase ((w - t' : ℕ) : ℤ)) ((Ypos U.rotation).erase 0) = 1)
    (hz : ∀ m ≤ w, (ordinaryTerminalSlope Bm w * ordinaryTerminalSlope Bp w).coeff m = 0) :
    t' ≤ k0 ∧ k0 < s' ∧ t' < s' ∧
      ∀ k, k < w → 0 ≤ heightU U k - (if t' ≤ k ∧ k < s' then 1 else 0) := by
  classical
  have hk0w : k0 < w := by
    by_contra h
    have h1 := hmin.1.2
    rw [heightU_eq, height_big U (by omega)] at h1
    omega
  have hpos : ∀ k, k < w → 1 ≤ heightU U k := fun k hk =>
    heightU_pos hU (by rw [← hw]; exact_mod_cast hk)
  have hlab : U.rotation.largestLabel = (w : ℤ) := by
    unfold BetaDiagram.largestLabel
    simp only [BetaDiagram.rotation_row, BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_zero]
    omega
  have hmaxR : IsGreatest {k : ℕ | k < w - t' ∧ heightU U.rotation k = 1} (w - 1 - k0) := by
    refine ⟨⟨by have := hmin.1.1; omega, ?_⟩, ?_⟩
    · rw [heightU_rotation U hw (by omega)]
      have : w - 1 - (w - 1 - k0) = k0 := by omega
      rw [this]
      exact hmin.1.2
    · intro k hk
      obtain ⟨hk1, hk2⟩ := hk
      rw [heightU_rotation U hw (by omega)] at hk2
      have := hmin.2 ⟨by omega, hk2⟩
      omega
  have hsl := e11_cap_slope_order U hU hw hs' hsw hmax Bm hMBm hBMm
  have hsr := e11_cap_slope_order U.rotation hU.rotation (w := w) (s' := w - t')
    (kmax := w - 1 - k0) (by simp only [BetaDiagram.rotation_row, BetaDiagram.rotation_col,
      Fin.rev_last, Fin.rev_zero]; omega) hsR (by omega) hmaxR Bp hMBp hBMp
  have hord : w < (kmax + 1) + (w - 1 - k0 + 1) := by
    refine least_outputs_sum_gt (a := ((ordinaryTerminalSlope Bm w : Polynomial (markedCapLowerField w)) :
        PowerSeries (markedCapLowerField w)))
      (b := ((ordinaryTerminalSlope Bp w : Polynomial (markedCapLowerField w)) :
        PowerSeries (markedCapLowerField w))) (w := w) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simpa using hsl.1 k (by omega)
    · simpa using hsl.2
    · intro k hk
      simpa using hsr.1 k (by omega)
    · simpa using hsr.2
    · intro k hk
      rw [← Polynomial.coe_mul, Polynomial.coeff_coe]
      exact hz k hk
  have hsum : (w : ℤ) < ((1 + kmax : ℕ) : ℤ) + ((w : ℤ) - (k0 : ℤ)) := by
    push_cast
    omega
  exact asym_slots_separate hmax hmin hsum hpos

/-- **The candidate zero board is weakly feasible with a square cut at `k₀`.**  Deleting the row
`s'` and the column `t'` of a connected board, with `t' ≤ k₀ < s'` and `heightU U k₀ = 1`, leaves a
board of nonnegative prefix charge and zero charge at `k₀`. -/
theorem e11_zero_board (U : BetaDiagram (n + 1)) (hU : U.Connected) {w s' t' k0 : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hs' : (s' : ℤ) ∈ Xpos U)
    (ht' : (t' : ℤ) ∈ Ypos U) (hsw : s' < w) (htk : t' ≤ k0) (hks : k0 < s')
    (hk0 : heightU U k0 = 1) :
    SkewRibbonPeriod.height ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase (t' : ℤ)) (k0 : ℤ) = 0 ∧
      ∀ l : ℤ, 0 ≤ SkewRibbonPeriod.height ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase (t' : ℤ)) l := by
  have hpos : ∀ k, k < w → 1 ≤ heightU U k := fun k hk =>
    heightU_pos hU (by rw [← hw]; exact_mod_cast hk)
  constructor
  · rw [height_erase_erase _ _ hs' ht', ← heightU_eq U k0, hk0, if_neg (by omega),
      if_pos (by omega)]
    norm_num
  · intro l
    rw [height_erase_erase _ _ hs' ht']
    by_cases hl0 : l < 0
    · rw [height_neg U hl0, if_neg (by omega), if_neg (by omega)]
      norm_num
    · by_cases hlw : (w : ℤ) ≤ l
      · rw [height_big U (by omega), if_pos (by omega), if_pos (by omega)]
        norm_num
      · have hlt : l.toNat < w := by omega
        have hl' : ((l.toNat : ℕ) : ℤ) = l := Int.toNat_of_nonneg (by omega)
        have h := hpos l.toNat hlt
        rw [← hl', ← heightU_eq U l.toNat]
        split_ifs <;> omega

/-- **The cap inverses exist** for a connected board with a row `s'` strictly below the top:
the cap that deletes column zero and row `s'` has nonnegative prefix charge, so its matrix over the
lower field is invertible. -/
theorem e11_cap_inverse_exists (U : BetaDiagram (n + 1)) (hU : U.Connected) {w s' : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hs' : (s' : ℤ) ∈ Xpos U) (hsw : s' < w) :
    ∃ B : Matrix ↥((Ypos U).erase 0) ↥((Xpos U).erase (s' : ℤ)) (markedCapLowerField w),
      B * ordinaryCapMatrix (markedCapLowerRaw w) ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase 0) = 1 ∧
      ordinaryCapMatrix (markedCapLowerRaw w) ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase 0) * B = 1 := by
  classical
  have hpos : ∀ k : ℕ, k < w → 1 ≤ heightU U k := fun k hk =>
    heightU_pos hU (by rw [← hw]; exact_mod_cast hk)
  have hfeas : ∀ l : ℤ, 0 ≤ SkewRibbonPeriod.height ((Xpos U).erase (s' : ℤ))
      ((Ypos U).erase 0) l := by
    intro l
    rw [height_erase_erase _ _ hs' (zero_mem_Ypos U)]
    by_cases hl0 : l < 0
    · rw [height_neg U hl0, if_neg (by omega), if_neg (by omega)]
      norm_num
    · by_cases hlw : (w : ℤ) ≤ l
      · rw [height_big U (by omega), if_pos (by omega), if_pos (by omega)]
        norm_num
      · have hlt : l.toNat < w := by omega
        have hl' : ((l.toNat : ℕ) : ℤ) = l := Int.toNat_of_nonneg (by omega)
        have h := hpos l.toNat hlt
        rw [← hl', ← heightU_eq U l.toNat]
        split_ifs <;> omega
  have hcard : ((Xpos U).erase (s' : ℤ)).card = ((Ypos U).erase 0).card := by
    rw [Finset.card_erase_of_mem hs', Finset.card_erase_of_mem (zero_mem_Ypos U), card_Xpos,
      card_Ypos]
  obtain ⟨B, h1, h2⟩ := lower_cap_matrix_inverse (w := w) hcard hfeas (fun r hr => by
    have h := (mem_Xpos_le U (Finset.mem_of_mem_erase hr)).2
    omega) (fun c hc => pos_of_mem_Ypos_erase U hc)
  exact ⟨B, h1, h2⟩

end SkewRestorationBash
