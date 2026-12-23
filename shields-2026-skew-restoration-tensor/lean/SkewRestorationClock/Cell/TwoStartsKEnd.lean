/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsKEnd.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsKFlags
import SkewRestorationClock.Cell.SourceHeads

/-!
# End heads built from the board of `K`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`): "Write `A_σ, T_σ` for the initial and terminal proper head projections [...]
`T^σ = (A^{-σ})^*` [...] `π(Δ_+ + Δ_-)|_{R_0} = 0`."

`endHeads_of_boards`: the end heads of a board `Y` of span `s` (the heads of `Y` in the plain read
and of its turn), over any series `W` that agrees with the board series through degree `w`, form an
`EndHeads` as soon as the paired end equality holds on `R_0`; the relations `T^σ = (A^{-σ})^*` are
proved from the cuts at `w + 1` and `p` of `Y` (`child_turn_head`).
`headA_castBoard`, `headT_castBoard`, `boardW_castBoard_span`: the heads and the series of the
transported
board are those of the profile board.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Words Matrix PowerSeries Finset

theorem headA_castBoard {n : ℕ} (P : Profile n) {s : ℕ} (h : Prof.span P = s) (w : ℕ) :
    headA s w (castBoard P h) jtSeries =
      headA (Prof.span P) w (Prof.properPaddedInverse P) jtSeries := by
  subst h; rfl

theorem headT_castBoard {n : ℕ} (P : Profile n) {s : ℕ} (h : Prof.span P = s) (w p : ℕ) :
    headT s w p (castBoard P h) jtSeries =
      headT (Prof.span P) w p (Prof.properPaddedInverse P) jtSeries := by
  subst h; rfl

theorem boardW_castBoard_span {n : ℕ} (P : Profile n) {s : ℕ} (h : Prof.span P = s) :
    boardW s (castBoard P h) jtSeries =
      boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries := by
  subst h; rfl

theorem boardW_antiT_board {s : ℕ} (Y : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) :
    boardW s (antiT Y) jtSeries = boardW s Y jtSeries := by
  unfold boardW
  rw [antiT_antiT, wOf_comm]

/-- **`T^σ = (A^{-σ})^*` for the heads of a board of span `p + w` with the cuts of a cell.** -/
theorem headT_eq_adj_headA_antiT {p w s : ℕ} (hs : p + w = s)
    {Y : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s (jtSeries : LambdaField⟦X⟧)) Y CY IY)
    (h0 : (0 : Fin (s + 1)) ∉ CY) (hl : Fin.last s ∉ IY) (c1 : IsCut Y (w + 1))
    (c2 : IsCut Y p) :
    headT s w p Y jtSeries = adj (gram w (boardW s Y jtSeries)) (headA s w (antiT Y) jtSeries) := by
  have hY' := isPaddedInverse_antiT (H := (jtSeries : LambdaField⟦X⟧)) hY
  have h0' : (0 : Fin (s + 1)) ∉ IY.map Fin.revPerm.toEmbedding := by
    intro h
    rw [Finset.mem_map_equiv] at h
    exact hl (by simpa [Fin.revPerm] using h)
  have hl' : Fin.last s ∉ CY.map Fin.revPerm.toEmbedding := by
    intro h
    rw [Finset.mem_map_equiv] at h
    exact h0 (by simpa [Fin.revPerm] using h)
  have k1 : IsCut (antiT Y) (w + 1) :=
    isCut_antiT_of Y (by rw [show s + 1 - (w + 1) = p by omega]; exact c2)
  have k2 : IsCut (antiT Y) p :=
    isCut_antiT_of Y (by rw [show s + 1 - p = w + 1 by omega]; exact c1)
  have := child_turn_head hs hY' h0' hl' k1 k2
  rw [antiT_antiT, boardW_antiT_board] at this
  exact this

/-- **The end heads of a board `Y`.**  `Y` has span `p + w`, the cuts of a cell at `w + 1` and `p`,
and `W` agrees with the series of `Y` through degree `w`.  If the paired end equality holds on
`R_0`,
the heads of `Y` and of its turn are the end heads of an `EndHeads` over `W`. -/
theorem endHeads_of_boards {p w s : ℕ} (hs : p + w = s)
    {Y : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s (jtSeries : LambdaField⟦X⟧)) Y CY IY)
    (h0 : (0 : Fin (s + 1)) ∉ CY) (hl : Fin.last s ∉ IY) (c1 : IsCut Y (w + 1))
    (c2 : IsCut Y p) {W : LambdaField⟦X⟧}
    (hW : ∀ i, i ≤ w → coeff i W = coeff i (boardW s Y jtSeries))
    (hpaired : ∀ x, rhoRow w (boardW s Y jtSeries) ⬝ᵥ x = 0 →
      InKe w (((headA s w Y jtSeries - headT s w p Y jtSeries) -
        adj (gram w (boardW s Y jtSeries))
          (headA s w Y jtSeries - headT s w p Y jtSeries)) *ᵥ x)) :
    ∃ E : EndHeads LambdaField w W, E.A 1 = headA s w Y jtSeries ∧
      E.T 1 = headT s w p Y jtSeries ∧ E.A (-1) = headA s w (antiT Y) jtSeries ∧
      E.T (-1) = headT s w p (antiT Y) jtSeries := by
  have hG : gram w W = gram w (boardW s Y jtSeries) := gram_congr hW
  have hρ : rhoRow w W = rhoRow w (boardW s Y jtSeries) := rhoRow_congr hW
  have hWc : constantCoeff W ≠ 0 := by
    have h0' := hW 0 (Nat.zero_le _)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at h0'
    rw [h0']
    unfold boardW
    have hU : constantCoeff (unitU s Y jtSeries) ≠ 0 := by
      rw [Domino.constantCoeff_unitU hY h0]; exact one_ne_zero
    have hY' := isPaddedInverse_antiT (H := (jtSeries : LambdaField⟦X⟧)) hY
    have hU' : constantCoeff (unitU s (antiT Y) jtSeries) ≠ 0 := by
      rw [Domino.constantCoeff_unitU hY' (by
        intro h
        rw [Finset.mem_map_equiv] at h
        exact hl (by simpa [Fin.revPerm] using h))]
      exact one_ne_zero
    refine constantCoeff_wOf ?_ hU hU'
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hGu := isUnit_det_gram (w := w) hWc
  have hsym := gram_symm (w := w) (K := LambdaField) W
  have t1 := headT_eq_adj_headA_antiT hs hY h0 hl c1 c2
  have t2 := child_turn_head hs hY h0 hl c1 c2
  rw [← hG] at t1 t2
  have t2' : headT s w p (antiT Y) jtSeries = adj (gram w W) (headA s w Y jtSeries) := t2
  refine ⟨{ A := fun σ => if σ = 1 then headA s w Y jtSeries else headA s w (antiT Y) jtSeries
            T := fun σ => if σ = 1 then headT s w p Y jtSeries else headT s w p (antiT Y) jtSeries
            turn := ?_
            paired := ?_ }, ?_, ?_, ?_, ?_⟩
  · intro σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [if_true, show (-1 : ℤˣ) ≠ 1 by decide, if_false, neg_neg]
      exact t1
    · simp only [show (-1 : ℤˣ) ≠ 1 by decide, if_false, neg_neg, if_true]
      exact t2'
  · intro x hx
    rw [hρ] at hx
    have h := hpaired x hx
    rw [← hG, adj_sub] at h
    have e1 : adj (gram w W) (headT s w p Y jtSeries) = headA s w (antiT Y) jtSeries := by
      rw [t1, adj_adj hGu hsym]
    rw [e1, ← t2'] at h
    simp only [if_true, show (-1 : ℤˣ) ≠ 1 by decide, if_false]
    rw [show ∀ a b c d : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      a - b + (c - d) = (a - b) - (d - c) from fun a b c d => by abel]
    exact h
  all_goals simp [show (-1 : ℤˣ) ≠ 1 by decide]

end SkewRestorationClock.Cell
