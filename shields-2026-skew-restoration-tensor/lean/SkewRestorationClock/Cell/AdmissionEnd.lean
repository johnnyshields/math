/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmissionEnd.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmissionStarts

/-!
# `prop:admission`: the end heads of the cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, l. 586-589): "Write `A_σ, T_σ` for the initial and terminal proper head projections of the
mate.  They agree with the corresponding proper heads of `K` by the two windows. [...] Apply the paired
end equalities to obtain `π(Δ_+ + Δ_-)|_{R_0} = 0`."

The end heads of `admission_of_cases` (`EndHeads`) are determined by the plus read: `A_-`, `T_-` are the
adjoints of `T_+`, `A_+` (`EndHeads.turn`).  `endHeadsOfCell` builds them from the heads `A = B_0^+`,
`T = B_1^+` of the proper board of the cell `K` itself, with the paired end equality
`π(Δ_+ + Δ_-)|_{R_0} = 0` (`Δ_- = -Δ_+^*`) as the only hypothesis.  Then the identifications `hA`, `hT`
of `admission_of_cases` ("the end heads are those of `K`") hold by construction; the windows of
`lem:windows` are what transfers the mate's end heads to the heads of `K` (`window_heads_of_sel`,
`child_turn_head`), and so what supports the paired equality of `K`.

* `endHeadsOfCell`: the end heads from `A`, `T` and the paired equality.
* `admission_of_cell_heads`: `admission_of_start_cases` with `E := endHeadsOfCell`: the inputs `E`, `hA`,
  `hT` are gone; the paired equality of the heads of `K` remains.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries Matrix

/-- **The end heads of a cell from its plus-read heads `A`, `T`.** -/
noncomputable def endHeadsOfCell {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hpaired : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      InKe w (((A - T) - adj (gram w W) (A - T)) *ᵥ x)) : EndHeads LambdaField w W where
  A σ := if σ = 1 then A else adj (gram w W) T
  T σ := if σ = 1 then T else adj (gram w W) A
  turn := by
    have hG := isUnit_det_gram (w := w) hW
    have hs := gram_symm (w := w) (K := LambdaField) W
    intro σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · have : (-1 : ℤˣ) ≠ 1 := by decide
      simp [this, adj_adj hG hs]
    · have : (-1 : ℤˣ) ≠ 1 := by decide
      simp [this]
  paired := by
    intro x hx
    have : (-1 : ℤˣ) ≠ 1 := by decide
    have h := hpaired x hx
    simp only [if_true, this, if_false]
    rw [adj_sub] at h
    convert h using 2
    abel

theorem endHeadsOfCell_A_plus {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (hp) :
    (endHeadsOfCell hW A T hp).A 1 = A := by simp [endHeadsOfCell]

theorem endHeadsOfCell_T_plus {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (hp) :
    (endHeadsOfCell hW A T hp).T 1 = T := by simp [endHeadsOfCell]

theorem boardW_const_ne {r : ℕ} (Q : Profile (r + 1)) :
    constantCoeff (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ≠ 0 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse Q
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL (Prof.properPadded_zero_notMem Q)
    (Prof.properPadded_last_notMem Q)
  have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  refine constantCoeff_wOf hH ?_ ?_
  · rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 (Prof.properPadded_zero_notMem Q))]
    exact one_ne_zero
  · rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero

/-- **`prop:admission` with the end heads of the cell**: `admission_of_start_cases` with the end heads
`E` built from the heads of the proper board of `K`; the inputs `E`, `hA`, `hT` are replaced by the
paired end equality `π(Δ_+ + Δ_-)|_{R_0} = 0` of those heads (tex l. 587-589). -/
theorem admission_of_cell_heads {n r : ℕ} (P : Profile n) (Q : Profile (r + 1)) {p w : ℕ}
    (hp : 2 ≤ p) (hw : w < p) (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (hHw : heightB Q.cells w = 1) (hHp : heightB Q.cells (p - 1) = 1)
    (hpaired : ∀ x, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries -
          headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries) -
        adj (gram w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries))
          (headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries -
            headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries)) *ᵥ x))
    (hone : ∀ σ : ℤˣ, StartsCell P p w σ → ¬ StartsCell P p w (-σ) →
      OneStartCase (endHeadsOfCell (boardW_const_ne Q) _ _ hpaired))
    (htwo : StartsCell P p w 1 → StartsCell P p w (-1) →
      TwoStartsCase (endHeadsOfCell (boardW_const_ne Q) _ _ hpaired))
    (hnone : ¬ StartsCell P p w 1 → ¬ StartsCell P p w (-1) → TerminalInInitial p w Q.cells) :
    AdmitsLegalMark p w Q.cells :=
  admission_of_start_cases P Q hp hw hconn hspan hHw hHp
    (endHeadsOfCell (boardW_const_ne Q) _ _ hpaired)
    (endHeadsOfCell_A_plus _ _ _ _) (endHeadsOfCell_T_plus _ _ _ _) hone htwo hnone

end SkewRestorationClock.Cell
