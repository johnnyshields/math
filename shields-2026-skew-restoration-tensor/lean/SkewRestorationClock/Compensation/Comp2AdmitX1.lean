/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2AdmitX1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairSpanIncl
import SkewRestorationClock.Cell.AdmitProfile
import SkewRestorationClock.Cell.Pair20Hfree

/-!
# The admission test at a free first head with `X_1 = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, "If `X_1 = 0`, `eq:free-first` gives the admission test") and `lem:admit-test`.

At a free first head the mate heads are `B_1^+ = A_+ + e f_1^+ + X_1` with `e_0^t X_1 = 0`.  If
`X_1 = 0` then `A_+ - B_1^+` is a first row, and `eq:free-first` (`B_1^+ x = T_+ x` on `R_0`) gives
`(A_+ - T_+) x ∈ 𝕂 e` on `R_0`: the hypothesis `π Δ_+|_{R_0} = 0` of `lem:admit-test`.  The
conclusion is the inclusion of the terminal support pair of the cell `K` in its initial pair
(`Cell.TerminalInInitial p w K`), which is what the admission of a legal mark uses; it is not
the initial inclusion `Incl w a` of `Cell.FirstHeadBetween` at the first head.

* `inKe_of_x1_zero`: the block identity.
* `terminalInInitial_of_x1_zero`: the general statement.  The heads of the mate are identified with
  those of the cell (`lem:windows`: `hA`, `hT`, `hW`), `hX` is `X_1 = 0`, `hfree` is
  `eq:free-first`.
* `pair_terminalInInitial_of_x1`: the same at the `N = 20` pair, with `hfree` from `pair_hfree`; the
  one input left is `hX`, `X_1 = 0` for the first head of `pairMate`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words Matrix PowerSeries

/-- **`X_1 = 0` and `eq:free-first` give `π (A - T)|_{R_0} = 0`.** -/
theorem inKe_of_x1_zero {w : ℕ} {A B T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {ρ : Fin (w + 1) → LambdaField}
    (hX : B - A = Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (B 0))
    (hfree : ∀ x, ρ ⬝ᵥ x = 0 → B *ᵥ x = T *ᵥ x) :
    ∀ x, ρ ⬝ᵥ x = 0 → InKe w ((A - T) *ᵥ x) := by
  intro x hx
  refine ⟨-(B 0 ⬝ᵥ x), ?_⟩
  have h1 : (A - T) *ᵥ x = (A - B) *ᵥ x + (B - T) *ᵥ x := by
    rw [← Matrix.add_mulVec]; congr 1; abel
  have h2 : (B - T) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, hfree x hx, sub_self]
  have h3 : (A - B) *ᵥ x = -(Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (B 0) *ᵥ x) := by
    rw [← neg_sub, ← hX, Matrix.neg_mulVec]
  have h4 : Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (B 0) *ᵥ x =
      (B 0 ⬝ᵥ x) • coeffVec w (1 : LambdaField⟦X⟧) := by
    ext i
    simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_comm]
  have h5 : coeffVec w (1 : LambdaField⟦X⟧) = e0 w := by
    ext i
    simp only [coeffVec_apply, e0, Pi.single_apply, coeff_one]
    by_cases h : i = 0 <;> simp [h]
  rw [h1, h2, add_zero, h3, h4, h5, neg_smul]

/-- **`lem:admit-test` at a free first head with `X_1 = 0`**: the terminal support pair of the cell
`K` is contained in its initial pair. -/
theorem terminalInInitial_of_x1_zero {n : ℕ} (K : Profile n) {M m p w b : ℕ} (hp : 0 < p)
    (hm : Prof.span K = m) (hspan : m = p + w)
    (Lm : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField)
    (LK : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hLK : LK = hm ▸ Prof.properPaddedInverse K)
    (c0 : IsCut LK (w + 1)) (cp : IsCut LK p)
    (hA : Operators.blk (projOp M Lm jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m LK jtSeries) 0 0 (w + 1))
    (hT : Operators.blk (projOp M Lm jtSeries) b b (w + 1) =
      Operators.blk (projOp m LK jtSeries) p p (w + 1))
    (hW : ∀ i, i ≤ w → coeff i (boardW m LK jtSeries) = coeff i (boardW M Lm jtSeries))
    (hX : Operators.blk (projOp M Lm jtSeries) p p (w + 1) -
        Operators.blk (projOp M Lm jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (Operators.blk (projOp M Lm jtSeries) p p (w + 1) 0))
    (hfree : ∀ x, rhoRow w (boardW M Lm jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp M Lm jtSeries) p p (w + 1) *ᵥ x =
        Operators.blk (projOp M Lm jtSeries) b b (w + 1) *ᵥ x) :
    TerminalInInitial p w K.cells := by
  subst hm
  subst hLK
  have hA' : Operators.blk (projOp M Lm jtSeries) 0 0 (w + 1) =
      headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries := hA
  have hT' : Operators.blk (projOp M Lm jtSeries) b b (w + 1) =
      headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries := hT
  have hW' : ∀ i, i ≤ w → coeff i (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) =
      coeff i (boardW M Lm jtSeries) := hW
  have c0' : IsCut (Prof.properPaddedInverse K) (w + 1) := c0
  have cp' : IsCut (Prof.properPaddedInverse K) p := cp
  have hρ : rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) =
      rhoRow w (boardW M Lm jtSeries) := by
    ext j
    simp only [rhoRow]
    exact hW' (w - j) (by omega)
  refine terminalInInitial_of_operator K hp hspan c0' cp' (fun x hx => ?_)
  rw [hρ] at hx
  have := inKe_of_x1_zero (A := Operators.blk (projOp M Lm jtSeries) 0 0 (w + 1))
    (T := Operators.blk (projOp M Lm jtSeries) b b (w + 1)) hX hfree x hx
  rw [hA', hT'] at this
  exact this

/-- **The admission test at the first head of the `N = 20` mate**, from `X_1 = 0` and the proved
`eq:free-first` (`pair_hfree`): the terminal support pair of the cell `[6, 11]` is contained in its
initial pair.  The identifications of the end heads with those of the cell are `pairG_window_heads`
and `pairG_T_plus`; the one input left is `hX`, `X_1 = 0` for the first head of `pairMate`. -/
theorem pair_terminalInInitial_of_x1
    (hX : Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧))
        (Operators.blk
          (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 3 3 (2 + 1)
          0)) :
    TerminalInInitial 3 2 pairCell.cells := by
  obtain ⟨O, -⟩ := pairMate_profileOcc
  obtain ⟨LY, CY, IY, hY⟩ := pairG_childBoard_exists O O.r_pos
  obtain ⟨hhead, hgram⟩ := pairG_window_heads O O.r_pos hY
  have hcut := pairG_childCuts O O.r_pos hY
  exact terminalInInitial_of_x1_zero pairCell (b := 18) (by norm_num) pairCell_span (by norm_num)
    (Prof.properPaddedInverse pairMate) LY (pairG_child_eq_cell O O.r_pos hY) hcut hcut
    hhead (pairG_T_plus O O.r_pos hY) (fun i hi => hgram i hi) hX
    (fun x hx => by
      have := pair_hfree x hx
      exact this)

end SkewRestorationClock.Cell
