/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsThreeBandAlgebra
import SkewRestorationBash.Exit.CellsCentralEdge
import SkewRestorationBash.PureCellHeadCaller

/-!
# The three-band statement for the head windows

Definitions follow `a18local:section`.  The head window at grid `i` is the stretch
`[i p, i p + w]` of the normalized whole inverse of each of the four reads (mate, half-turned mate,
source, half-turned source).  With `L_i`, `R_i` the windows of the mate and its half-turn and
`\\bar L_i`, `\\bar R_i` those of the source and its half-turn,
"Put \\(S_i=L_i+R_i,\\ D_i=L_i-R_i\\)", `T_a = M_{z^a}` the stride shift, and `M_v` multiplication by
the series with coefficient column `v`.  This module states the pair-sum clause and the
three-band equation.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- Multiplication by the series whose coefficient column is `v`: a lower Toeplitz matrix. -/
noncomputable def connMat {w : ℕ} (v : Fin (w + 1) → CohField) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  Shields.toeplitzLower (columnCoefficients v) (w + 1)

/-- The head window of a read at grid `i`, of width `w + 1`. -/
noncomputable abbrev headWin {D : Diagram} {n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w i : ℕ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  cellsWin hT 0 p w i

/-- `S_i = \\bar S_i`: the paired sum of the head windows of the mate equals that of the source. -/
theorem cells_head_pair_sum {F H : Diagram} {n p w i : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h : i * p + 0 + (w + 1) ≤ n + 1) :
    headWin hHT p w i + headWin hHrT p w i = headWin hFT p w i + headWin hFrT p w i := by
  unfold headWin
  rw [cellsWin_pos hHT h, cellsWin_pos hHrT h, cellsWin_pos hFT h, cellsWin_pos hFrT h]
  have := original_head_diagonal_pair hF hH hwhole h hFT hFrT hHT hHrT
  dsimp only at this
  exact this

/-- The three-band equation of `a18local:three-band-equation` for the head windows at grids
`s`, `t`, `m = s + t` and the column `a`:
`D_m T_a D_t + D_m M_{D_s e_a} − M_{D_s e_a} D_t = \\bar D_m T_a \\bar D_t + \\bar D_m M_{\\bar D_s e_a}
 − M_{\\bar D_s e_a} \\bar D_t`. -/
def ThreeBandEquation {F H : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w s t : ℕ)
    (a : Fin (w + 1)) : Prop :=
  let D : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    fun i => headWin hHT p w i - headWin hHrT p w i
  let Db : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    fun i => headWin hFT p w i - headWin hFrT p w i
  let T := ordinaryStrideShift CohField (w + 1) a.val
  D (s + t) * T * D t + D (s + t) * connMat (fun k => D s k a) -
      connMat (fun k => D s k a) * D t =
    Db (s + t) * T * Db t + Db (s + t) * connMat (fun k => Db s k a) -
      connMat (fun k => Db s k a) * Db t

theorem connMat_add {w : ℕ} (v u : Fin (w + 1) → CohField) :
    connMat (v + u) = connMat v + connMat u := by
  ext i j
  simp only [connMat, Shields.toeplitzLower_apply, Matrix.add_apply, columnCoefficients]
  split_ifs <;> simp

theorem connMat_two_smul {w : ℕ} (v : Fin (w + 1) → CohField) :
    connMat ((2 : ℕ) • v) = (2 : ℕ) • connMat v := by
  have h : (2 : ℕ) • v = v + v := two_nsmul v
  rw [h, connMat_add, two_nsmul]

/-- The paired equation of a run from the three-band equation, given the pair sums at the three
grids and the vanishing of the moving connection of the deviation at the earlier grid `s`. -/
theorem three_band_edge_of_statement {F H : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w s t : ℕ)
    (a : Fin (w + 1))
    (h2 : ∀ M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField, 2 • M = 0 → M = 0)
    (hS : ∀ i ∈ [s, t, s + t],
      headWin hHT p w i + headWin hHrT p w i = headWin hFT p w i + headWin hFrT p w i)
    (hTB : ThreeBandEquation hFT hFrT hHT hHrT p w s t a)
    (hCs : connMat (fun k => (headWin hHT p w s - headWin hFT p w s) k a) = 0) :
    let Db : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
      fun i => headWin hFT p w i - headWin hFrT p w i
    pairedRiccati (ordinaryStrideShift CohField (w + 1) a.val * Db t + connMat (fun k => Db s k a))
        (Db (s + t) * ordinaryStrideShift CohField (w + 1) a.val - connMat (fun k => Db s k a))
        (ordinaryStrideShift CohField (w + 1) a.val)
        (headWin hHT p w (s + t) - headWin hFT p w (s + t))
        (headWin hHT p w t - headWin hFT p w t) = 0 := by
  intro Db
  have hD : ∀ i ∈ [s, t, s + t],
      headWin hHT p w i - headWin hHrT p w i =
        Db i + 2 • (headWin hHT p w i - headWin hFT p w i) := by
    intro i hi
    have hi' := hS i hi
    have hR : headWin hHrT p w i =
        headWin hFT p w i + headWin hFrT p w i - headWin hHT p w i := eq_sub_of_add_eq' hi'
    simp only [Db]
    rw [hR, two_nsmul]
    abel
  have hDs := hD s (by simp)
  have hDt := hD t (by simp)
  have hDm := hD (s + t) (by simp)
  have hconn : connMat (fun k => (headWin hHT p w s - headWin hHrT p w s) k a) =
      connMat (fun k => Db s k a) := by
    have hv : (fun k => (headWin hHT p w s - headWin hHrT p w s) k a) =
        (fun k => Db s k a) + (2 : ℕ) • (fun k => (headWin hHT p w s - headWin hFT p w s) k a) := by
      funext k
      have := congrFun (congrFun hDs k) a
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Pi.add_apply,
        Pi.smul_apply] at this ⊢
      exact this
    rw [hv, connMat_add, connMat_two_smul, hCs]
    simp
  have hTB' := hTB
  unfold ThreeBandEquation at hTB'
  dsimp only at hTB'
  rw [hconn, hDt, hDm] at hTB'
  exact three_band_edge h2 _ _ _ _ _ _ hTB'

end SkewRestorationBash
