/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/LastCut/Components.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.LastCut.Arrays

/-!
# Strict components as increasing blocks

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The first differing coframe coefficient»
(`sec:fixed-caps`, `sc:shifted-cap-separation`, `sc:last-cut-difference`).

A strict component (`RowCap.Component`) is read as an increasing block, and its row-cap ratio
`R_s` is the first-column replacement ratio of the block.

Sorry-free.
-/

namespace SkewCoframeRigidity.LastCut

open SkewCofactorIndependence SkewCoframeRigidity.RowCap Matrix

/-- The one-by-one unit as a block: row and column both at zero. -/
def unitBlk : Blk 1 where
  x _ := 0
  y _ := 0
  x_lt i j hij hj := by omega
  y_lt i j hij hj := by omega
  feas _ _ := le_rfl

/-- The increasing block of a normalized connected diagram. -/
def flagsBlk {n : ℕ} (J : RowCap.Flags n) : Blk (n + 1) where
  x l := if h : l < n + 1 then J.x ⟨l, h⟩ else 0
  y l := if h : l < n + 1 then J.y ⟨l, h⟩ else 0
  x_lt i j hij hj := by
    have hi : i < n + 1 := by omega
    simpa only [hi, hj, dite_eq_left] using
      J.x_strictMono (show (⟨i, hi⟩ : Fin (n + 1)) < ⟨j, hj⟩ from hij)
  y_lt i j hij hj := by
    have hi : i < n + 1 := by omega
    simpa only [hi, hj, dite_eq_left] using
      J.y_strictMono (show (⟨i, hi⟩ : Fin (n + 1)) < ⟨j, hj⟩ from hij)
  feas i hi := by
    simpa only [hi, dite_eq_left] using (J.diag_pos ⟨i, hi⟩).le

lemma det_map_toFrac {m : ℕ} (M : Matrix (Fin m) (Fin m) CompleteRing) :
    (M.map toFrac).det = toFrac M.det := (RingHom.map_det toFrac M).symm

/-- The `x`-array of `flagsBlk` at an in-range index is the flag. -/
lemma flagsBlk_x {n : ℕ} (J : RowCap.Flags n) (l : Fin (n + 1)) : (flagsBlk J).x l = J.x l := by
  change (if h : (l : ℕ) < n + 1 then J.x ⟨l, h⟩ else 0) = _
  rw [dite_eq_left l.isLt]

lemma flagsBlk_y {n : ℕ} (J : RowCap.Flags n) (l : Fin (n + 1)) : (flagsBlk J).y l = J.y l := by
  change (if h : (l : ℕ) < n + 1 then J.y ⟨l, h⟩ else 0) = _
  rw [dite_eq_left l.isLt]

lemma flagsBlk_cap {n : ℕ} (J : RowCap.Flags n) (s : ℤ) :
    (flagsBlk J).cap s = J.ratio s := by
  have hsys : (flagsBlk J).sys = (RowCap.board J.x J.y).map toFrac := by
    ext i j
    simp [Blk.sys, RowCap.board, hh, flagsBlk_x, flagsBlk_y]
  have hcap : ((flagsBlk J).sys.updateCol 0 (fun l => hh ((flagsBlk J).x l + s))) =
      (RowCap.board J.x (RowCap.capCols J.y s)).map toFrac := by
    ext i j
    by_cases hj : j = 0
    · subst hj
      simp [RowCap.board, RowCap.capCols, hh, flagsBlk_x, J.y_zero]
    · simp [hsys, RowCap.board, RowCap.capCols, hj]
  rw [Blk.cap, hcap, hsys, RowCap.Flags.ratio, det_map_toFrac, det_map_toFrac]
  rfl

lemma unitBlk_cap (s : ℤ) : unitBlk.cap s = hh s := by
  have h1 : unitBlk.sys.det = 1 := by
    rw [Matrix.det_unique]
    simp [Blk.sys, unitBlk]
  have h2 : (unitBlk.sys.updateCol 0 (fun l => hh (unitBlk.x l + s))).det = hh s := by
    rw [Matrix.det_unique]
    simp [unitBlk]
  rw [Blk.cap, h1, h2, div_one]

end SkewCoframeRigidity.LastCut

namespace SkewCoframeRigidity.RowCap.Component

open SkewCoframeRigidity.LastCut

/-- The number of rows of the block of a component, minus one. -/
def size : Component → ℕ
  | unit => 0
  | block (n := n) _ => n

/-- The component as an increasing block. -/
def blk : (E : Component) → Blk (E.size + 1)
  | unit => unitBlk
  | block J => flagsBlk J

lemma blk_x_zero (E : Component) : E.blk.x 0 = E.firstRow := by
  cases E with
  | unit => rfl
  | block J => exact flagsBlk_x J 0

lemma blk_y_zero (E : Component) : E.blk.y 0 = 0 := by
  cases E with
  | unit => rfl
  | block J => exact (flagsBlk_y J 0).trans J.y_zero

/-- The row-cap ratio of a component is the first-column replacement ratio of its block. -/
lemma ratio_eq_cap (E : Component) (s : ℤ) : E.ratio s = E.blk.cap s := by
  cases E with
  | unit => exact (unitBlk_cap s).symm ▸ rfl
  | block J => exact (flagsBlk_cap J s).symm

end SkewCoframeRigidity.RowCap.Component
