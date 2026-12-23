/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardExt.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowBlocks
import SkewRestorationClock.Ribbon.PoleBound

/-!
# The bordered system: the column `0` as a block of its own

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): `U_B(0) = 1` and `V_B` vanishes at the proper rows.

For a square system `M u = -g` (the forcing is the column `0`, `g_r = h_r`), put the column `0`
as an extra index `none`: the bordered matrix has `1` at `(none, none)`, `g` below it, and `M` on
`Option α`; the bordered unknown is `(1, u)` and solves the bordered system with forcing the unit
vector at `none`.  The bordered matrix is lower block triangular for `blk none = 0`,
`blk (some c) = blk c + 1`, and its inverse is explicit (`extInv`).  The left seat of the first
color block is then the index `none` and `window_relation_blocks` applies uniformly.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators Matrix

section Ext

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The bordered matrix. -/
noncomputable def extMat (M : Matrix α α Lambda) (g : α → Lambda) : Matrix (Option α) (Option α) Lambda :=
  fun r c => match r, c with
    | none, none => 1
    | none, some _ => 0
    | some r, none => g r
    | some r, some c => M r c

/-- The bordered inverse. -/
def extInv {K : Type*} [Ring K] (Ls : Matrix α α K) (u : α → K) :
    Matrix (Option α) (Option α) K :=
  fun r c => match r, c with
    | none, none => 1
    | none, some _ => 0
    | some c, none => u c
    | some c, some r => Ls c r

/-- The bordered block function. -/
def extBlk (blk : α → ℕ) : Option α → ℕ
  | none => 0
  | some c => blk c + 1

/-- The bordered unknown. -/
def extU {K : Type*} [Zero K] [One K] (u : α → K) : Option α → K
  | none => 1
  | some c => u c

/-- The bordered forcing. -/
def extF {K : Type*} [Zero K] [One K] : Option α → K
  | none => 1
  | some _ => 0

theorem extMat_lower (M : Matrix α α Lambda) (g : α → Lambda) (blk : α → ℕ)
    (hlow : ∀ r c, blk r < blk c → M r c = 0) :
    ∀ r c, extBlk blk r < extBlk blk c → extMat M g r c = 0 := by
  intro r c h
  cases r with
  | none =>
    cases c with
    | none => simp [extBlk] at h
    | some c => simp [extMat]
  | some r =>
    cases c with
    | none => simp [extBlk] at h
    | some c => exact hlow r c (by simpa [extBlk] using h)

theorem ext_solve (φ : Lambda →+* LambdaField) (M : Matrix α α Lambda) (g : α → Lambda)
    (u : α → LambdaField) (hsolve : ∀ r, ∑ c, φ (M r c) * u c = -φ (g r)) :
    ∀ r, ∑ c, φ (extMat M g r c) * extU u c = extF r := by
  intro r
  rw [Fintype.sum_option]
  cases r with
  | none => simp [extMat, extU, extF]
  | some r =>
    simp only [extMat, extU, extF]
    rw [hsolve r]; ring

theorem ext_inv {K : Type*} [Field K] (φ : Lambda →+* K) (M : Matrix α α Lambda) (g : α → Lambda)
    (Ls : Matrix α α K) (u : α → K) (hM : M.map φ * Ls = 1)
    (hsolve : ∀ r, ∑ c, φ (M r c) * u c = -φ (g r)) :
    (extMat M g).map φ * extInv Ls u = 1 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.map_apply, Fintype.sum_option, Matrix.one_apply]
  cases r with
  | none =>
    cases c <;> simp [extMat, extInv]
  | some r =>
    cases c with
    | none => simp [extMat, extInv, hsolve r]
    | some c =>
      simp only [extMat, extInv, reduceCtorEq, if_false, mul_zero, zero_add, Option.some.injEq]
      have := congrFun (congrFun hM r) c
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at this
      exact this

theorem extInv_lower {K : Type*} [Ring K] (Ls : Matrix α α K) (u : α → K) (blk : α → ℕ)
    (hlow : ∀ c r, blk c < blk r → Ls c r = 0) :
    ∀ c r, extBlk blk c < extBlk blk r → extInv Ls u c r = 0 := by
  intro c r h
  cases c with
  | none =>
    cases r with
    | none => simp [extBlk] at h
    | some r => simp [extInv]
  | some c =>
    cases r with
    | none => simp [extBlk] at h
    | some r => exact hlow c r (by simpa [extBlk] using h)


/-- The determinant of the bordered block `k + 1` is that of the block `k`. -/
theorem extMat_det_succ (M : Matrix α α Lambda) (g : α → Lambda) (blk : α → ℕ) (k : ℕ) :
    ((extMat M g).toSquareBlock (extBlk blk) (k + 1)).det = (M.toSquareBlock blk k).det := by
  classical
  let F : {c // blk c = k} ≃ {x : Option α // extBlk blk x = k + 1} :=
    Equiv.ofBijective (fun c => ⟨some c.1, by simp [extBlk, c.2]⟩)
      ⟨fun x y h => Subtype.ext (Option.some.inj (congrArg Subtype.val h)), fun x => by
        obtain ⟨x, hx⟩ := x
        cases x with
        | none => simp [extBlk] at hx
        | some c => exact ⟨⟨c, by simpa [extBlk] using hx⟩, rfl⟩⟩
  rw [← Matrix.det_submatrix_equiv_self F]
  congr 1

/-- The bordered block `0` is the single index `none`, with determinant `1`. -/
theorem extMat_det_zero (M : Matrix α α Lambda) (g : α → Lambda) (blk : α → ℕ) :
    ((extMat M g).toSquareBlock (extBlk blk) 0).det = 1 := by
  classical
  letI : Unique {x : Option α // extBlk blk x = 0} :=
    { default := ⟨none, rfl⟩
      uniq := fun x => by
        obtain ⟨x, hx⟩ := x
        cases x with
        | none => rfl
        | some c => simp [extBlk] at hx }
  rw [Matrix.det_unique]
  show extMat M g none none = 1
  rfl

end Ext

end SkewRestorationClock.Ribbon
