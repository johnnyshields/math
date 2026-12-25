/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonBlockBridge.lean (cited tensor)
import SkewRestorationTensor.RibbonObservations

/-!
# The actual polarized ribbon observable

The shifted derivative and the two low self derivatives measure the polarized trace on the
private bands of `lem:ribbon`. Both kinds of observations are read on the same finite board.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
open scoped Matrix

/-- The actual polarized edge trace from copy `i` to copy `i + d`, at displacement `v`. -/
noncomputable def ribbonPolarizedTrace {n : ℕ} (P : Profile n) (p i d v : ℕ) : LambdaField :=
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let u := (X : LambdaField⟦X⟧) ^ v
  let f := (X : LambdaField⟦X⟧) ^ (d * p) * u
  let B := actualPrivateBlock P p i
  let C := actualPrivateBlock P p (i + d)
  let T := finiteMonomialShift (K := LambdaField) (p - 1) v
  let Z := Zmat Q u (d * p) (p - 1)
  Matrix.trace (T * ((2 : LambdaField) •
    blk (matD (properDirection m f) Q) (i * p + 1 + d * p) (i * p + 1) (p - 1) -
      finiteEdge B B T Z - finiteEdge C C T Z))

private theorem intervalBoard_eq_blk {n a b w : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (he : b - a = w) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) :
    he ▸ intervalBoard hab hb X = blk X a a (w + 1) := by
  subst w
  ext i j
  change X (intervalSeat hab hb i) (intervalSeat hab hb j) = ext X (a + i.val) (a + j.val)
  exact (ext_fin X (intervalSeat hab hb i) (intervalSeat hab hb j)).symm

private theorem cast_commute_mulMat {r s : ℕ} (h : s = r) (u : LambdaField⟦X⟧)
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) LambdaField) (hc : Commute (mulMat r u) Z) :
    Commute (mulMat s u) (h.symm ▸ Z) := by
  cases h
  exact hc

private theorem cast_self_trace {r s : ℕ} (h : s = r) (u : LambdaField⟦X⟧)
    (X B : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) LambdaField)
    (hf : Matrix.trace (mulMat s u * X) =
      Matrix.trace (mulMat s u * finiteEdge B B (mulMat s u) (h.symm ▸ Z))) :
    Matrix.trace (mulMat r u * (h ▸ X)) =
      Matrix.trace (mulMat r u * finiteEdge (h ▸ B) (h ▸ B) (mulMat r u) Z) := by
  cases h
  exact hf

/-- On a physical cut block the polarized self-edge trace is an actual low monomial derivative.
This holds for the constant driver as well. -/
theorem proper_block_self_trace {n a ℓ : ℕ} (P : Profile n) (v : ℕ)
    (ha : 0 < a) (hℓ : 0 < ℓ) (hb : a + ℓ ≤ Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells (a + ℓ - 1) = 1)
    (Z : Matrix (Fin ℓ) (Fin ℓ) LambdaField)
    (comm : Commute (Tmat ((X : LambdaField⟦X⟧) ^ v) ℓ) Z) :
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let u := (X : LambdaField⟦X⟧) ^ v
    let T := Tmat u ℓ
    let B := blk Q a a ℓ
    Matrix.trace (T * blk (matD (properDirection m u) Q) a a ℓ) =
      Matrix.trace (T * finiteEdge B B T Z) := by
  cases ℓ with
  | zero => omega
  | succ w =>
    let b := a + w
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let u := (X : LambdaField⟦X⟧) ^ v
    have hab : a ≤ b := by dsimp [b]; omega
    have hbm : b < m := by dsimp [b, m]; omega
    have hbr : heightB P.cells b = 1 := by
      have he : a + (w + 1) - 1 = b := rfl
      rwa [he] at hright
    have hd : b - a = w := by simp [b]
    have hc : Commute (mulMat w u) Z := comm
    have h := proper_interval_self_trace P v ha hab hbm hleft hbr (hd.symm ▸ Z)
      (cast_commute_mulMat hd u Z hc)
    have hr := cast_self_trace hd u (intervalBoard hab hbm.le (matD (properDirection m u) Q))
      (intervalBoard hab hbm.le Q) Z h
    rw [intervalBoard_eq_blk hab hbm.le hd, intervalBoard_eq_blk hab hbm.le hd] at hr
    exact hr

private theorem block_properProjectionAt {n m : ℕ} (P : Profile n) (hP : Prof.span P = m)
    (a b ℓ : ℕ) : blk (properProjectionAt P hP) a b ℓ =
      blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a b ℓ := by
  cases hP
  rfl

/-- The two physical blocks have the same paired sum in Schur-equal profiles. -/
theorem paired_proper_blocks_eq {n n' : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (a b ℓ : ℕ) :
    let read := fun {k : ℕ} (R : Profile k) =>
      blk (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries) a b ℓ
    read P + read P.rotate = read Q + read Q.rotate := by
  have he := paired_proper_projection_at_eq P Q hs rfl (operator_span_eq_of_schur_eq P Q hs).symm
  have hb := congrArg (fun X : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField =>
    SkewRestorationClock.Operators.blk X a b ℓ) he
  simpa only [blk_add, block_properProjectionAt] using hb

end SkewRestorationTensor
