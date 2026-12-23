/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.Cap

/-!
# Translation of boards and caps

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-splice`, `sc:11-two-cap`).  A literal right `11`-cap lives at absolute positions, so
translating a board `B` and its caps by the same integer translates the splice and leaves its
function unchanged.  This reduces boards that are not normalized to the normalized ones the
descent works with (`translate`, `RightCap.shift`, `schur_splice_shift`).  Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity

variable {a a' k n : ℕ}

/-- The board translated by `-c`: every flag is lowered by `c`. -/
def translate (B : BetaDiagram n) (c : ℤ) : BetaDiagram n where
  row i := B.row i - c
  col i := B.col i - c
  row_strictAnti := fun i j hij => by
    have := B.row_strictAnti hij
    beta_reduce
    omega
  col_strictAnti := fun i j hij => by
    have := B.col_strictAnti hij
    beta_reduce
    omega
  row_nonempty := fun i => by
    have := B.row_nonempty i
    beta_reduce
    omega

theorem translate_connected {B : BetaDiagram n} (hB : B.Connected) (c : ℤ) :
    (translate B c).Connected :=
  ⟨hB.1, fun i hi => by
    have := hB.2 i hi
    change B.col i - c ≤ B.row ⟨i.val + 1, hi⟩ - c
    omega⟩

theorem translate_isNorm {B : BetaDiagram (n + 1)} :
    IsNorm (translate B (B.col (Fin.last n))) := by
  change B.col (Fin.last n) - B.col (Fin.last n) = 0
  omega

theorem translate_injective {B B' : BetaDiagram n} (c : ℤ) (h : translate B c = translate B' c) :
    B = B' := by
  have hr : B.row = B'.row := funext fun i => by
    have := congrArg (fun D : BetaDiagram n => D.row i) h
    simp only [translate] at this
    omega
  have hc : B.col = B'.col := funext fun i => by
    have := congrArg (fun D : BetaDiagram n => D.col i) h
    simp only [translate] at this
    omega
  cases B with
  | mk row col r1 r2 r3 =>
    cases B' with
    | mk row' col' r1' r2' r3' =>
      simp only at hr hc
      subst hr; subst hc; rfl

/-- The cap translated by `-c`; its base is `a' = a - c`. -/
def RightCap.shift (K : RightCap a k) (c : ℤ) (a' : ℕ) (h : (a' : ℤ) = a - c) :
    RightCap a' k where
  row i := K.row i - c
  col j := K.col j - c
  row_strictAnti := fun i j hij => by
    have := K.row_strictAnti hij
    beta_reduce
    omega
  col_strictAnti := fun i j hij => by
    have := K.col_strictAnti hij
    beta_reduce
    omega
  row_gt := fun i => by
    have := K.row_gt i
    beta_reduce
    omega
  col_ge := fun j => by
    have := K.col_ge j
    beta_reduce
    omega
  nonsingular := by
    have e : betaBoard (fun i : Fin k => K.row i.succ - c) (fun j => K.col j - c) =
        betaBoard (fun i : Fin k => K.row i.succ) K.col := by
      ext i j
      simp only [betaBoard, Matrix.of_apply]
      congr 2
      ring_nf
    rw [e]
    exact K.nonsingular

@[simp] theorem RightCap.shift_terminal (K : RightCap a k) (c : ℤ) (a' : ℕ)
    (h : (a' : ℤ) = a - c) : (K.shift c a' h).terminal = K.terminal - c := rfl

/-- **Translating the board and the cap together leaves the splice function unchanged.** -/
theorem schur_splice_shift (K : RightCap a k) {B : BetaDiagram (n + 1)} (hB : B.row 0 = a)
    (c : ℤ) (a' : ℕ) (h : (a' : ℤ) = a - c) (hB' : (translate B c).row 0 = a') :
    (splice (K.shift c a' h) (translate B c) hB').schur = (splice K B hB).schur := by
  refine BetaDiagram.TranslationEquivalent.schur_eq ⟨-c, fun i => ?_, fun i => ?_⟩
  · change spliceRow _ _ i = spliceRow K B i + -c
    by_cases hi : i.val < k + 1
    · rw [spliceRow_top _ _ i hi, spliceRow_top K B i hi]
      change K.row ⟨i.val, hi⟩ - c = _
      omega
    · rw [spliceRow_bot _ _ i hi, spliceRow_bot K B i hi]
      change B.row _ - c = _
      omega
  · change spliceCol _ _ i = spliceCol K B i + -c
    by_cases hi : i.val < k
    · rw [spliceCol_top _ _ i hi, spliceCol_top K B i hi]
      change K.col ⟨i.val, hi⟩ - c = _
      omega
    · rw [spliceCol_bot _ _ i hi, spliceCol_bot K B i hi]
      change B.col _ - c = _
      omega

end SkewCoframeRigidity.OneOneSplice
