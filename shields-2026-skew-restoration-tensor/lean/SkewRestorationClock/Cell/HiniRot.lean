/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/HiniRot.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.HiniFirst
import SkewRestorationClock.Cell.RotNrFinal
import SkewRestorationClock.Grid.FreeActionPairedAuto

/-!
# The initial blocks of the half-turned pair from those of the pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`: "On the source only first-row modifications occur"; the turned read is the plain
read of the half-turn).

`HiniBlocks P₁ P₂ hspan w`: the principal blocks at the window `0` of the projections of the plain
and of the turned proper boards of the source `P₁` and of the mate `P₂` are equal.
`hiniBlocks_of_first_words` gives it from the first `w + 1` words (`hini_of_first_words`).
`hiniBlocks_rotate`: it holds for the half-turned pair `(P₁.rotate, P₂.rotate)` as well, the plain
block of a half-turn being the turned block of the profile (`properPaddedInverse_rotate`); the two
components are exchanged.  The first `w + 1` words of the half-turned pair are the reflected last
`w + 1` words of the pair and are not needed.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words

/-- The initial blocks of the plain and of the turned reads of the source and of the mate agree. -/
def HiniBlocks {n : ℕ} (P₁ P₂ : Profile n) (hspan : Prof.span P₂ = Prof.span P₁) (w : ℕ) : Prop :=
  Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) ∧
    Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
        (w + 1) =
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) 0 0 (w + 1)

/-- **`HiniBlocks` from the first `w + 1` words.** -/
theorem hiniBlocks_of_first_words {r : ℕ} (P₁ P₂ : Profile (r + 1)) {w : ℕ}
    (hS : P₁.schur = P₂.schur) (hspan : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < Prof.span P₁)
    (hw : w ≤ Prof.span P₁) (cF : IsCut (Prof.properPaddedInverse P₁) (w + 1))
    (cH : IsCut (castBoard P₂ hspan) (w + 1)) (hwF : FirstWords w P₁ P₂) :
    HiniBlocks P₁ P₂ hspan w :=
  hini_of_first_words P₁ P₂ hS hspan hw0 hw cF cH hwF

private theorem castBoard_cast {n : ℕ} (Q : Profile n) {n' n'' : ℕ} (h : n' = n'')
    (h1 : Prof.span Q = n') :
    (h ▸ castBoard Q h1 : Matrix (Fin (n'' + 1)) (Fin (n'' + 1)) LambdaField) =
      castBoard Q (h1.trans h) := by
  subst h; rfl

/-- **The initial blocks of the half-turned pair are those of the pair, reads exchanged.** -/
theorem hiniBlocks_rotate {n : ℕ} {P₁ P₂ : Profile n} {hspan : Prof.span P₂ = Prof.span P₁} {w : ℕ}
    (h : HiniBlocks P₁ P₂ hspan w) : HiniBlocks P₁.rotate P₂.rotate (rot_hspan hspan) w := by
  obtain ⟨hP, hM⟩ := h
  have e₁ := Domino.span_rotate_eq (P := P₁)
  have hF := properPaddedInverse_rotate P₁
  -- the plain and turned blocks of the half-turned source
  obtain ⟨a1, a2⟩ := Grid.blk_projOp_cast e₁ (Prof.properPaddedInverse P₁.rotate) 0 (w + 1)
  rw [hF] at a1 a2
  have hHR : (e₁ ▸ castBoard P₂.rotate (rot_hspan hspan) :
      Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField) =
        antiT (castBoard P₂ hspan) := by
    rw [castBoard_cast P₂.rotate e₁ (rot_hspan hspan)]
    exact (antiT_castBoard_rotate P₂ hspan _).symm
  obtain ⟨b1, b2⟩ := Grid.blk_projOp_cast e₁ (castBoard P₂.rotate (rot_hspan hspan)) 0 (w + 1)
  rw [hHR] at b1 b2
  refine ⟨?_, ?_⟩
  · rw [← a1, ← b1]; exact hM
  · rw [← a2, ← b2, antiT_antiT, antiT_antiT]; exact hP

end SkewRestorationClock.Cell
