/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqStopRot.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqBefore
import SkewRestorationClock.Cell.RotNrFinal

/-!
# The first spanning head in either read

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`prop:admission`):
"Otherwise stop at the first `k ≥ 2` with `X_k = 0` [...] A spanning pair is a stop", and "It suffices that the
first internal head in one read lie between its actual caps."

The half-turned pair `(P₁.rotate, P₂.rotate)` has as plain read the turned read of `(P₁, P₂)`:
`blk_rot_plain`, `blk_rot_turned`: the principal blocks of the proper board of `P.rotate` and of its turn are
those of the turn and of the proper board of `P`; so the plain and turned mate corners of the half-turned pair
at `j p` are the turned and plain mate corners of the original pair, and likewise for the source corners.

`stopCases_either`: for the heads `1 ≤ j < k` free, `StopCases` holds for the original pair or for the half-turned
pair.  The stop of the run is the first head `2 ≤ j < k` spanning in either read: if its plain corner is the first
nonzero one it is the stop `j₀` of the original data; if its turned corner is the first, it is the stop of the
half-turned data, whose plain read is the turned read.  No hypothesis on the turned corners is needed.  Both
alternatives may fail to hold simultaneously with the turned data only when a plain and a turned head span, and then
the earlier one is the stop (`StopCases` of the other fails at the later one).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem antiT_cast_eq {m m' : ℕ} (e : m = m') (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    antiT (e ▸ X) = e ▸ antiT X := by
  subst e; rfl

/-- The blocks of the proper board of the half-turn are those of the turn. -/
theorem blk_rot_plain {r : ℕ} (P : Profile (r + 1)) (a w : ℕ) :
    Operators.blk (Prof.properPaddedInverse P.rotate) a a (w + 1) =
      Operators.blk (antiT (Prof.properPaddedInverse P)) a a (w + 1) :=
  Compensation.blk_rotate P a w

/-- The blocks of the turn of the proper board of the half-turn are those of the proper board. -/
theorem blk_rot_turned {r : ℕ} (P : Profile (r + 1)) (a w : ℕ) :
    Operators.blk (antiT (Prof.properPaddedInverse P.rotate)) a a (w + 1) =
      Operators.blk (Prof.properPaddedInverse P) a a (w + 1) := by
  have h := Operators.properPaddedInverse_rotate P
  have h2 : Prof.properPaddedInverse P = (SkewRestorationClock.Domino.span_rotate_eq P) ▸
      antiT (Prof.properPaddedInverse P.rotate) := by
    have := congrArg antiT h
    rw [antiT_antiT, antiT_cast_eq] at this
    exact this.symm
  rw [h2]
  exact (Compensation.blk_cast _ _ a w).symm

theorem corner_rot_mate_plain {r : ℕ} (P : Profile (r + 1)) {m' : ℕ} (hm : Prof.span P.rotate = m')
    (a w : ℕ) :
    Operators.blk (castBoard P.rotate hm) a a (w + 1) =
      Operators.blk (antiT (Prof.properPaddedInverse P)) a a (w + 1) := by
  rw [blk_castBoard, blk_rot_plain]

theorem corner_rot_mate_turned {r : ℕ} (P : Profile (r + 1)) {m' : ℕ} (hm : Prof.span P.rotate = m')
    (a w : ℕ) :
    Operators.blk (antiT (castBoard P.rotate hm)) a a (w + 1) =
      Operators.blk (Prof.properPaddedInverse P) a a (w + 1) := by
  rw [blk_antiT_castBoard, blk_rot_turned]

/-- **`StopCases` for the original pair or for the half-turned pair.** -/
theorem stopCases_either {r p w M k : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) (hspan : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < w)
    (hED : FreeEnterData P₁ P₂ hspan p w M)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ CoverHead P₂ p w i ∧ ¬ CoverHead P₂ p w (M - i))
    (hkM : k ≤ M) :
    StopCases P₁ P₂ hspan p w k ∨ StopCases P₁.rotate P₂.rotate (rot_hspan hspan) p w k := by
  classical
  by_cases hT : ∃ j, 2 ≤ j ∧ j < k ∧
      Operators.blk (antiT (castBoard P₂ hspan)) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0
  swap
  · left
    refine stopCases_of_mate_corners hS hspan hw0 hED hfree hkM (fun j hj2 hjk => ?_)
    by_contra hne; exact hT ⟨j, hj2, hjk, hne⟩
  -- the first turned spanning head
  have hjt := Nat.find_spec hT
  have hmint : ∀ j, j < Nat.find hT → ¬ (2 ≤ j ∧ j < k ∧
      Operators.blk (antiT (castBoard P₂ hspan)) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0) :=
    fun j hj => Nat.find_min hT hj
  by_cases hP : ∃ j, 2 ≤ j ∧ j < k ∧
      Operators.blk (castBoard P₂ hspan) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0
  · have hjp := Nat.find_spec hP
    have hminp : ∀ j, j < Nat.find hP → ¬ (2 ≤ j ∧ j < k ∧
        Operators.blk (castBoard P₂ hspan) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0) :=
      fun j hj => Nat.find_min hP hj
    by_cases hle : Nat.find hP ≤ Nat.find hT
    · left; right
      refine ⟨Nat.find hP, hjp.1, hjp.2.1, hjp.2.2, fun j hj2 hjj => ?_⟩
      have hjk : j < k := lt_trans hjj hjp.2.1
      have hc : Operators.blk (castBoard P₂ hspan) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 := by
        by_contra hne; exact hminp j hjj ⟨hj2, hjk, hne⟩
      have hd : Operators.blk (antiT (castBoard P₂ hspan)) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 := by
        by_contra hne; exact hmint j (lt_of_lt_of_le hjj hle) ⟨hj2, hjk, hne⟩
      exact source_corners_zero_of_mate_cell hS hspan hw0 hED hfree hkM (by omega) hjk hc hd
    · right; right
      refine ⟨Nat.find hT, hjt.1, hjt.2.1, ?_, fun j hj2 hjj => ?_⟩
      · rw [corner_rot_mate_plain P₂ (rot_hspan hspan), ← blk_antiT_castBoard P₂ hspan]; exact hjt.2.2
      · have hjk : j < k := lt_trans hjj hjt.2.1
        have hjp' : j < Nat.find hP := lt_trans hjj (not_le.mp hle)
        have hc : Operators.blk (castBoard P₂ hspan) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 := by
          by_contra hne; exact hminp j hjp' ⟨hj2, hjk, hne⟩
        have hd : Operators.blk (antiT (castBoard P₂ hspan)) (j * p) (j * p) (w + 1) 0 (Fin.last w)
            = 0 := by
          by_contra hne; exact hmint j hjj ⟨hj2, hjk, hne⟩
        obtain ⟨s1, s2⟩ := source_corners_zero_of_mate_cell hS hspan hw0 hED hfree hkM (by omega) hjk hc hd
        have e1 : Operators.blk (Prof.properPaddedInverse P₁.rotate) (j * p) (j * p) (w + 1) 0
            (Fin.last w) = 0 := by rw [blk_rot_plain]; exact s2
        have e2 : Operators.blk (antiT (Prof.properPaddedInverse P₁.rotate)) (j * p) (j * p) (w + 1) 0
            (Fin.last w) = 0 := by rw [blk_rot_turned]; exact s1
        exact ⟨e1, e2⟩
  · right; right
    refine ⟨Nat.find hT, hjt.1, hjt.2.1, ?_, fun j hj2 hjj => ?_⟩
    · rw [corner_rot_mate_plain P₂ (rot_hspan hspan), ← blk_antiT_castBoard P₂ hspan]; exact hjt.2.2
    · have hjk : j < k := lt_trans hjj hjt.2.1
      have hc : Operators.blk (castBoard P₂ hspan) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 := by
        by_contra hne; exact hP ⟨j, hj2, hjk, hne⟩
      have hd : Operators.blk (antiT (castBoard P₂ hspan)) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 := by
        by_contra hne; exact hmint j hjj ⟨hj2, hjk, hne⟩
      obtain ⟨s1, s2⟩ := source_corners_zero_of_mate_cell hS hspan hw0 hED hfree hkM (by omega) hjk hc hd
      have e1 : Operators.blk (Prof.properPaddedInverse P₁.rotate) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0 := by rw [blk_rot_plain]; exact s2
      have e2 : Operators.blk (antiT (Prof.properPaddedInverse P₁.rotate)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0 := by rw [blk_rot_turned]; exact s1
      exact ⟨e1, e2⟩

end SkewRestorationClock.Cell
