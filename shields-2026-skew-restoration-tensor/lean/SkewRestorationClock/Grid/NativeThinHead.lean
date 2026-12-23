/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NativeThinHead.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.EnterDeviationReduced

/-!
# Native thin heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:native-pair`, `lem:last-column`): a doubly free head is native, that is,
its principal projection is the initial one up to a first-row modification.

`WindowRowsAgree LH w s`: the rows `i ≥ 1` of the principal block of `projOp m LH jtSeries` at the
window `s` equal those of the initial block (all columns).  This is `X = 0` in the notation
`B = A + e f + X` of `lem:enter`.

* `NonribbonThinReduced`: the statement of `NonribbonThinLower` in the reduced form of
  `enterDeviationLower_iff`; `nonribbonThinLower_iff_reduced` says they are equivalent.
* `NativeThinHead`: the same statement at thin heads of a nonribbon chart, with
  `WindowRowsAgree` (all columns, not only `i ≤ j`) in both readings.
  `nonribbonThinLower_of_native`: `NativeThinHead` implies `NonribbonThinLower`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries Matrix

/-- The rows `i ≥ 1` of the principal block at the window `s` equal those of the initial block. -/
def WindowRowsAgree {m : ℕ} (w s : ℕ) (LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    Prop :=
  ∀ i j : Fin (w + 1), 1 ≤ (i : ℕ) →
    blk (projOp m LH jtSeries) s s (w + 1) i j = blk (projOp m LH jtSeries) 0 0 (w + 1) i j

/-- The reduced form of `EnterDeviationLower`: the first row of the initial block being zero, the
principal and initial blocks agree on the entries `(i, j)` with `1 ≤ i ≤ j`. -/
def WindowUpperAgree {m : ℕ} (w s : ℕ) (LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    Prop :=
  (∀ j : Fin (w + 1), blk (projOp m LH jtSeries) 0 0 (w + 1) 0 j = 0) →
    ∀ i j : Fin (w + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ j →
      blk (projOp m LH jtSeries) s s (w + 1) i j = blk (projOp m LH jtSeries) 0 0 (w + 1) i j

theorem windowUpperAgree_of_rows {m : ℕ} {w s : ℕ}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (h : WindowRowsAgree w s LH) :
    WindowUpperAgree w s LH :=
  fun _ i j hi _ => h i j hi

/-- `NonribbonThinLower` with `EnterDeviationLower` replaced by the reduced form. -/
def NonribbonThinReduced : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
      WindowUpperAgree χ.ω.width (j * p) (Prof.properPaddedInverse PH) ∧
        WindowUpperAgree χ.ω.width ((M' + 1 - j) * p) (antiT (Prof.properPaddedInverse PH))

theorem nonribbonThinLower_iff_reduced : NonribbonThinLower ↔ NonribbonThinReduced := by
  unfold NonribbonThinLower NonribbonThinReduced WindowUpperAgree
  constructor
  · intro h F χ p hχ hF hD H hH hS r PH v hHeq M' hM' j hj1 hjM hth
    obtain ⟨h1, h2⟩ := h F χ p hχ hF hD H hH hS PH v hHeq hM' j hj1 hjM hth
    exact ⟨(enterDeviationLower_iff _).mp h1, (enterDeviationLower_iff _).mp h2⟩
  · intro h F χ p hχ hF hD H hH hS r PH v hHeq M' hM' j hj1 hjM hth
    obtain ⟨h1, h2⟩ := h F χ p hχ hF hD H hH hS PH v hHeq hM' j hj1 hjM hth
    exact ⟨(enterDeviationLower_iff _).mpr h1, (enterDeviationLower_iff _).mpr h2⟩

/-- **Native thin heads** (`lem:native-pair`): at every thin head of a nonribbon chart the head
block of the proper padded inverse of any connected Schur mate, in both readings, agrees with the
initial block on all rows `i ≥ 1`. -/
def NativeThinHead : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
      WindowRowsAgree χ.ω.width (j * p) (Prof.properPaddedInverse PH) ∧
        WindowRowsAgree χ.ω.width ((M' + 1 - j) * p) (antiT (Prof.properPaddedInverse PH))

theorem nonribbonThinLower_of_native (h : NativeThinHead) : NonribbonThinLower := by
  rw [nonribbonThinLower_iff_reduced]
  intro F χ p hχ hF hD H hH hS r PH v hHeq M' hM' j hj1 hjM hth
  obtain ⟨h1, h2⟩ := h F χ p hχ hF hD H hH hS PH v hHeq hM' j hj1 hjM hth
  exact ⟨windowUpperAgree_of_rows h1, windowUpperAgree_of_rows h2⟩

end SkewRestorationClock.Ribbon
