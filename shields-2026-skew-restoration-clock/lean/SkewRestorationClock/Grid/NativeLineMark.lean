/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.HeadFlags
import SkewRestorationClock.Grid.CapIdentChart

/-!
# `NativeLineData` at a free head of a mate from the legal mark of its end windows

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (the line condition of a free
head).  For a legal mark `ω` of period `p` on a mate whose end windows agree with `ω.E`
(`WindowsAgree p ω.E P.cells`, span `M p + w`), `capIdentification_of_mark_bdd` produces the cap table of the two end
heads, and `nativeLineData_of_chart_cuts` turns it into `NativeLineData` for the two neutral heads of the slot.

The inputs left are the two cuts of the proper padded inverse at `w + 1` and `M p` (for a chart source with
`w + 2 ≤ p`: `Probes.chart_source_end_cuts`) and the line condition (L5) for the slot.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Compensation PowerSeries Matrix

/-- **`NativeLineData` at a free head of a mate from the legal mark of its end windows.** -/
theorem nativeLineData_of_mark_windows {r p w M j : ℕ} (P : Profile (r + 1)) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hspE : span ω.E = p + w) (hp2 : 2 ≤ p)
    (hsH : span P.cells = M * p + w) (hM : 1 ≤ M) (hwin : WindowsAgree p ω.E P.cells)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (hline : ∀ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C →
      headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1 →
      headLists (wordX P.cells) (wordY P.cells) p w M = slotHead cs s t R C 1 0 →
      ∀ L₀ L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
      IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 1 1).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 1 1).1) →
      ∃ e : LambdaField, projOpOf
        (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) -
          projOpOf L₀ jtSeries
            (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) =
          e • E0 w (jtSeries *
            unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries *
            unitU w (antiT (Operators.blk (Prof.properPaddedInverse P) (M * p) (M * p) (w + 1)))
              jtSeries)) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C ∧
      ∃ (W U : LambdaField⟦X⟧) (I T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
        constantCoeff W ≠ 0 ∧ constantCoeff U ≠ 0 ∧ constantCoeff (jtSeries * U) ≠ 0 ∧
        NativeLineData (p := p) P j W U I T (slotHead cs s t R C 0 0) (slotHead cs s t R C 1 1) := by
  obtain ⟨cs, s, t, R, C, hb, hI, hT, -⟩ := capIdentification_of_mark_bdd hω hp hspE hp2
    P.isConnectedSkew_cells hsH hM hwin
  have hspan : M * p + w = Prof.span P := by rw [← hsH]; exact Prof.span_cells
  have hpos : 0 < M * p := Nat.mul_pos (by omega) (by omega)
  exact ⟨cs, s, t, R, C, hb, nativeLineData_of_chart_cuts P hb hspan hpos hcut1 hcut2 hI hT
    (hline cs s t R C hb hI hT)⟩

end SkewRestorationClock.Grid
