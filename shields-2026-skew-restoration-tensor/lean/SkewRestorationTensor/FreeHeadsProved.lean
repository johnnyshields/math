/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.FreeHeads
import SkewRestorationTensor.RestorationProved
/-!
# Free heads are native to the mark on `K`, unconditional
Formalizes `lem:free-heads` (`subsec:marked`).  `free_heads_native` of `FreeHeads` carries the
induction hypothesis of `thm:restoration` at smaller areas as an antecedent; `thm:restoration` is
now a theorem (`RestorationProved`), so the antecedent is discharged and the statement holds at
every area of the parent, for every width (the paper states it for `w > 0`; `w = 0` is included).
Sorry-free.
-/
namespace SkewRestorationTensor
open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Domino SkewRestorationClock.Probes
  SkewRestorationClock.Grid
/-- **`lem:free-heads`.**  For a nonribbon proper chart `χ` of pitch `p` of `F`, a connected Schur
mate `H` of `F` and a free internal head `j` of `H` (no large component of `H` covers `j`), the head
lists of the closed words of `H` at `0`, `j` and `span χ.D` are the initial, neutral and terminal
lists of one cap table.

The positive-width comparison uses the closed path of exceptional heads. Restoration supplies
its induction input at smaller areas. -/
theorem free_heads_native_proved (n : ℕ)
    (F : Diagram) (χ : Chart) (p : ℕ) (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F)
    (hn : F.card = n) (hD : ¬ IsRibbon χ.D) (H : Diagram) (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur F) (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hf : ∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l))
    {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHv : H = translate v PH.cells) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C ∧
      headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 ∧
      headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) =
        slotHead cs s t R C 1 0 ∧
      (headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width j = slotHead cs s t R C 0 0 ∨
        headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width j = slotHead cs s t R C 1 1) :=
  free_heads_native n (fun m _ => pitchAt_of_restorationAt (fun q => restorationAt_proved q m))
    F χ p hχ hF hn hD H hH hS j hj1 hjM hf PH v hHv
end SkewRestorationTensor
