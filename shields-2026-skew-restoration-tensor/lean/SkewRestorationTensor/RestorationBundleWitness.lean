/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.RestorationAssemblyWitness

/-!
# Instances of the conclusions of the assembly's interfaces

The conclusions of `RestorationAt`, `NonribbonNative` and the ribbon head inclusions are satisfiable
at every proper chart for the trivial mate `H = F`: the parent restores to itself, and its labeled
residues satisfy the native-slot bound.  Together with `zeroChart_restoration` (a ribbon chart with
a line inner) these show that none of the interface statements has an unsatisfiable conclusion.
The antecedents of the nonribbon interfaces (a chart with a nonribbon outer) are satisfied by
`F`, `χ` of any nonribbon chart; this module does not exhibit one.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- At the trivial mate every proper chart restores: `RestorationConclusion F χ p F`. -/
theorem restorationConclusion_self {F : Diagram} {χ : Chart} {p : ℕ} (hχ : χ.IsProperLegal)
    (hp : χ.period = p) (hch : χ.IsChartOf F) : RestorationConclusion F χ p F := by
  have hF := isConnectedSkew_of_chart hχ hch
  exact restore_of_at_most_two_slots hχ hp hch hF rfl (chart_at_most_two_slots hF hχ hch hp)

/-- At the trivial mate the native-slot bound holds. -/
theorem nativeSlots_self {F : Diagram} {χ : Chart} {p : ℕ} (hχ : χ.IsProperLegal)
    (hp : χ.period = p) (hch : χ.IsChartOf F) : NativeSlots p χ.ω.width F :=
  ⟨diagramVariesSet F p, chart_at_most_two_slots (isConnectedSkew_of_chart hχ hch) hχ hch hp,
    fun _ _ h => h⟩

end SkewRestorationTensor
