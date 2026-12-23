/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastPrivateBirth
import SkewRestorationBash.Exit.AllEastLink
import SkewRestorationBash.Exit.AllEastExit
import SkewRestorationBash.Exit.AllEastMarkedGradientWitness

/-!
# The private stationarity of the all-east mate, with no premise

`ordinary_private_stationary_of_bias` takes any gradient `d` with `c_1 + c_{M-1} = 2 d`.  Taking `d`
to be the average of the first-row connection differences at the two outer strides makes the bias a
definition, and `all_east_private_excluded` supplies the exclusion at its greatest nonzero index
(the terminal span, where the placed indicator of the terminal prime of the mate changes).  So
`AllEastPrivateInput` holds at every all-east entrance.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **`AllEastPrivateInput`, with no premise.** -/
theorem all_east_private_input : AllEastPrivateInput := by
  classical
  intro H χ s₀ N hE
  have hE' := hE
  obtain ⟨hχ, hH, hEq, hI, hW, hHH, hph, hshort, hNF, hNH, -, hae⟩ := hE'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hHTop := (oneTailOriginalRead H hH hNH false).top
  obtain ⟨hM, hw0, hpw, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  refine ordinary_private_stationary_of_bias hω hp hph hχ.1.1 hI hM hH hEq hNF hNH
    (privateAvgGradient χ H hH hNH) ?_
    (all_east_private_excluded hχ hW hHH hI hph hshort hF hNF hFTop hH hEq hNH hHTop hae)
  intro q hq
  simp only [privateAvgGradient]
  ring

/-- **`all_east_private_input` applied to the concrete chart.** -/
theorem allEast_private_input_witness : True := by
  obtain ⟨s₀, hE⟩ := allEast_entrance
  have _ := all_east_private_input allEastF allEastChart s₀ 10 hE
  trivial

end SkewRestorationBash
