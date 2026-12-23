/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Statements.Reductions
import SkewAreaInduction.JointInduction

/-!
# `thm:fiber` and `cor:two-slot-criterion` with one named input

Formalizes `shields-2026-skew-restoration-clock.tex`, «The prescribed marked fiber» (`sec:fiber`,
`thm:fiber`, `cor:two-slot-criterion`).

The named input is `RootedKeyByTopology`: rooted-key invariance at area `n` from the lower joint
package `J(n-1)`.  `thmFiber_of_inputs` and `corTwoSlotCriterion_of_inputs'` state the two
results from `ThmPitch` and that input.  `rootedKeyByTopology_of_succ` reduces the input to the
statement of the area induction development, `K_{m+1}` from `J(m)`, in that development's own
vocabulary (`SkewAreaInduction.KeyInvarianceAt`, `SkewAreaInduction.JointPackage`).
-/

namespace SkewRestorationClock

open SkewGluing

/-- **`thm:fiber`**: the prescribed marked fiber is the entire connected Schur class, from
`thm:pitch` and rooted-key invariance by topology. -/
theorem thmFiber_of_inputs (hP : ThmPitch) (hK : RootedKeyByTopology) : ThmFiber :=
  thmFiber_iff_contained.mpr (thmFiberContained_of_thmPitch hP hK)

/-- **`cor:two-slot-criterion`**, from `thm:pitch` and rooted-key invariance by topology. -/
theorem corTwoSlotCriterion_of_inputs' (hP : ThmPitch) (hK : RootedKeyByTopology) :
    CorTwoSlotCriterion :=
  corTwoSlotCriterion_of_inputs hP hK

/-- The lower joint package `J(n-1)` of this tree is the joint package `J(n-1)` of the area
induction development, for `n ≥ 1`. -/
theorem jointPackage_of_lower {n : ℕ} (hn : 1 ≤ n) (hJ : LowerJointPackage n) :
    SkewAreaInduction.JointPackage (n - 1) := by
  obtain ⟨hTR, hK⟩ := hJ
  refine ⟨?_, ?_⟩
  · intro F G hF hG hs hc hno
    exact hTR F G hF hG (by omega) hs.symm hno
  · intro F G hF hG hs hc hF' hG' χ χ' hχ hχ'
    exact hK F.card (by omega) F G hF hG rfl hs.symm hF' hG' χ χ' hχ hχ'

/-- Rooted-key invariance at area `n` in the area induction development is rooted-key invariance
at area `n` of this tree. -/
theorem keyInvarianceAt_of_areaInduction {n : ℕ} (h : SkewAreaInduction.KeyInvarianceAt n) :
    KeyInvarianceAt n :=
  fun F H hF hH hn hs hF' hH' χ χ' hχ hχ' => h F H hF hH hs.symm hn hF' hH' χ χ' hχ hχ'

/-- **Rooted-key invariance by topology from `K_{m+1}` given `J(m)`** of the area induction
development. -/
theorem rootedKeyByTopology_of_succ
    (hK : ∀ m : ℕ, SkewAreaInduction.JointPackage m → SkewAreaInduction.KeyInvarianceAt (m + 1)) :
    RootedKeyByTopology := by
  intro n hn hJ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact keyInvarianceAt_of_areaInduction (hK m (jointPackage_of_lower hn hJ))

end SkewRestorationClock
