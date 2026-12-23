/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleStepData
import SkewRestorationBash.Exit.PackedStep

/-!
# The defect of a run is forced to zero when the gap board has one position

The run of `RunNodeData` concludes that the diagonal and upper triangle of `A₁ (s+i) − F₁` vanish.
The blocks have size `d + 1 = p − w − 1`, the number of positions of an open gap
(`GapStepData.hdp`).  When `p − w − 1 = 1` there is no strictly lower entry, so the conclusion is
the whole statement `A₁ (s+i) = F₁`: every node block equals the reference, and a run whose blocks
differ from the reference at some node does not exist.  A mark with `p − w − 1 = 1` therefore
exercises only the zero-defect run.  A nonzero defect needs `p − w − 1 ≥ 2`.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewAreaInduction

/-- With blocks of size one the run's conclusion says the node block equals the reference. -/
theorem RunNodeData.eq_of_size_one {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X}
    {c : SelectedCoordinate X hX} {d : ℕ} (hd : d = 0) (R : RunNodeData c (d + 1)) :
    ∀ i ≤ R.L, R.A₁ (R.s + i) = R.F₁ := by
  subst hd
  intro i hi
  ext a b
  have h := R.upper_zero c i hi a b (by have := a.isLt; have := b.isLt; omega)
  simpa [sub_eq_zero] using h

/-- The block size of a gap step is `p − w − 1`. -/
theorem GapStepData.size_eq {η : MarkedInner} {D H : Diagram} {j : ℕ} (S : GapStepData η D H j) :
    S.d + 1 = η.period.toNat - (η.width + 1) := by
  have := S.hdp
  omega

/-- On a mark of period `3` and width `1` every gap step has blocks of size one. -/
theorem GapStepData.size_zero_of_period_three {η : MarkedInner} {D H : Diagram} {j : ℕ}
    (S : GapStepData η D H j) (hper : η.period.toNat = 3) (hwid : η.width = 1) : S.d = 0 := by
  have := S.hdp
  omega

/-- On a mark of period `3` and width `1` the node block of any gap step equals its reference at
every node of its run: the defect is zero whatever the run. -/
theorem GapStepData.defect_zero_of_period_three {η : MarkedInner} {D H : Diagram} {j : ℕ}
    (S : GapStepData η D H j) (hper : η.period.toNat = 3) (hwid : η.width = 1) :
    ∀ i ≤ S.run.L, S.run.A₁ (S.run.s + i) = S.run.F₁ :=
  RunNodeData.eq_of_size_one (S.size_zero_of_period_three hper hwid) S.run

/-- **The packed instance runs at zero defect only.**  Both readings of the packed mark have
period `3` and width `1`, so their gap boards have one position and any run of a gap step on
`packedH` has node blocks equal to the reference. -/
theorem packed_step_defect_zero (S : GapStepData packedMark packedD packedH 3) :
    ∀ i ≤ S.run.L, S.run.A₁ (S.run.s + i) = S.run.F₁ :=
  S.defect_zero_of_period_three packedMark_period_toNat packedMark_width_eq

theorem packed_step_rotate_defect_zero (S : GapStepData packedMark.rotate packedD packedH 3) :
    ∀ i ≤ S.run.L, S.run.A₁ (S.run.s + i) = S.run.F₁ :=
  S.defect_zero_of_period_three (by rw [MarkedInner.period_rotate]; exact packedMark_period_toNat)
    (by rw [MarkedInner.width_rotate]; exact packedMark_width_eq)

end SkewRestorationBash
