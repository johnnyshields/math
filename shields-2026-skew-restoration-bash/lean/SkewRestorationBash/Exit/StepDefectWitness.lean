/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleStepData

/-!
# A run with a nonzero strictly lower defect

`RunNodeData.upper_zero` concludes that the diagonal and the upper triangle of `A₁ (s+i) − F₁`
vanish.  For blocks of size `2` the strictly lower entry is the whole remaining freedom, and this
file gives a run of `RunNodeData` with `A₁ (s+1) − F₁ = E₁₀ ≠ 0`.  The equations of the run
(`hNode`, `hEdge`, `hSelf`, `h₀`, `h₁`) therefore do not force the node blocks to equal the
reference below the diagonal, and `upper_zero` cannot be strengthened to `A₁ = F₁`.

The data are not blocks of an actual board: the nodes are chosen to satisfy the equations, with
`F₁ = F₂ = 0`, `A₂ = −A₁` and zero connections.  The witness shows that the hypotheses are
satisfiable at nonzero defect; it does not produce them from a diagram.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewAreaInduction

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- The single lower-left unit of size two. -/
noncomputable def subdiagonalUnit : Matrix (Fin 2) (Fin 2) (OtherField c.top) :=
  Matrix.of ![![0, 0], ![1, 0]]

/-- The nodes: `A₁` is `subdiagonalUnit` at the middle node and `0` elsewhere. -/
noncomputable def nonconstantNode (i : ℕ) : Matrix (Fin 2) (Fin 2) (OtherField c.top) :=
  if i = 1 then subdiagonalUnit c else 0

private theorem toeplitzLower_upper {K : Type*} [CommRing K] (a : ℕ → K) :
    Shields.toeplitzLower a 2 0 1 = 0 := by
  simp

private theorem trace_subdiagonalUnit_sq (T : Matrix (Fin 2) (Fin 2) (OtherField c.top))
    (hT : T 0 1 = 0) : Matrix.trace (T * subdiagonalUnit c * T * subdiagonalUnit c) = 0 := by
  simp [subdiagonalUnit, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hT]

/-- **A run of two-by-two blocks with nonzero defect at the middle node.** -/
noncomputable def RunNodeData.nonconstant : RunNodeData c 2 where
  A₁ := nonconstantNode c
  A₂ := fun i => -nonconstantNode c i
  F₁ := 0
  F₂ := 0
  s := 0
  L := 2
  τ := fun q r => if q = r then 1 else 0
  hτ0 := fun q _ r hr => by simp [Nat.ne_of_gt hr]
  hτq := fun q _ => by simp
  W₁ := fun _ => 0
  W₂ := fun _ => 0
  V₁ := fun _ => 0
  V₂ := fun _ => 0
  hW₁ := fun q _ => Commute.zero_right _
  hW₂ := fun q _ => Commute.zero_right _
  hV₁ := fun q _ => Commute.zero_right _
  hV₂ := fun q _ => Commute.zero_right _
  hNode := fun i _ => by simp
  hEdge := fun q _ i hi => by
    interval_cases i <;> simp [pathEdge, nonconstantNode]
  hSelf := fun q _ i hi => by
    interval_cases i
    · simp [tracePair, nonconstantNode]
    · simp only [tracePair, nonconstantNode, ite_true, zero_add, Matrix.mul_neg, Matrix.neg_mul,
        neg_neg]
      rw [trace_subdiagonalUnit_sq c _ (toeplitzLower_upper _)]
      simp
    · simp [tracePair, nonconstantNode]
  h₀ := by simp [nonconstantNode]
  h₁ := by simp [nonconstantNode]

/-- The defect of the witness at the middle node is nonzero: its strictly lower entry is `1`. -/
theorem RunNodeData.nonconstant_defect_ne_zero :
    (RunNodeData.nonconstant c).A₁ ((RunNodeData.nonconstant c).s + 1) ≠
      (RunNodeData.nonconstant c).F₁ := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [RunNodeData.nonconstant, nonconstantNode, subdiagonalUnit] at this

/-- The conclusion of the run holds for the witness, as it must, and the nonzero entry is the
strictly lower one. -/
theorem RunNodeData.nonconstant_lower_entry :
    ((RunNodeData.nonconstant c).A₁ ((RunNodeData.nonconstant c).s + 1) -
      (RunNodeData.nonconstant c).F₁) 1 0 = 1 := by
  simp [RunNodeData.nonconstant, nonconstantNode, subdiagonalUnit]

end SkewRestorationBash
