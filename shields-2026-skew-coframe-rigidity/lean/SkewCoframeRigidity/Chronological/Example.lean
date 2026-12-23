/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Chronological.Bridge

/-!
# The smallest comparison

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`): a non-vacuity witness.  The skew diagram `(2,2)/(1)` and the
straight diagram `(2,1)` have the same skew Schur function `h₁h₂ - h₃`, span `M = 3` and two
rows, and are distinct.  They are normalized connected diagrams with beta lists
`A = (3,2 | 2,0)` and `B = (3,1 | 1,0)`, so they form a `Setting`.

* `exSetting`: the comparison.
* `exSetting_colorCount_one`: for `d = 1` all colored word counts agree.
* `exCount_A`, `exCount_B`: explicit counts for `d = 1`.
* `exCount_two`: for `d = 2` the word `(0,0,2,1,2,1,3,0)` is reached by no history of the first
  diagram and by four histories of the second, so the colored counts do not agree.

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  SkewParityWord

/-- The skew diagram `(2,2)/(1)` with beta lists `(3,2 | 2,0)`. -/
def exA : BetaDiagram 2 where
  row := ![3, 2]
  col := ![2, 0]
  row_strictAnti := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  col_strictAnti := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  row_nonempty := by intro i; fin_cases i <;> simp

/-- The straight diagram `(2,1)` with beta lists `(3,1 | 1,0)`. -/
def exB : BetaDiagram 2 where
  row := ![3, 1]
  col := ![1, 0]
  row_strictAnti := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  col_strictAnti := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  row_nonempty := by intro i; fin_cases i <;> simp

theorem exA_schur_eq : exA.schur = exB.schur := by
  simp only [BetaDiagram.schur, BetaDiagram.matrix, exA, Matrix.det_fin_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Int.reduceSub, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero, sub_self, complete_zero, mul_one, exB, sub_left_inj]
  exact mul_comm _ _

/-- The comparison of `(2,2)/(1)` with `(2,1)`. -/
def exSetting : Setting 1 where
  A := exA
  B := exB
  connected_A := ⟨by decide, by intro i hi; fin_cases i <;> simp [exA] at hi ⊢⟩
  connected_B := ⟨by decide, by intro i hi; fin_cases i <;> simp [exB] at hi ⊢⟩
  normalized_A := by simp [exA]
  normalized_B := by simp [exB]
  schur_eq := exA_schur_eq

/-- The common span of the comparison is `3`.

**No consumer here:** non-vacuity witness data, the frame of the witnesses below. -/
theorem exSetting_M : exSetting.M = 3 := by
  unfold Setting.M SkewCoframeRigidity.Coframe.span
  simp [BetaDiagram.largestLabel, exSetting, exA]

/-- The first flag pair: `X = {2,3}`, `Y = {0,2}` in the frame `{0,…,3}`. -/
noncomputable abbrev exPairA : FlagPair exSetting.M 2 := pairOf exSetting exSetting.A (memA _)

/-- The second flag pair: `X = {1,3}`, `Y = {0,1}`. -/
noncomputable abbrev exPairB : FlagPair exSetting.M 2 := pairOf exSetting exSetting.B (memB _)

/-- For `d = 1` all colored word counts of the two diagrams agree. -/
theorem exSetting_colorCount_one :
    ∀ w, colorCount 1 exPairA w = colorCount 1 exPairB w :=
  (colorCount_one_iff _ _).2 fun w ↦ parity_forward _ _ (pairOf_s_eq exSetting) w

theorem exPairA_target : exPairA.target = {3, 4, 6, 7} := by
  decide +kernel

theorem exPairB_target : exPairB.target = {2, 5, 6, 7} := by
  decide +kernel

theorem exGround : ground exSetting.M = {0, 2, 4, 6} := by
  decide +kernel

/-- For `d = 1` the word `(0,0,0,0,1,1,1,0)` of departure parities is reached by `144` histories
of each diagram.

**No consumer here:** non-vacuity witness, the explicit word counts for `d = 1`. -/
theorem exCount_one :
    colorCount 1 exPairA [0, 0, 0, 0, 1, 1, 1, 0] = 144 ∧
      colorCount 1 exPairB [0, 0, 0, 0, 1, 1, 1, 0] = 144 := by
  unfold colorCount
  rw [exPairA_target, exPairB_target, exGround]
  decide +kernel

/-- For `d = 2` the word `(0,0,2,1,2,1,3,0)` of departure colors modulo `4` is reached by no
history of the first diagram and by four histories of the second: the colored counts for `d = 2`
do not agree. -/
theorem exCount_two :
    colorCount 2 exPairA [0, 0, 2, 1, 2, 1, 3, 0] = 0 ∧
      colorCount 2 exPairB [0, 0, 2, 1, 2, 1, 3, 0] = 4 := by
  unfold colorCount
  rw [exPairA_target, exPairB_target, exGround]
  decide +kernel

/-- For `d = 2` the colored counts of the two diagrams do not agree for every word.

**No consumer here:** non-vacuity witness that the equivalence of `thm:chronological-periods`
fails for `d = 2` on this comparison. -/
theorem exCount_two_ne : ¬ ∀ w, colorCount 2 exPairA w = colorCount 2 exPairB w := fun h ↦ by
  have := h [0, 0, 2, 1, 2, 1, 3, 0]
  rw [exCount_two.1, exCount_two.2] at this
  omega

/-! ## A comparison with `g = 2` -/

/-- The beta lists `(6,4 | 4,0)`. -/
def exA2 : BetaDiagram 2 where
  row := ![6, 4]
  col := ![4, 0]
  row_strictAnti := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  col_strictAnti := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  row_nonempty := by intro i; fin_cases i <;> simp

/-- The beta lists `(6,2 | 2,0)`. -/
def exB2 : BetaDiagram 2 where
  row := ![6, 2]
  col := ![2, 0]
  row_strictAnti := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  col_strictAnti := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  row_nonempty := by intro i; fin_cases i <;> simp

theorem exA2_schur_eq : exA2.schur = exB2.schur := by
  simp only [BetaDiagram.schur, BetaDiagram.matrix, exA2, Matrix.det_fin_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Int.reduceSub, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero, sub_self, complete_zero, mul_one, exB2, sub_left_inj]
  exact mul_comm _ _

/-- The comparison of the diagrams `(6,4 | 4,0)` and `(6,2 | 2,0)`, of span `6`: the shifts of the
exchange are `Σ = {2, 4, 6}` (numerically), so `g = 2`. -/
def exSetting2 : Setting 1 where
  A := exA2
  B := exB2
  connected_A := ⟨by decide, by intro i hi; fin_cases i <;> simp [exA2] at hi ⊢⟩
  connected_B := ⟨by decide, by intro i hi; fin_cases i <;> simp [exB2] at hi ⊢⟩
  normalized_A := by simp [exA2]
  normalized_B := by simp [exB2]
  schur_eq := exA2_schur_eq

noncomputable abbrev exPairA2 : FlagPair exSetting2.M 2 :=
  pairOf exSetting2 exSetting2.A (memA _)

noncomputable abbrev exPairB2 : FlagPair exSetting2.M 2 :=
  pairOf exSetting2 exSetting2.B (memB _)

theorem exPairA2_target : exPairA2.target = {3, 5, 7, 8, 11, 12, 13} := by
  decide +kernel

theorem exPairB2_target : exPairB2.target = {3, 4, 7, 9, 11, 12, 13} := by
  decide +kernel

theorem exGround2 : ground exSetting2.M = {0, 2, 4, 6, 8, 10, 12} := by
  decide +kernel

/-- For `d = 2` a word of colors modulo `4` is reached by `8` histories of each diagram of the
second comparison.

**No consumer here:** non-vacuity witness in the regime `d ∣ g` with `d > 1`. -/
theorem ex2Count_two :
    colorCount 2 exPairA2 [2, 0, 3, 0, 2, 3, 1, 2, 0, 1, 3, 2, 2, 0, 1, 0, 2] = 8 ∧
      colorCount 2 exPairB2 [2, 0, 3, 0, 2, 3, 1, 2, 0, 1, 3, 2, 2, 0, 1, 0, 2] = 8 := by
  unfold colorCount
  rw [exPairA2_target, exPairB2_target, exGround2]
  decide +kernel

/-- For `d = 4` a word of colors modulo `8` is reached by one history of the first diagram and by
none of the second: the colored counts for `d = 4` do not agree, as `4 ∤ g`.

**No consumer here:** non-vacuity witness in the regime `d ∤ g`. -/
theorem ex2Count_four :
    colorCount 4 exPairA2 [6, 0, 4, 2, 1, 5, 0, 3, 2, 4, 3, 2, 1, 2, 7, 4, 6] = 1 ∧
      colorCount 4 exPairB2 [6, 0, 4, 2, 1, 5, 0, 3, 2, 4, 3, 2, 1, 2, 7, 4, 6] = 0 := by
  unfold colorCount
  rw [exPairA2_target, exPairB2_target, exGround2]
  decide +kernel

end SkewCoframeRigidity.Chronological
