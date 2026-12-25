/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateGradeThreeWrap

/-! Defects at the actual unequal test and input sites of a grade-three post solve. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Grids
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Clocks.StripRows SkewExistenceAyb.Forces SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Shifted SkewExistenceAyb.History
open PowerSeries (coeff)

/-- Read a finite vector by its own coordinate, returning zero beyond its cut.
This extends the solved vector only, not the diagram or its mask. -/
noncomputable def postDefectRead {n : ℕ} (x : Fin (n + 1) → HField) (j : ℕ) : HField :=
  if h : j ≤ n then x ⟨j, by omega⟩ else 0

private theorem read_at {n : ℕ} (x : Fin (n + 1) → HField) (k : Fin (n + 1)) :
    postDefectRead x k.val = x k := by
  rw [postDefectRead, dite_eq_left (Nat.le_of_lt_succ k.isLt)]

private theorem post_solve_support {n : ℕ} (B : WeakMask n) (g : Fin (n + 1) → HField)
    (j : Fin (n + 1)) (h : j ∉ B.S) : (B.inverse *ᵥ g) j = 0 := by
  unfold mulVec dotProduct
  apply sum_eq_zero
  intro p _
  have z : B.inverse j p = 0 := by by_contra nz; exact h (B.isPaddedInverse.support _ _ nz).1
  change B.inverse j p * g p = 0
  rw [z, zero_mul]

private theorem post_solve_test {n : ℕ} (B : WeakMask n) (g : Fin (n + 1) → HField)
    (j : Fin (n + 1)) (h : j ∈ B.P) :
    (heatSquare n *ᵥ (B.inverse *ᵥ g)) j = g j := by
  rw [mulVec_mulVec]
  change (∑ p, (heatSquare n * B.inverse) j p * g p) = g j
  rw [sum_eq_single j]
  · rw [B.isPaddedInverse.right j h j h, ite_eq_left rfl, one_mul]
  · intro p _ pn
    by_cases hp : p ∈ B.P
    · rw [B.isPaddedInverse.right j h p hp, ite_eq_right pn.symm, zero_mul]
    · have z : (heatSquare n * B.inverse) j p = 0 := by
        rw [mul_apply]
        apply sum_eq_zero
        intro k _
        have z' : B.inverse k p = 0 := by by_contra nz; exact hp (B.isPaddedInverse.support _ _ nz).2
        rw [z', mul_zero]
      rw [z, zero_mul]
  · simp

/-- On a shared fitted test the causal heat sees the same zero-extended
opposite solve, even if the two post masks have different lengths. -/
private theorem read_heat {m n : ℕ} (x : Fin (n + 1) → HField)
    (j : Fin (m + 1)) (k : Fin (n + 1)) (jk : j.val = k.val) :
    (heatSquare m *ᵥ (fun i => postDefectRead x i.val)) j = (heatSquare n *ᵥ x) k := by
  classical
  let M := univ.filter (fun i : Fin (m + 1) => i.val ≤ j.val)
  let N := univ.filter (fun i : Fin (n + 1) => i.val ≤ k.val)
  change (∑ i, heatSquare m j i * postDefectRead x i.val) = ∑ i, heatSquare n k i * x i
  rw [← sum_subset (show M ⊆ univ from subset_univ _) (fun i _ hi => ?_),
    ← sum_subset (show N ⊆ univ from subset_univ _) (fun i _ hi => ?_)]
  · let f (i : Fin (m + 1)) : Fin (n + 1) :=
      if h : i.val ≤ k.val then ⟨i.val, by have := k.isLt; omega⟩ else 0
    have fv (i : Fin (m + 1)) (hi : i ∈ M) : (f i).val = i.val := by
      have h := (mem_filter.mp hi).2
      dsimp only [f]
      rw [dite_eq_left (by omega)]
    refine sum_of_injOn f (fun a ha b hb e => ?_) (fun i hi => ?_) (fun i hi no => ?_) (fun i hi => ?_)
    · exact Fin.ext ((fv a ha).symm.trans ((congrArg Fin.val e).trans (fv b hb)))
    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hi).2; rw [fv i hi]; omega⟩
    · have le := (mem_filter.mp hi).2
      let p : Fin (m + 1) := ⟨i.val, by have := j.isLt; omega⟩
      have pm : p ∈ M := mem_filter.mpr ⟨mem_univ _, by change i.val ≤ j.val; omega⟩
      exact False.elim (no ⟨p, pm, Fin.ext (fv p pm)⟩)
    · have eq := fv i hi
      have e : heatSquare m j i = heatSquare n k (f i) := by
        rw [heatSquare_apply, heatSquare_apply, jk, eq]
      rw [e, ← eq, read_at]
  · have gt : k.val < i.val := by
      by_contra h
      exact hi (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    rw [heatSquare_lower _ _ (Fin.lt_def.mpr gt), zero_mul]
  · have gt : j.val < i.val := by
      by_contra h
      exact hi (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    rw [heatSquare_lower _ _ (Fin.lt_def.mpr gt), zero_mul]

/-- The component of a trial defect is measured by the test residual of the
trial and its input leakage. Shared sites cost zero; the rows are not
identified by cancelling coefficients of the units. -/
theorem final_grade_three_post_trial_defect {n : ℕ} (B : WeakMask n)
    (g x : Fin (n + 1) → HField) (i : Fin (n + 1)) :
    (B.inverse *ᵥ g) i - x i =
      ∑ j : Fin (n + 1),
        (B.inverse i j * (g j - (heatSquare n *ᵥ x) j) +
          if j ∈ B.S then 0 else ((B.inverse * heatSquare n) i j - if i = j then 1 else 0) * x j) := by
  classical
  let A := B.inverse * heatSquare n
  have first : (∑ j, B.inverse i j * (g j - (heatSquare n *ᵥ x) j)) =
      (B.inverse *ᵥ g) i - (A *ᵥ x) i := by
    change (B.inverse *ᵥ (g - heatSquare n *ᵥ x)) i = _
    rw [mulVec_sub, Pi.sub_apply, mulVec_mulVec]
  have second : (∑ j, if j ∈ B.S then 0 else (A i j - if i = j then 1 else 0) * x j) =
      (A *ᵥ x) i - x i := by
    have id : (∑ j : Fin (n + 1), (if i = j then (1 : HField) else 0) * x j) = x i := by
      simp [ite_mul]
    rw [← id, show (A *ᵥ x) i = ∑ j, A i j * x j from rfl, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ B.S
    · rw [ite_eq_left hj]
      by_cases hi : i ∈ B.S
      · rw [show A i j = _ from B.isPaddedInverse.left i hi j hj, sub_self]
      · have row : A i j = 0 := by
          unfold A
          rw [mul_apply]
          exact sum_eq_zero fun k _ => by
            have z : B.inverse i k = 0 := by by_contra nz; exact hi (B.isPaddedInverse.support _ _ nz).1
            rw [z, zero_mul]
        have ij : i ≠ j := fun e => hi (e.symm ▸ hj)
        rw [row, ite_eq_right ij, zero_mul, sub_self]
    · rw [ite_eq_right hj, sub_mul]
  rw [sum_add_distrib, first, second]
  ring

/-- The contribution at one actual post coordinate to the difference of the
first response rows. The trial is the other genuine solve on the same
scalar-corrected load, read by its own width. -/
noncomputable def gradeThreePostDefectAt {m n : ℕ} (B : WeakMask m) (Q : WeakMask n)
    (g : ℕ → HField) (j : Fin (m + 1)) : HField :=
  let x : Fin (m + 1) → HField := fun i => postDefectRead (Q.inverse *ᵥ fun k => g k.val) i.val
  B.inverse 0 j * (g j.val - (heatSquare m *ᵥ x) j) +
    if j ∈ B.S then 0 else ((B.inverse * heatSquare m) 0 j - if (0 : Fin (m + 1)) = j then 1 else 0) * x j

/-- The scalar-aware first-row residual is an actual sum of charges, not a
new matching-mask hypothesis. -/
theorem final_grade_three_post_defect_sum {m n : ℕ} (B : WeakMask m) (Q : WeakMask n)
    (g : ℕ → HField) :
    ((B.inverse *ᵥ fun j => g j.val) 0 - (Q.inverse *ᵥ fun j => g j.val) 0) =
      ∑ j, gradeThreePostDefectAt B Q g j := by
  let X := Q.inverse *ᵥ fun j => g j.val
  have z : postDefectRead X (0 : Fin (m + 1)).val = X 0 := read_at X 0
  change (B.inverse *ᵥ fun j => g j.val) 0 - X 0 = _
  rw [← z]
  exact final_grade_three_post_trial_defect B (fun j => g j.val) (fun j => postDefectRead X j.val) 0

/-- At a common bit site both possible charges are zero. The conclusion
needs no identity of any of the later supports or tests. -/
theorem final_grade_three_post_defect_common {m n : ℕ} (B : WeakMask m) (Q : WeakMask n)
    (g : ℕ → HField) (j : Fin (m + 1)) (k : Fin (n + 1)) (index : j.val = k.val)
    (input : j ∈ B.S ↔ k ∈ Q.S) (test : j ∈ B.P ↔ k ∈ Q.P) :
    gradeThreePostDefectAt B Q g j = 0 := by
  classical
  unfold gradeThreePostDefectAt
  dsimp only
  have ht : B.inverse 0 j *
      (g j.val - (heatSquare m *ᵥ fun i => postDefectRead (Q.inverse *ᵥ fun i => g i.val) i.val) j) = 0 := by
    by_cases h : j ∈ B.P
    · rw [read_heat _ j k index, post_solve_test Q _ k (test.mp h), index, sub_self, mul_zero]
    · have z : B.inverse 0 j = 0 := by by_contra nz; exact h (B.isPaddedInverse.support _ _ nz).2
      rw [z, zero_mul]
  rw [ht, zero_add]
  by_cases h : j ∈ B.S
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, index, read_at, post_solve_support Q _ k (fun hk => h (input.mpr hk)), mul_zero]

/-- The exact test heat and input amplitude that can be charged at a
shared post coordinate. If the disputed bit has the other orientation,
interchange the two solves. -/
theorem final_grade_three_post_defect_at_measured {m n : ℕ} (B : WeakMask m) (Q : WeakMask n)
    (g : ℕ → HField) (j : Fin (m + 1)) (k : Fin (n + 1)) (index : j.val = k.val) :
    let x := Q.inverse *ᵥ fun i => g i.val
    gradeThreePostDefectAt B Q g j =
      (if j ∈ B.P ∧ k ∉ Q.P then B.inverse 0 j * (g j.val - (heatSquare n *ᵥ x) k) else 0) +
        if j ∉ B.S ∧ k ∈ Q.S then
          ((B.inverse * heatSquare m) 0 j - if (0 : Fin (m + 1)) = j then 1 else 0) * x k else 0 := by
  classical
  dsimp only [gradeThreePostDefectAt]
  rw [read_heat _ j k index, index, read_at]
  congr 1
  · by_cases hb : j ∈ B.P
    · by_cases hq : k ∈ Q.P
      · rw [post_solve_test Q _ k hq, sub_self, mul_zero, ite_eq_right (fun h => h.2 hq)]
      · rw [ite_eq_left ⟨hb, hq⟩]
    · have z : B.inverse 0 j = 0 := by by_contra nz; exact hb (B.isPaddedInverse.support _ _ nz).2
      rw [z, zero_mul, ite_eq_right (fun h => hb h.1)]
  · by_cases hb : j ∈ B.S
    · rw [ite_eq_left hb, ite_eq_right (fun h => h.1 hb)]
    · by_cases hq : k ∈ Q.S
      · rw [ite_eq_right hb, ite_eq_left (show j ∉ B.S ∧ k ∈ Q.S from ⟨hb, hq⟩)]
      · rw [ite_eq_right hb, ite_eq_right (show ¬ (j ∉ B.S ∧ k ∈ Q.S) from fun h => hq h.2),
          post_solve_support Q _ k hq, mul_zero]

/-- Put the old and new windows at their actual origins. The first unequal
word coordinate starts the defect sum: every earlier summand vanishes,
although the inverse first rows need not agree before that coordinate.
Later unequal sites are retained, not discarded. -/
theorem final_grade_three_post_defect_first {F A : Diagram} {a b m n : ℕ}
    (B : WeakMask m) (Q : WeakMask n)
    (BS : B.S = gapS F a m) (BP : B.P = gapP F a m)
    (QS : Q.S = gapS A b n) (QP : Q.P = gapP A b n)
    (fitF : a + m ≤ span F) (fitA : b + n ≤ span A)
    (ne : ∃ r, r ≤ m ∧ r ≤ n ∧
      (wordX F (a + r) ≠ wordX A (b + r) ∨ wordY F (a + r) ≠ wordY A (b + r)))
    (g : ℕ → HField) :
    ∃ r ≤ m, r ≤ n ∧
      (wordX F (a + r) ≠ wordX A (b + r) ∨ wordY F (a + r) ≠ wordY A (b + r)) ∧
      (∀ j < r, wordX F (a + j) = wordX A (b + j) ∧ wordY F (a + j) = wordY A (b + j)) ∧
      ((B.inverse *ᵥ fun j => g j.val) 0 - (Q.inverse *ᵥ fun j => g j.val) 0) =
        ∑ j ∈ univ.filter (fun j : Fin (m + 1) => r ≤ j.val), gradeThreePostDefectAt B Q g j := by
  classical
  let r := Nat.find ne
  obtain ⟨rm, rn, bad⟩ := Nat.find_spec ne
  have pre (j : ℕ) (jr : j < r) :
      wordX F (a + j) = wordX A (b + j) ∧ wordY F (a + j) = wordY A (b + j) := by
    have h := Nat.find_min ne jr
    push Not at h
    exact h (by omega) (by omega)
  refine ⟨r, rm, rn, bad, pre, ?_⟩
  rw [final_grade_three_post_defect_sum]
  symm
  refine sum_subset (subset_univ _) fun j _ hj => ?_
  have jr : j.val < r := by simpa using hj
  let k : Fin (n + 1) := ⟨j.val, by omega⟩
  obtain ⟨x, y⟩ := pre j.val jr
  apply final_grade_three_post_defect_common B Q g j k rfl
  · rw [BS, QS]
    have y₁ : a + j.val ≤ span F := by omega
    have y₂ : b + j.val ≤ span A := by omega
    simp [gapS, boundaryY, k, y₁, y₂, y]
  · rw [BP, QP]
    have x₁ : a + j.val ≤ span F := by omega
    have x₂ : b + j.val ≤ span A := by omega
    simp [gapP, boundaryX, k, x₁, x₂, x]

/-- In particular no post defect is charged when neither genuine post piece
starts with an input. The pieces can otherwise differ arbitrarily. -/
theorem final_grade_three_post_defect_no_first_input {m n : ℕ} (B : WeakMask m) (Q : WeakMask n)
    (g : ℕ → HField) (hb : (0 : Fin (m + 1)) ∉ B.S) (hq : (0 : Fin (n + 1)) ∉ Q.S) :
    (∑ j, gradeThreePostDefectAt B Q g j) = 0 := by
  rw [← final_grade_three_post_defect_sum, post_solve_support B _ _ hb,
    post_solve_support Q _ _ hq, sub_self]

/-- The common load at local position `j`, including the actual scalar
from the neutral solve. Only the displayed indices of the inverse unit
are used. -/
noncomputable def gradeThreePostCorrectedLoad {w : ℕ} (M : WeakMask w)
    (V : PowerSeries HField) (t : HField) (j : ℕ) : HField :=
  coeff (j + 3) V⁻¹ -
    ∑ x : Fin (w + 1), coeff (j + (w + 2 - x.val)) hS * gradeThreeTailVector M V x -
      t * coeff (j + 1) hS

/-- The charged definite residual is neutral minus actual on one heading. -/
theorem final_grade_three_post_scalar_defect_sum {w m n : ℕ} (M : WeakMask w)
    (B : WeakMask m) (Q : WeakMask n) (U V : PowerSeries HField) (t : HField)
    (cancel : (B.inverse *ᵥ gradeThreeScalarHeat m) 0 = coeff 1 U⁻¹) :
    gradeThreeFiniteResponse M Q U V + t *
        ((Q.inverse *ᵥ gradeThreeScalarHeat n) 0 - coeff 1 U⁻¹) -
        gradeThreeFiniteResponse M B U V =
      ∑ j, gradeThreePostDefectAt B Q (gradeThreePostCorrectedLoad M V t) j := by
  rw [← final_grade_three_post_defect_sum]
  have eq (q : ℕ) :
      ((fun k : Fin (q + 1) => coeff (k.val + 3) V⁻¹ -
        ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS * gradeThreeTailVector M V x) -
          t • gradeThreeScalarHeat q) =
        (fun k => gradeThreePostCorrectedLoad M V t k.val) := by
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gradeThreeScalarHeat, gradeThreePostCorrectedLoad]
  simpa only [eq] using final_grade_three_wrap_post_defect M B Q U V t cancel

/-- In the opposed difference the measured charge sums subtract. Cancellation
needs their equality, not vanishing of either individual defect or matching
of either pair of masks. -/
theorem final_grade_three_post_coupled_defect {w₁ w₂ m₁ m₂ n₁ n₂ : ℕ}
    (M₁ : WeakMask w₁) (M₂ : WeakMask w₂)
    (B₁ : WeakMask m₁) (B₂ : WeakMask m₂) (Q₁ : WeakMask n₁) (Q₂ : WeakMask n₂)
    (U₁ V₁ U₂ V₂ : PowerSeries HField) (t₁ t₂ : HField)
    (c₁ : (B₁.inverse *ᵥ gradeThreeScalarHeat m₁) 0 = coeff 1 U₁⁻¹)
    (c₂ : (B₂.inverse *ᵥ gradeThreeScalarHeat m₂) 0 = coeff 1 U₂⁻¹) :
    let actual₁ := gradeThreeFiniteResponse M₁ B₁ U₁ V₁
    let actual₂ := gradeThreeFiniteResponse M₂ B₂ U₂ V₂
    let neutral₁ := gradeThreeFiniteResponse M₁ Q₁ U₁ V₁ + t₁ *
      ((Q₁.inverse *ᵥ gradeThreeScalarHeat n₁) 0 - coeff 1 U₁⁻¹)
    let neutral₂ := gradeThreeFiniteResponse M₂ Q₂ U₂ V₂ + t₂ *
      ((Q₂.inverse *ᵥ gradeThreeScalarHeat n₂) 0 - coeff 1 U₂⁻¹)
    (neutral₂ - neutral₁) - (actual₂ - actual₁) =
      (∑ j, gradeThreePostDefectAt B₂ Q₂ (gradeThreePostCorrectedLoad M₂ V₂ t₂) j) -
        ∑ j, gradeThreePostDefectAt B₁ Q₁ (gradeThreePostCorrectedLoad M₁ V₁ t₁) j := by
  dsimp only
  linear_combination final_grade_three_post_scalar_defect_sum M₂ B₂ Q₂ U₂ V₂ t₂ c₂ -
    final_grade_three_post_scalar_defect_sum M₁ B₁ Q₁ U₁ V₁ t₁ c₁

/-- The corrected load is the physical load at `e+1+j` with incoming column
`e-2`. In the closing-port case both preceding cuts are genuine. No part of
the other post phase is used in this read. -/
theorem final_grade_three_post_measured_load {A : Diagram} {N e a w n : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (a0 : 0 < a) (w1 : 1 ≤ w) (ends : a + w + 1 = e)
    (before : IsCut A (a - 1)) (preStop : IsCut A (a + w)) (fit : e + 1 + n < N) :
    let y : Fin (N + 1) := ⟨e - 2, by omega⟩
    let M := gapMask hA a0 before preStop
    let t := gradeThreeBack hA hN (by omega : e + 1 ≤ N) 1
    ∀ j : Fin (n + 1),
      gapLoad hA hN (e + 1) n fit (kernelLoad hA y) j =
        gradeThreePostCorrectedLoad M (rightUnit hA) t j.val := by
  dsimp only
  intro j
  have jf := j.isLt
  have ef : e + 1 ≤ N := by omega
  let y : Fin (N + 1) := ⟨e - 2, by omega⟩
  have direct : kernelLoad hA y ⟨e + 1 + j.val, by omega⟩ =
      coeff (j.val + 3) (rightUnit hA)⁻¹ := by
    rw [kernelLoad_apply]
    change (if e - 2 ≤ e + 1 + j.val then
      coeff (e + 1 + j.val - (e - 2)) (rightUnit hA)⁻¹ else 0) = _
    rw [ite_eq_left (by omega), show e + 1 + j.val - (e - 2) = j.val + 3 by omega]
  have heat : (∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < e + 1),
      toep N hS ⟨e + 1 + j.val, by omega⟩ z * (lM hA hN *ᵥ kernelLoad hA y) z) =
      ∑ r ∈ Icc 1 (e + 1), coeff (j.val + r) hS * gradeThreeBack hA hN ef r := by
    unfold gradeThreeBack
    rw [← sum_before hA hN (s := e + 1) (M := e + 1) ef le_rfl y
      (fun r => coeff (j.val + r) hS)]
    apply sum_congr rfl
    intro z hz
    have lt := (mem_filter.mp hz).2
    have le : z ≤ (⟨e + 1 + j.val, by omega⟩ : Fin (N + 1)) :=
      Fin.le_def.2 (by change z.val ≤ e + 1 + j.val; omega)
    rw [toep, of_apply, ite_eq_left le, show e + 1 + j.val - z.val = j.val + (e + 1 - z.val) by omega]
  have ins : Icc 1 (e + 1) = insert 1 (Icc 2 (e + 1)) := by
    ext r
    simp only [mem_Icc, mem_insert]
    omega
  have tail := final_grade_three_tail_sum hA hN a0 w1 ends ef before preStop
    (fun r => coeff (j.val + r) hS)
  unfold gapLoad gradeThreePostCorrectedLoad
  change kernelLoad hA y _ - _ = _
  rw [direct, heat, ins, sum_insert (by simp), tail]
  ring

/-- The disputed input amplitude reads the actual neutral solved column at
the same row as the disputed test, not an inverse mask at an invented cut. -/
theorem final_grade_three_post_measured_input {A : Diagram} {N e a w n : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (a0 : 0 < a) (w1 : 1 ≤ w) (ends : a + w + 1 = e)
    (before : IsCut A (a - 1)) (preStop : IsCut A (a + w))
    (center : IsCut A e) (stop : IsCut A (e + 1 + n)) (fit : e + 1 + n < N) :
    let Q := gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop
    let M := gapMask hA a0 before preStop
    let t := gradeThreeBack hA hN (by omega : e + 1 ≤ N) 1
    let y : Fin (N + 1) := ⟨e - 2, by omega⟩
    ∀ j : Fin (n + 1),
      (Q.inverse *ᵥ fun k => gradeThreePostCorrectedLoad M (rightUnit hA) t k.val) j =
        (lM hA hN *ᵥ kernelLoad hA y) ⟨e + 1 + j.val, by have := j.isLt; omega⟩ := by
  dsimp only
  intro j
  have v := final_grade_three_post_measured_load hA hN a0 w1 ends before preStop fit
  have v' := funext v
  rw [← v']
  exact (gap_solve hA hN (by omega) (by simpa using center) stop fit _ j).symm

/-- The first disputed test is literally the unpaid heat-test equation of
the genuine neutral column at `e+1+j`, with incoming column `e-2`. The
two columns defining the preceding tape and the scalar are already paid
into the load. -/
theorem final_grade_three_post_measured_test {A : Diagram} {N e a w n : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (a0 : 0 < a) (w1 : 1 ≤ w) (ends : a + w + 1 = e)
    (before : IsCut A (a - 1)) (preStop : IsCut A (a + w))
    (center : IsCut A e) (stop : IsCut A (e + 1 + n)) (fit : e + 1 + n < N) :
    let Q := gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop
    let M := gapMask hA a0 before preStop
    let t := gradeThreeBack hA hN (by omega : e + 1 ≤ N) 1
    let g := gradeThreePostCorrectedLoad M (rightUnit hA) t
    let y : Fin (N + 1) := ⟨e - 2, by omega⟩
    ∀ j : Fin (n + 1), g j.val - (heatSquare n *ᵥ (Q.inverse *ᵥ fun k => g k.val)) j =
      kernelLoad hA y ⟨e + 1 + j.val, by have := j.isLt; omega⟩ -
        (toep N hS *ᵥ (lM hA hN *ᵥ kernelLoad hA y)) ⟨e + 1 + j.val, by have := j.isLt; omega⟩ := by
  dsimp only
  intro j
  let y : Fin (N + 1) := ⟨e - 2, by omega⟩
  let z := lM hA hN *ᵥ kernelLoad hA y
  let pos (k : Fin (n + 1)) : Fin (N + 1) := ⟨e + 1 + k.val, by have := k.isLt; omega⟩
  have pval (k : Fin (n + 1)) : (pos k).val = e + 1 + k.val := rfl
  have ji := j.isLt
  have v := final_grade_three_post_measured_load hA hN a0 w1 ends before preStop fit
  have x := final_grade_three_post_measured_input hA hN a0 w1 ends before preStop center stop fit
  rw [← v j, show (gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop).inverse *ᵥ
      (fun k => gradeThreePostCorrectedLoad (gapMask hA a0 before preStop) (rightUnit hA)
        (gradeThreeBack hA hN (by omega : e + 1 ≤ N) 1) k.val) = (fun k => z (pos k)) from funext x]
  have split : (toep N hS *ᵥ z) (pos j) =
      (∑ k ∈ univ.filter (fun k : Fin (N + 1) => k.val < e + 1), toep N hS (pos j) k * z k) +
        (heatSquare n *ᵥ fun k => z (pos k)) j := by
    unfold mulVec dotProduct
    rw [← sum_filter_add_sum_filter_not univ (fun k : Fin (N + 1) => k.val < e + 1)]
    congr 1
    symm
    refine sum_of_injOn pos (fun i _ k _ h => Fin.ext (by simpa [pval] using congrArg Fin.val h))
      (fun k _ => mem_filter.mpr ⟨mem_univ _, by rw [pval]; omega⟩)
      (fun k hk no => ?_) (fun k _ => ?_)
    · have lo := (mem_filter.mp hk).2
      have gt : (pos j).val < k.val := by
        by_contra h
        have kj : k.val ≤ (pos j).val := by omega
        rw [pval] at kj
        let k' : Fin (n + 1) := ⟨k.val - (e + 1), by omega⟩
        apply no
        refine ⟨k', mem_univ _, Fin.ext ?_⟩
        rw [pval]
        change e + 1 + (k.val - (e + 1)) = k.val
        omega
      have off := not_le.mpr (Fin.lt_def.mpr gt : pos j < k)
      change toep N hS (pos j) k * z k = 0
      rw [toep, of_apply, ite_eq_right off, zero_mul]
    · change heatSquare n j k * z (pos k) = toep N hS (pos j) (pos k) * z (pos k)
      congr 1
      rw [heatSquare_eq_toep]
      simp only [toep, of_apply, Fin.le_def, pval]
      exact if_congr (by omega) (by rw [Nat.add_sub_add_left]) rfl
  change gapLoad hA hN (e + 1) n fit (kernelLoad hA y) j -
      (heatSquare n *ᵥ fun k => z (pos k)) j =
    kernelLoad hA y (pos j) - (toep N hS *ᵥ z) (pos j)
  rw [split]
  unfold gapLoad
  ring

set_option maxHeartbeats 450000 in
/-- The scalar is measured already at the degree-two raw kernel entry, plus
the strict preceding tape. It is not a new post-mask unknown. -/
theorem final_grade_three_post_scalar_from_degree_two {A : Diagram} {N e a w : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (a0 : 0 < a) (w1 : 1 ≤ w) (ends : a + w + 1 = e)
    (before : IsCut A (a - 1)) (preStop : IsCut A (a + w)) (ef : e + 1 ≤ N) :
    let M := gapMask hA a0 before preStop
    gradeThreeBack hA hN ef 1 = -kernelEntry hA hN e (e - 2) -
      ∑ x : Fin (w + 1), coeff (w + 1 - x.val) (uS hA)⁻¹ *
        gradeThreeTailVector M (rightUnit hA) x := by
  dsimp only
  let y : Fin (N + 1) := ⟨e - 2, by omega⟩
  have col : colSol hA hN (e - 2) = lM hA hN *ᵥ kernelLoad hA y := by
    unfold colSol
    have ky : kernelLoad hA y = vec N ((rightUnit hA)⁻¹ * PowerSeries.X ^ (e - 2)) :=
      funext fun k => toep_apply_col _ k y
    rw [ky]
  have row : (toep N (uS hA)⁻¹ *ᵥ (lM hA hN *ᵥ kernelLoad hA y)) ⟨e, by omega⟩ =
      ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < e + 1),
        coeff (e + 1 - z.val - 1) (uS hA)⁻¹ * (lM hA hN *ᵥ kernelLoad hA y) z := by
    unfold mulVec dotProduct
    rw [← sum_subset (subset_univ _) (fun z _ hz => ?_)]
    · apply sum_congr rfl
      intro z hz
      have hl := (mem_filter.mp hz).2
      change toep N (uS hA)⁻¹ ⟨e, by omega⟩ z * _ = _
      have le : z ≤ (⟨e, by omega⟩ : Fin (N + 1)) := by change z.val ≤ e; omega
      rw [toep, of_apply, ite_eq_left le, show e + 1 - z.val - 1 = e - z.val by omega]
    · have hl : e < z.val := by simpa using hz
      change toep N (uS hA)⁻¹ ⟨e, by omega⟩ z * _ = 0
      have off : ¬ z ≤ (⟨e, by omega⟩ : Fin (N + 1)) := by change ¬ z.val ≤ e; omega
      rw [toep, of_apply, ite_eq_right off, zero_mul]
  rw [kernelEntry_eq hA hN (by omega) (by omega), col, row, neg_neg,
    sum_before hA hN (s := e + 1) (M := e + 1) ef le_rfl y (fun r => coeff (r - 1) (uS hA)⁻¹)]
  have ins : Icc 1 (e + 1) = insert 1 (Icc 2 (e + 1)) := by
    ext r
    simp only [mem_Icc, mem_insert]
    omega
  rw [ins, sum_insert (by simp)]
  change gradeThreeBack hA hN ef 1 =
    coeff (1 - 1) (uS hA)⁻¹ * gradeThreeBack hA hN ef 1 +
      (∑ r ∈ Icc 2 (e + 1), coeff (r - 1) (uS hA)⁻¹ * gradeThreeBack hA hN ef r) - _
  rw [show coeff (1 - 1) (uS hA)⁻¹ = 1 by
    rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      constantCoeff_uS_one, inv_one], one_mul,
    final_grade_three_tail_sum hA hN a0 w1 ends ef before preStop (fun r => coeff (r - 1) (uS hA)⁻¹)]
  have eq (x : Fin (w + 1)) : w + 2 - x.val - 1 = w + 1 - x.val := by have := x.isLt; omega
  simp only [eq, add_sub_cancel_right]

/-- On one actual heading in the closing-port branch, the signed raw gap
between the genuine neutral reference and the attached terminal entry is
exactly the sum of the disputed post-site charges. Neither word overlap
nor equality of post lengths or masks is required. -/
theorem final_grade_three_post_physical_heading_charge {F A : Diagram} {N L D e a w m n f : ℕ}
    (hF : IsConnectedSkew F) (hN : span F = N)
    (hA : IsConnectedSkew A) (hL : span A = L)
    (a0 : 0 < a) (w1 : 1 ≤ w) (ends : a + w + 1 = e)
    (before : IsCut A (a - 1)) (preStop : IsCut A (a + w))
    (center : IsCut A e) (stop : IsCut A (e + 1 + n)) (fit : e + 1 + n < L)
    (B : WeakMask m) (BS : B.S = gapS F 1 m) (BP : B.P = gapP F 1 m)
    (bf : m + 1 < N) (cf : w + 2 < f) (mf : m + 3 < f)
    (left : ∀ k < f, coeff k (uS hF)⁻¹ = coeff k (uS hA)⁻¹)
    (right : ∀ k < f, coeff k (rightUnit hF)⁻¹ = coeff k (rightUnit hA)⁻¹)
    (loaded : kernelEntry hF hN (D + 1) (D - 2) =
      gradeThreeFiniteResponse (gapMask hA a0 before preStop) B (uS hF) (rightUnit hF)) :
    let M := gapMask hA a0 before preStop
    let Q := gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop
    let t := gradeThreeBack hA hL (by omega : e + 1 ≤ L) 1
    kernelEntry hA hL (e + 1) (e - 2) - kernelEntry hF hN (D + 1) (D - 2) =
      ∑ j, gradeThreePostDefectAt B Q (gradeThreePostCorrectedLoad M (rightUnit hA) t) j := by
  dsimp only
  let M := gapMask hA a0 before preStop
  let Q := gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop
  let t := gradeThreeBack hA hL (by omega : e + 1 ≤ L) 1
  have same := final_grade_three_finite_units M B (fun k hk => left k (by omega))
    (fun k hk => right k (by omega))
  have ref := final_grade_three_wrap_loaded_at_cuts hA hL a0 w1 ends before preStop center stop fit
  have heat := final_grade_three_scalar_heat B hF (show m + 1 < span F by omega)
    (fun k hk => by rw [BS]; exact mem_filter.mpr ⟨mem_univ _, by simpa [Nat.add_comm 1] using hk⟩)
    (fun k hk => by rw [BP] at hk; simpa [Nat.add_comm 1] using (mem_filter.mp hk).2)
  have cF : coeff 1 (uS hF)⁻¹ = -uA hF 1 := by
    have inv0 : PowerSeries.constantCoeff (uS hF)⁻¹ = 1 := by
      rw [PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one]
    have eq := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (uS hF) (constantCoeff_uS hF))
    rw [PowerSeries.coeff_one_mul, inv0, constantCoeff_uS_one, mul_one,
      SkewExistenceAyb.coeff_uS, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at eq
    linear_combination eq
  have cancel : (B.inverse *ᵥ gradeThreeScalarHeat m) 0 = coeff 1 (uS hA)⁻¹ :=
    heat.trans (cF.symm.trans (left 1 (by omega)))
  rw [ref, loaded, same]
  exact final_grade_three_post_scalar_defect_sum M B Q (uS hA) (rightUnit hA) t cancel

end SkewExistenceAyb.CyclicPass
