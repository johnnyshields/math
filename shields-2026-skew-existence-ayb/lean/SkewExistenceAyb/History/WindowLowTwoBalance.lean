/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowLowRemainderTwo

/-!
# The two private first-post legs in remainder two

The anchor step is not assumed.  We retain the two actual first-cost
coefficients and all three grade-zero readings, then test the same private
exponent at a second physical grid argument.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField}

/-- The two actual private-leg charges reduce by the true skewness of `Y`
to a weighted difference among three uncompleted grade-zero readings. -/
theorem remainder_two_private_force (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s y i : ℕ} (y0 : 0 < y) (yR : y < R)
    (nvalue : n = (R - 1) * s + 1)
    (start : R - y ≤ i) (finish : i ≤ R - 1) :
    let j := R - y + (R - 1 - i)
    let b := i * s + 1
    let c := j * s + 1
    let d := (R - 1 - y) * s + 1
    firstPostLeg X Y n R s 1 b c + firstPostLeg X Y n R s 1 c ((y * s : ℕ) : ℤ) =
      postCoeff X R s 1 b * (cycleY Y n 0 c - cycleY Y n 0 d) +
      postCoeff X R s 1 c * (cycleY Y n 0 b - cycleY Y n 0 d) := by
  dsimp only
  set j := R - y + (R - 1 - i) with hj
  set b := i * s + 1 with hb
  set c := j * s + 1 with hc
  set d := (R - 1 - y) * s + 1 with hd
  have iy : R ≤ i + y := by omega
  have jr : j ≤ R - 1 := by omega
  have ysmall : y ≤ R - 1 := by omega
  have ij : i + j = R + (R - 1 - y) := by omega
  have yj : y + j = R + (R - 1 - i) := by omega
  have eqij : i * s + j * s = R * s + (R - 1 - y) * s := by
    rw [← add_mul, ij, add_mul]
  have eqyj : y * s + j * s = R * s + (R - 1 - i) * s := by
    rw [← add_mul, yj, add_mul]
  have db : (R - 1 - i) * s + i * s = (R - 1) * s := by
    rw [← add_mul, Nat.sub_add_cancel finish]
  have dy : (R - 1 - y) * s + y * s = (R - 1) * s := by
    rw [← add_mul, Nat.sub_add_cancel ysmall]
  have shiftb : (c : ℤ) + b - R * s - 1 = d := by
    have e := congrArg (fun z : ℕ => (z : ℤ)) eqij
    push_cast [hb, hc, hd] at e ⊢
    omega
  have shiftc : ((y * s : ℕ) : ℤ) + c - R * s - 1 = ((R - 1 - i) * s : ℕ) := by
    have e := congrArg (fun z : ℕ => (z : ℤ)) eqyj
    push_cast [hc] at e ⊢
    omega
  have oppd : (n : ℤ) + 0 - d = ((y * s : ℕ) : ℤ) := by
    have e := congrArg (fun z : ℕ => (z : ℤ)) dy
    have nv := congrArg (fun z : ℕ => (z : ℤ)) nvalue
    push_cast [hd] at e nv ⊢
    omega
  have oppb : (n : ℤ) + 0 - b = (((R - 1 - i) * s : ℕ) : ℤ) := by
    have e := congrArg (fun z : ℕ => (z : ℤ)) db
    have nv := congrArg (fun z : ℕ => (z : ℤ)) nvalue
    push_cast [hb] at e nv ⊢
    omega
  have skewd := cycleY_skew H 0 (d : ℤ)
  have skewb := cycleY_skew H 0 (b : ℤ)
  simp only [Nat.cast_zero, add_zero] at skewd skewb oppd oppb
  rw [oppd] at skewd
  rw [oppb] at skewb
  unfold firstPostLeg
  push_cast at shiftb shiftc skewd skewb ⊢
  rw [shiftb, shiftc, skewd, skewb]
  ring

/-- The exact scalar comparison needed for the two private terms to cancel.
This is an equivalence, not an assertion that the comparison holds. -/
theorem remainder_two_private_balance_iff
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s y i : ℕ} (y0 : 0 < y) (yR : y < R)
    (nvalue : n = (R - 1) * s + 1) (start : R - y ≤ i) (finish : i ≤ R - 1) :
    let j := R - y + (R - 1 - i)
    let b := i * s + 1
    let c := j * s + 1
    let d := (R - 1 - y) * s + 1
    firstPostLeg X Y n R s 1 b c + firstPostLeg X Y n R s 1 c ((y * s : ℕ) : ℤ) = 0 ↔
      postCoeff X R s 1 b * cycleY Y n 0 c + postCoeff X R s 1 c * cycleY Y n 0 b =
        (postCoeff X R s 1 b + postCoeff X R s 1 c) * cycleY Y n 0 d := by
  have force := remainder_two_private_force H y0 yR nvalue start finish
  dsimp only at force ⊢
  rw [force]
  constructor <;> intro e <;> linear_combination e

/-- At the genuine anchor, the missing `q`-step is equivalent to the
explicit weighted comparison of the three true leading readings. -/
theorem remainder_two_anchor_step_iff_weighted
    {Q t D q₀ p l : ℕ} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (above : Normalized (m + p) m Q p X)
    {R s i : ℕ} (s1 : 1 < s) (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (NR : N = R * s)
    (split : n + 1 = (R - 1) * s + 2)
    (grid : ∀ u u', u + u' ≤ R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s 0 1)
    (start : R - (m / s - Q / s) ≤ i) (finish : i ≤ R - 1) :
    let a := m / s
    let q := Q / s
    let y := a - q
    let j := R - y + (R - 1 - i)
    let b := i * s + 1
    let c := j * s + 1
    let d := (R - 1 - y) * s + 1
    table Y n 1 s 1 (R - a) ((i : ℤ) - q) = table Y n 1 s 1 (R - a) (i : ℤ) ↔
      postCoeff X R s 1 b * cycleY Y n 0 c + postCoeff X R s 1 c * cycleY Y n 0 b =
        (postCoeff X R s 1 b + postCoeff X R s 1 c) * cycleY Y n 0 d := by
  have s0 : 0 < s := by omega
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have y0 : 0 < m / s - Q / s := by omega
  have yR : m / s - Q / s < R := by omega
  have nvalue : n = (R - 1) * s + 1 := by omega
  have step := remainder_two_anchor_step_iff_private_balance data LD pQ lowm mN pre above s1 sp aR RP
    NR split grid first start finish
  have balance := remainder_two_private_balance_iff (arrayFacts data pre) y0 yR nvalue start finish
  exact step.trans balance

/-- A distinct actual regular test keeps the same private exponent `c`:
increase the grid argument from `ys` to `(y+1)s` and lower the other
private start from `i` to `i-1`.  Every exponent is physically fitted. -/
theorem remainder_two_neighbor_test (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s y i : ℕ} (s1 : 1 < s) (am : a * s = m) (NR : N = R * s)
    (y0 : 0 < y) (yR : y + 1 < R) (split : n + 1 = (R - 1) * s + 2)
    (start : R - y ≤ i) (finish : i ≤ R - 1)
    (grid : ∀ u u', u + u' ≤ R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s 0 1) :
    let b' := (i - 1) * s + 1
    let c := (R - y + (R - 1 - i)) * s + 1
    earlyScore X Y n a R s 1 (y + 1) b' =
      firstPostLeg X Y n R s 1 ((y + 1) * s) b' +
      firstPostLeg X Y n R s 1 b' c +
      firstPostLeg X Y n R s 1 c (((y + 1) * s : ℕ) : ℤ) := by
  have row := remainder_two_regular_equation H s1 am NR (y := y + 1) (i := i - 1)
    (by omega) yR split (by omega) (by omega) grid first
  dsimp only at row ⊢
  have same : R - (y + 1) + (R - 1 - (i - 1)) =
      R - y + (R - 1 - i) := by omega
  rw [same] at row
  exact row

/-- The two fitted coefficient tests, subtracted without erasing the grid
posts or assuming the anchor `q`-step, give this exact comparison. -/
theorem remainder_two_neighbor_comparison (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s y i : ℕ} (s1 : 1 < s) (am : a * s = m) (NR : N = R * s)
    (y0 : 0 < y) (yR : y + 1 < R) (split : n + 1 = (R - 1) * s + 2)
    (start : R - y ≤ i) (finish : i ≤ R - 1)
    (grid : ∀ u u', u + u' ≤ R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s 0 1) :
    let b := i * s + 1
    let b' := (i - 1) * s + 1
    let c := (R - y + (R - 1 - i)) * s + 1
    earlyScore X Y n a R s 1 y b - earlyScore X Y n a R s 1 (y + 1) b' =
      (firstPostLeg X Y n R s 1 (y * s) b -
        firstPostLeg X Y n R s 1 ((y + 1) * s) b') +
      (firstPostLeg X Y n R s 1 b c - firstPostLeg X Y n R s 1 b' c) +
      (firstPostLeg X Y n R s 1 c ((y * s : ℕ) : ℤ) -
        firstPostLeg X Y n R s 1 c (((y + 1) * s : ℕ) : ℤ)) := by
  have row := remainder_two_regular_equation H s1 am NR y0 (by omega) split start finish grid first
  have next := remainder_two_neighbor_test H s1 am NR y0 yR split start finish grid first
  dsimp only at row next ⊢
  rw [row, next]
  ring

/-- Local skew relations alone do not algebraically force the weighted
private balance.  This is a scalar illustration, not a diagram witness. -/
example : ∃ (B C D cb cc : ℚ), cb * (C - D) + cc * (B - D) ≠ 0 :=
  ⟨1, 0, 0, 0, 1, by norm_num⟩

end SkewExistenceAyb.History
