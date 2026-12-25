/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowLowTwoBalance

/-!
# The second true weighted test at remainder two

The neighboring grid argument is off the earlier gcd.  Its genuine test
keeps the common private leg and is reduced using only the earlier support
and low-only first-post support, without any anchor `q`-step.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField}

/-- The successor of a positive multiple of a nontrivial earlier gcd is off
that gcd. -/
theorem successor_off_earlier_gcd {L y : ℕ} (L2 : 1 < L) (dy : L ∣ y) : ¬L ∣ y + 1 := by
  intro d
  have one : L ∣ 1 := (Nat.dvd_add_right dy).1 d
  have := Nat.le_of_dvd (by omega : 0 < 1) one
  omega

/-- The actual leading anchor is an earlier-gcd multiple, as both `a` and
`q` are multiples of the original divided period. -/
theorem anchor_on_earlier_gcd
    {Q t D q₀ p l : ℕ} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    {R s : ℕ} (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (s0 : 0 < s)
    (sp : s ∣ p) :
    earlierGcd X R s (p / s) ∣ m / s - Q / s := by
  obtain ⟨P0, q0, Pq, Pa, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have LP : earlierGcd X R s (p / s) ∣ p / s := Nat.gcd_dvd_right _ _
  exact Nat.dvd_sub (LP.trans Pa) (LP.trans Pq)

/-- An off-gcd grid argument has no incidence at any earlier score. -/
theorem off_earlier_gcd_no_score {R s P x ell : ℕ}
    (off : ¬earlierGcd X R s P ∣ x) (ellR : ell < R) (xe : x ≤ ell) :
    X (x * s) ((ell - x) * s) = 0 := by
  by_contra active
  exact off (earlierGcd_dvd X ell ellR x xe active)

/-- On such an argument the real score sum contains only score `R`. -/
theorem off_earlier_gcd_terminal_score {a R s P x b v : ℕ}
    (aR : a ≤ R) (xR : x < R) (off : ¬earlierGcd X R s P ∣ x) :
    earlyScore X Y n a R s v x b =
      X (x * s) ((R - x) * s) *
        (cycleY Y n v ((b : ℤ) - ((R - x) * s : ℕ)) - cycleY Y n v b) := by
  unfold earlyScore
  rw [sum_eq_single R]
  · simp only [ite_eq_left xR, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  · intro ell hell ne
    have bounds := mem_Icc.mp hell
    by_cases xe : x < ell
    · rw [ite_eq_left xe, off_earlier_gcd_no_score off (by omega) xe.le, zero_mul]
    · rw [ite_eq_right xe]
  · intro absent
    exact (absent (mem_Icc.mpr ⟨aR, le_rfl⟩)).elim

/-- The actual successor test has only the terminal direct multiplier, no
first post at its high off-gcd grid leg, and two private first-post terms.
No period, completed joint value, or anchor-step assumption is used. -/
theorem remainder_two_neighbor_terminal_test
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s P y i : ℕ} (s1 : 1 < s) (am : a * s = m) (aR : a ≤ R) (NR : N = R * s)
    (L2 : 1 < earlierGcd X R s P) (dy : earlierGcd X R s P ∣ y)
    (y0 : 0 < y) (yR : y + 1 < R) (split : n + 1 = (R - 1) * s + 2)
    (start : R - y ≤ i) (finish : i ≤ R - 1)
    (grid : ∀ u u', u + u' ≤ R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s 0 1) (low : LowOnlyAt X N R s (earlierGcd X R s P) 1) :
    let x := y + 1
    let b' := (i - 1) * s + 1
    let c := (R - y + (R - 1 - i)) * s + 1
    X (x * s) ((R - x) * s) *
        (cycleY Y n 1 ((b' : ℤ) - ((R - x) * s : ℕ)) - cycleY Y n 1 b') =
      firstPostLeg X Y n R s 1 b' c + firstPostLeg X Y n R s 1 c ((x * s : ℕ) : ℤ) := by
  have off := successor_off_earlier_gcd L2 dy
  have Ly : earlierGcd X R s P ≤ y := Nat.le_of_dvd y0 dy
  have high : HighArg (earlierGcd X R s P) R (y + 1) := ⟨by omega, Or.inl off⟩
  have highzero := low_only_high_grid_post_zero (X := X) (γ := 0) (by omega) (by omega) s1
    (by omega) (x := y + 1) (by omega) (by omega) high low
  have row := remainder_two_neighbor_test H s1 am NR y0 yR split start finish grid first
  have terminal := off_earlier_gcd_terminal_score (X := X) (Y := Y) (n := n) (P := P)
    (a := a) (v := 1) (b := (i - 1) * s + 1) aR yR off
  dsimp only at row terminal ⊢
  rw [terminal] at row
  have highleg : firstPostLeg X Y n R s 1 ((y + 1) * s) ((i - 1) * s + 1 : ℕ) = 0 := by
    unfold firstPostLeg
    rw [highzero, zero_mul]
  rw [highleg, zero_add] at row
  exact row

/-- The second actual test supplies this weighted relation on the successor
row.  Its center `d'` and coefficient `C_b'` differ from those of the
anchor balance, and the terminal mixed increment remains explicit. -/
theorem remainder_two_neighbor_weighted
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s P y i : ℕ} (s1 : 1 < s) (am : a * s = m) (aR : a ≤ R) (NR : N = R * s)
    (L2 : 1 < earlierGcd X R s P) (dy : earlierGcd X R s P ∣ y)
    (y0 : 0 < y) (yR : y + 1 < R) (split : n + 1 = (R - 1) * s + 2)
    (start : R - y ≤ i) (finish : i ≤ R - 1)
    (grid : ∀ u u', u + u' ≤ R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s 0 1) (low : LowOnlyAt X N R s (earlierGcd X R s P) 1) :
    let x := y + 1
    let b' := (i - 1) * s + 1
    let c := (R - y + (R - 1 - i)) * s + 1
    let d' := (R - 1 - x) * s + 1
    X (x * s) ((R - x) * s) *
        (cycleY Y n 1 ((b' : ℤ) - ((R - x) * s : ℕ)) - cycleY Y n 1 b') =
      postCoeff X R s 1 b' * (cycleY Y n 0 c - cycleY Y n 0 d') +
      postCoeff X R s 1 c * (cycleY Y n 0 b' - cycleY Y n 0 d') := by
  have nvalue : n = (R - 1) * s + 1 := by omega
  have row := remainder_two_neighbor_terminal_test H s1 am aR NR L2 dy y0 yR split start finish
    grid first low
  have force := remainder_two_private_force H (y := y + 1) (i := i - 1)
    (by omega) yR nvalue (by omega) (by omega)
  have same : R - (y + 1) + (R - 1 - (i - 1)) =
      R - y + (R - 1 - i) := by omega
  dsimp only at row force ⊢
  rw [same] at force
  rw [force] at row
  exact row

/-- The first missing comparison, stated without the anchor period: at the
two actual rows the anchor-weighted force is determined by the successor
weighted force exactly when this displayed residual vanishes. -/
theorem remainder_two_weighted_transfer_iff {K : Type*} [Field K]
    (Cb Cb' Cc B B' C D D' T : K)
    (neighbor : T = Cb' * (C - D') + Cc * (B' - D')) :
    Cb * (C - D) + Cc * (B - D) = 0 ↔
      T + (Cb * (C - D) - Cb' * (C - D')) +
        Cc * ((B - D) - (B' - D')) = 0 := by
  rw [neighbor]
  constructor <;> intro h <;> linear_combination h

/-- At the true anchor, the second fitted test supplies the displayed
residual comparison.  The anchor `q`-step is the conclusion on the left,
not a hypothesis used to obtain either side. -/
theorem remainder_two_anchor_iff_neighbor_residual
    {Q t D q₀ p l : ℕ} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    (above : Normalized (m + p) m Q p X)
    {R s i : ℕ} (s1 : 1 < s) (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (NR : N = R * s)
    (L2 : 1 < earlierGcd X R s (p / s))
    (split : n + 1 = (R - 1) * s + 2)
    (start : R - (m / s - Q / s) ≤ i) (finish : i ≤ R - 1)
    (grid : ∀ u u', u + u' ≤ R * s → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s 0 1) (low : LowOnlyAt X N R s (earlierGcd X R s (p / s)) 1) :
    let a := m / s
    let q := Q / s
    let y := a - q
    let b := i * s + 1
    let b' := (i - 1) * s + 1
    let c := (R - y + (R - 1 - i)) * s + 1
    let d := (R - 1 - y) * s + 1
    let d' := (R - 1 - (y + 1)) * s + 1
    let B := cycleY Y n 0 b
    let B' := cycleY Y n 0 b'
    let C := cycleY Y n 0 c
    let D := cycleY Y n 0 d
    let D' := cycleY Y n 0 d'
    let Cb := postCoeff X R s 1 b
    let Cb' := postCoeff X R s 1 b'
    let Cc := postCoeff X R s 1 c
    let T := X ((y + 1) * s) ((R - (y + 1)) * s) *
      (cycleY Y n 1 ((b' : ℤ) - ((R - (y + 1)) * s : ℕ)) - cycleY Y n 1 b')
    table Y n 1 s 1 (R - a) ((i : ℤ) - q) = table Y n 1 s 1 (R - a) (i : ℤ) ↔
      T + (Cb * (C - D) - Cb' * (C - D')) + Cc * ((B - D) - (B' - D')) = 0 := by
  have s0 : 0 < s := by omega
  obtain ⟨P0, q0, Pq, Pa, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have y0 : 0 < m / s - Q / s := by omega
  have yR : (m / s - Q / s) + 1 < R := by omega
  have am : m / s * s = m := Nat.div_mul_cancel (sp.trans LD.p_dvd)
  have dy := anchor_on_earlier_gcd (X := X) (R := R) data LD pQ lowm mN s0 sp
  have step := remainder_two_anchor_step_iff_weighted data LD pQ lowm mN pre above s1 sp aR RP
    NR split grid first start finish
  have neighbor := remainder_two_neighbor_weighted (arrayFacts data pre) s1 am aR.le NR L2 dy
    y0 yR split start finish grid first low
  dsimp only at step neighbor ⊢
  constructor
  · intro qstep
    have weighted := step.mp qstep
    rw [neighbor]
    linear_combination weighted
  · intro residual
    apply step.mpr
    rw [neighbor] at residual
    linear_combination residual

end SkewExistenceAyb.History
