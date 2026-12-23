-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyLambda
import SkewRibbonRecognition.Completion.SelfEmptyNative

/-!
# The native chart of a positive finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (`rt:self-positive-coordinates`): with `P = z^t - ∑_{c ∈ C₀, l} g_{c,l} z^{c+lr}`
(`g = -p`) the row equations `[z^{b + jr}] H P = 0`, `b ∈ B₀`, are solved level by level when the
low block `(h_{b-c})_{b ∈ B₀, c ∈ C₀}` is onto (`exists_chartG_f`, `exists_chartP`), and the remaining
coefficients of `H P` are the coordinates `q_{d,j}`, `d ∉ B₀` (`ChartRecurrenceP`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {K : Type} [Field K] [Algebra ℚ K]

/-- **The native row equations with a prescribed right side.** -/
theorem exists_chartG_f {r : ℕ} (hr : 0 < r) {I C : Finset ℕ} {h : ℕ → K} (f : ℕ → K)
    (hI : ∀ i ∈ I, i < r)
    (hsol : ∀ b : ℕ → K, ∃ x : ℕ → K, ∀ i ∈ I, chartLow C h x i = b i) (m : ℕ) :
    ∃ g : ℕ → ℕ → K, (∀ c l, m ≤ l → g c l = 0) ∧
      ∀ j < m, ∀ i ∈ I, chartR r C h g (i + j * r) = f (i + j * r) := by
  induction m with
  | zero => exact ⟨fun _ _ => 0, fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨g, hg0, hg⟩ := ih
    obtain ⟨x, hx⟩ := hsol (fun i => chartR r C h g (i + m * r) - f (i + m * r))
    refine ⟨fun c l => if l = m then x c else g c l, ?_, ?_⟩
    · intro c l hl
      have : l ≠ m := by omega
      simp [this, hg0 c l (by omega)]
    · intro j hj i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · have hdiv : (i + j * r) / r = j := by
          rw [Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (hI i hi)]; ring
        rw [chartR_congr (g := g) (m := m) (by omega) (fun c l hl => by simp [show l ≠ m by omega]),
          hg j hjm i hi]
      · rw [chartR_update hr (hI i hi) hg0, hx i hi]; ring

/-- The series coefficient `[z^n] H P` of the positive chart, `P = z^t - ∑ g_{c,l} z^{c+lr}`. -/
def posS (r t : ℕ) (C : Finset ℕ) (h : ℕ → K) (g : ℕ → ℕ → K) (n : ℕ) : K :=
  Hl h ((n : ℤ) - t) - ∑ c ∈ C, ∑ j ∈ range (n / r + 1),
    if c + j * r ≤ n then g c j * h (n - (c + j * r)) else 0

/-- **`H P = Q` to degree `r (L + 1) - 1`**: `[z^n] H P` vanishes on the residues of `B₀` and is the
coordinate `q_{n mod r, n / r}` off them. -/
def ChartRecurrenceP (r L t : ℕ) (C B0 : Finset ℕ) (h : ℕ → K) (g q : ℕ → ℕ → K) : Prop :=
  ∀ n, n ≤ r * (L + 1) - 1 →
    posS r t C h g n = if n % r ∈ B0 then 0 else q (n % r) (n / r)

theorem posS_eq_chartR (r t : ℕ) (C : Finset ℕ) (h : ℕ → K) (g : ℕ → ℕ → K) (n : ℕ) :
    posS r t C h g n = chartR r C h g n + (Hl h ((n : ℤ) - t) - h n) := by
  unfold posS chartR; ring

/-- **The chart exists.** -/
theorem exists_chartP {r : ℕ} (hr : 0 < r) {B0 C : Finset ℕ} {h : ℕ → K} (t : ℕ)
    (hB : ∀ i ∈ B0, 0 < i ∧ i < r)
    (hsol : ∀ b : ℕ → K, ∃ x : ℕ → K, ∀ i ∈ B0, chartLow C h x i = b i) (L : ℕ) :
    ∃ (g q : ℕ → ℕ → K), ChartRecurrenceP r L t C B0 h g q := by
  obtain ⟨g, -, hg⟩ := exists_chartG_f hr (fun n => h n - Hl h ((n : ℤ) - t))
    (fun i hi => (hB i hi).2) hsol (L + 1)
  refine ⟨g, fun d j => posS r t C h g (d + j * r), ?_⟩
  intro n hn
  have hnL : n / r < L + 1 := by
    have : 0 < r * (L + 1) := by positivity
    have : n < r * (L + 1) := by omega
    exact (Nat.div_lt_iff_lt_mul hr).mpr (by rw [Nat.mul_comm]; exact this)
  have hn' : n = n % r + (n / r) * r := by
    have := Nat.mod_add_div n r; rw [Nat.mul_comm (n / r) r]; omega
  by_cases hm : n % r ∈ B0
  · rw [if_pos hm]
    have := hg (n / r) hnL (n % r) hm
    rw [← hn'] at this
    rw [posS_eq_chartR, this]; ring
  · rw [if_neg hm]
    exact congrArg (posS r t C h g) hn'

end SkewRibbonRecognition
