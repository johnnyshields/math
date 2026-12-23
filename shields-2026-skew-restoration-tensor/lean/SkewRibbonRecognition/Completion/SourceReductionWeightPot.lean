-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionWeightPot.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionWeightPot.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionWeightPot.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightDet
import SkewRibbonRecognition.Completion.SourceReductionPivotTri

/-!
# The potential of a native vertex and the cost of an entry

The potentials of `shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`,
"Moving pivots and their weighted budget"), doubled so that they are integers: a vertex in the
marked block `j` has potential `2 j` and one in the private block `j` has potential `2 j + 1`.
As a function of the integer label `x` this is `pot r v x = 2 (x / r) + [x mod r > v]`.

* `pot_mono`: the potential is monotone in the label, so every nonzero entry `h_{x-y}` of a native
  matrix has nonnegative row-minus-column potential.
* `pot_pivot`: an entry labeled `r j + v` (`j ≥ 1`) costs at least `2 j`.
* `entry_zdeg`: with the pivot weight `pivW` (`2 j` on the letter `h_{r j + v}`, zero elsewhere),
  the entry `h_{x-y}` has weight at most `pot x - pot y`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing

/-- The doubled potential of the vertex with label `x`: `2 (x / r)` plus one on the private
residues `x mod r > v`. -/
def pot (r v x : ℤ) : ℤ := 2 * (x / r) + if x % r ≤ v then 0 else 1

/-- The pivot weight: `2 j` on the letter `h_{r j + v}`, `j ≥ 1`, and zero on every other letter. -/
noncomputable def pivW (r v : ℤ) (n : ℕ+) : ℕ :=
  if (n : ℤ) % r = v ∧ v < n then 2 * ((n : ℤ) / r).toNat else 0

theorem pot_mono {r v : ℤ} (hr : 0 < r) {x x' : ℤ} (h : x ≤ x') : pot r v x ≤ pot r v x' := by
  have h1 := Int.emod_add_mul_ediv x r
  have h2 := Int.emod_add_mul_ediv x' r
  have hx0 := Int.emod_nonneg x hr.ne'
  have hx1 := Int.emod_lt_of_pos x hr
  have hy0 := Int.emod_nonneg x' hr.ne'
  have hy1 := Int.emod_lt_of_pos x' hr
  set a := x / r
  set a' := x' / r
  set b := x % r
  set b' := x' % r
  have hle : a ≤ a' := by
    by_contra hlt
    push Not at hlt
    nlinarith
  unfold pot
  rcases hle.eq_or_lt with heq | hlt
  · have : b ≤ b' := by rw [← heq] at h2; nlinarith
    split_ifs <;> omega
  · split_ifs <;> omega

theorem pot_pivot {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) {x y n : ℤ}
    (hxy : x - y = n) (hn : n % r = v) (hnv : v < n) : 2 * (n / r) ≤ pot r v x - pot r v y := by
  have h1 := Int.emod_add_mul_ediv x r
  have h2 := Int.emod_add_mul_ediv y r
  have h3 := Int.emod_add_mul_ediv n r
  have hx0 := Int.emod_nonneg x hr.ne'
  have hx1 := Int.emod_lt_of_pos x hr
  have hy0 := Int.emod_nonneg y hr.ne'
  have hy1 := Int.emod_lt_of_pos y hr
  set a := x / r
  set c := y / r
  set j := n / r
  set b := x % r
  set b' := y % r
  have hm : r * (a - c - j) = v + b' - b := by nlinarith
  have hm1 : -1 < a - c - j := by
    by_contra hlt; push Not at hlt; nlinarith
  have hm2 : a - c - j < 2 := by
    by_contra hlt; push Not at hlt; nlinarith
  unfold pot
  have : a - c - j = 0 ∨ a - c - j = 1 := by omega
  rcases this with h | h
  · rw [h] at hm
    split_ifs <;> omega
  · rw [h] at hm
    split_ifs <;> omega

/-- The entry `h_{x-y}` has weight at most `pot x - pot y`. -/
theorem entry_zdeg {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) (x y : ℤ) :
    ZDeg (pivW r v) (pot r v x - pot r v y) (hh (x - y)) := by
  by_cases hneg : x - y < 0
  · rw [hh_of_neg hneg]; exact ZDeg.zero _
  by_cases hz : x - y = 0
  · rw [hz, hh_zero]
    have := pot_mono (v := v) hr (show y ≤ x by omega)
    refine ZDeg.mono (by omega) (ZDeg.of_wdeg (k := 0) ?_)
    rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1
  · obtain ⟨n, hn⟩ : ∃ n : ℕ+, (n : ℤ) = x - y := ⟨⟨(x - y).toNat, by omega⟩, by simp; omega⟩
    rw [← hn, hh_pnat]
    intro d hd
    classical
    have : d ∈ (MvPolynomial.monomial (Finsupp.single n 1) (1 : ℚ)).support := hd
    rw [MvPolynomial.support_monomial] at this
    rw [if_neg one_ne_zero, Finset.mem_singleton] at this
    subst this
    simp only [Finsupp.weight_apply, Finsupp.sum_single_index, smul_eq_mul, mul_one, zero_mul]
    unfold pivW
    split_ifs with hp
    · have := pot_pivot hr hv0 hv (n := n) (x := x) (y := y) (by omega) hp.1 hp.2
      have h0 : (0 : ℤ) ≤ (n : ℤ) / r := Int.ediv_nonneg (by omega) hr.le
      push_cast
      rw [Int.toNat_of_nonneg h0]; omega
    · have := pot_mono (v := v) hr (show y ≤ x by omega)
      simp; omega

end SkewRibbonRecognition
