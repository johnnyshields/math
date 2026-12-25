/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceSuffixInput

/-! # Real suffix correspondence and measured discrepancy

A literal physical word match is stronger than a hypothetical slope comparison:
it yields both cut masks and the zero-offset row. Any nonliteral comparison must
retain the actual companion discrepancy and its measured coefficient. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.Coefficient
open PowerSeries (coeff)

variable {A : Diagram} {n R M s : ℕ}

/-- Literal word agreement on two genuine suffixes carries both boundary labels
and the first real closing cut. The range is precisely `0 ≤ x ≤ k ≤ M-R`. -/
theorem physical_suffix_match_of_words (hA : IsConnectedSkew A)
    (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (k : Fin (M - R + 1)) (end₀ : IsCut A (n + R + k.val))
    (wordXeq : ∀ x ≤ k.val, wordX A (n + R + x) = wordX A (s + R + x))
    (wordYeq : ∀ x ≤ k.val, wordY A (n + R + x) = wordY A (s + R + x)) :
    IsCut A (s + R + k.val) ∧
    (∀ x ≤ k.val, (n + R + x ∈ boundaryY A ↔ s + R + x ∈ boundaryY A)) ∧
    (∀ x ≤ k.val, (n + R + x ∈ boundaryX A ↔ s + R + x ∈ boundaryX A)) := by
  let G := stripSuffix gap cut₀ fit
  let T := stripSuffix slab cutS fit
  have leftN : n + M < span A := gap.after.1
  have rightN : s + M < span A := slab.after.1
  have sameY : ∀ x ≤ k.val, (n + R + x ∈ boundaryY A ↔ s + R + x ∈ boundaryY A) := by
    intro x hx
    simp only [boundaryY, mem_filter, mem_range]
    have kn := k.isLt
    have a : n + R + x < span A + 1 := by omega
    have b : s + R + x < span A + 1 := by omega
    simp only [a, b, true_and, wordYeq x hx]
  have sameX : ∀ x ≤ k.val, (n + R + x ∈ boundaryX A ↔ s + R + x ∈ boundaryX A) := by
    intro x hx
    simp only [boundaryX, mem_filter, mem_range]
    have kn := k.isLt
    have a : n + R + x < span A + 1 := by omega
    have b : s + R + x < span A + 1 := by omega
    simp only [a, b, true_and, wordXeq x hx]
  have gs : (G.mask hA).IsStop k := (gapMask_isStop_iff hA G.pos G.before G.after k).2 end₀
  have S : ((G.mask hA).S.filter (· ≤ k)) = ((T.mask hA).S.filter (· ≤ k)) := by
    ext x
    simp only [CutGap.mask, gapMask, gapS, mem_filter, mem_univ, true_and, Fin.le_def]
    exact and_congr_left fun hx => sameY x.val hx
  have P : ((G.mask hA).P.filter (· ≤ k)) = ((T.mask hA).P.filter (· ≤ k)) := by
    ext x
    simp only [CutGap.mask, gapMask, gapP, mem_filter, mem_univ, true_and, Fin.le_def]
    exact and_congr_left fun hx => sameX x.val hx
  have ts : (T.mask hA).IsStop k := by
    unfold WeakMask.IsStop at gs ⊢
    rwa [← S, ← P]
  exact ⟨(gapMask_isStop_iff hA T.pos T.before T.after k).1 ts, sameY, sameX⟩

/-- A literal physical correspondence proves the true offset-zero suffix row.
No slope, independent companion, or positive-offset theorem is introduced. -/
theorem suffix_row_of_physical_word_match (hA : IsConnectedSkew A)
    (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (k : Fin (M - R + 1)) (end₀ : IsCut A (n + R + k.val))
    (wordXeq : ∀ x ≤ k.val, wordX A (n + R + x) = wordX A (s + R + x))
    (wordYeq : ∀ x ≤ k.val, wordY A (n + R + x) = wordY A (s + R + x)) :
    postRow (uS hA) ((stripSuffix gap cut₀ fit).mask hA).inverse 0 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse 0 0 := by
  obtain ⟨endS, sameY, sameX⟩ := physical_suffix_match_of_words hA fit gap slab cut₀ cutS k end₀ wordXeq wordYeq
  exact matching_suffix_first_row hA fit gap slab cut₀ cutS k end₀ endS sameY sameX

/-- Direct physical word correspondence also compares the actual two first continued
inputs, with the common pre-cut unit and the slab's genuine support and tests. -/
theorem suffix_input_of_physical_word_match (hA : IsConnectedSkew A)
    (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (k : Fin (M - R + 1)) (end₀ : IsCut A (n + R + k.val))
    (wordXeq : ∀ x ≤ k.val, wordX A (n + R + x) = wordX A (s + R + x))
    (wordYeq : ∀ x ≤ k.val, wordY A (n + R + x) = wordY A (s + R + x))
    (V : PowerSeries HField) (prior : ∀ i < n + R, coeff i V = coeff i (uS hA))
    (supp : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix slab cutS fit).mask hA).S →
      coeff (n + R + x.val) V = 0)
    (tests : ∀ p ∈ ((stripSuffix slab cutS fit).mask hA).P,
      coeff (n + R + p.val) (hS * V) = 0) :
    coeff (n + R) (uS hA) = coeff (n + R) V := by
  obtain ⟨endS, sameY, sameX⟩ := physical_suffix_match_of_words hA fit gap slab cut₀ cutS k end₀ wordXeq wordYeq
  exact matching_suffix_first_input hA fit gap slab cut₀ cutS k end₀ endS sameY sameX V prior supp tests

/-- The direct correspondence pays the true combined earlier scalar at `v=R`
on the actual windows, without introducing a hypothetical companion. -/
theorem physical_word_match_pays_overlap (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (R0 : 0 < R) (fit : R ≤ M) (gap : CutGap A n M) (next : CutGap A (R + n) M)
    (slab : CutGap A s M) (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (w : Fin (M + 1)) (wR : w.val = R)
    (shortGap : ((gap.mask hA).stopFrom w).val < R + n)
    (shortSlab : ((slab.mask hA).stopFrom w).val < R + n)
    (k : Fin (M - R + 1)) (end₀ : IsCut A (n + R + k.val))
    (wordXeq : ∀ x ≤ k.val, wordX A (n + R + x) = wordX A (s + R + x))
    (wordYeq : ∀ x ≤ k.val, wordY A (n + R + x) = wordY A (s + R + x)) :
    (∑ l, ((gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val)
        ∈ lettersBefore (R + n) := by
  obtain ⟨endS, sameY, sameX⟩ := physical_suffix_match_of_words hA fit gap slab cut₀ cutS k end₀ wordXeq wordYeq
  exact matching_suffix_pays_earlier_low hA hN R0 fit gap next slab cut₀ cutS w wR shortGap shortSlab
    k end₀ endS sameY sameX

/-- A fitted second pair of genuine connected words supplies a nonzero companion
first discrepancy. Under the actual measured weighted equation, the other
denominator is nonzero and the ratio is exactly the indicated non-unit rational. -/
theorem physical_companion_measured_ratio (hA : IsConnectedSkew A)
    (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (y₀ yS : PowerSeries HField)
    (supp₀ : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix gap cut₀ fit).mask hA).S →
      coeff x.val y₀ = 0)
    (suppS : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix slab cutS fit).mask hA).S →
      coeff x.val yS = 0)
    (test₀ : ∀ p ∈ ((stripSuffix gap cut₀ fit).mask hA).P,
      coeff (n + R + p.val) (hS * ((PowerSeries.trunc (n + R) (uS hA) : PowerSeries HField) +
        PowerSeries.X ^ (n + R) * y₀)) = 0)
    (testS : ∀ p ∈ ((stripSuffix slab cutS fit).mask hA).P,
      coeff (n + R + p.val) (hS * ((PowerSeries.trunc (n + R) (uS hA) : PowerSeries HField) +
        PowerSeries.X ^ (n + R) * yS)) = 0)
    {P Q : Diagram} (hP : IsConnectedSkew P) (hQ : IsConnectedSkew Q)
    {l eP eQ : ℕ} (l0 : 1 ≤ l) (cutP : IsCut P (l - 1))
    (prior : ∀ i < l, wordX Q i = wordX P i ∧ wordY Q i = wordY P i)
    (endP : ItemEnd P l eP) (endQ : ItemEnd Q l eQ)
    (companion : eP ≠ eQ ∨ ∃ i, l ≤ i ∧ i ≤ eP ∧
      ¬ (wordX Q i = wordX P i ∧ wordY Q i = wordY P i))
    (a b : ℕ) (a0 : 0 < a) (b0 : 0 < b) (unequal : a ≠ b)
    (measured : uA hQ l - uA hP l =
      algebraMap ℚ HField ((a : ℚ) / b) * (coeff 0 y₀ - coeff 0 yS)) :
    let q : ℚ := (a : ℚ) / b
    q ≠ 1 ∧ q ≠ -1 ∧
    coeff 0 y₀ - coeff 0 yS ≠ 0 ∧ uA hQ l - uA hP l ≠ 0 ∧
    (uA hQ l - uA hP l) / (coeff 0 y₀ - coeff 0 yS) = algebraMap ℚ HField q ∧
    (∑ x, (((stripSuffix gap cut₀ fit).mask hA).inverse 0 x -
      ((stripSuffix slab cutS fit).mask hA).inverse 0 x) * postForce (uS hA) (n + R) x.val) ≠ 0 := by
  have prim := (first_coefficient_spans hP hQ l0 cutP prior endP endQ companion).2.2
  have other : uA hQ l - uA hP l ≠ 0 := prim.ne_zero
  have denom : coeff 0 y₀ - coeff 0 yS ≠ 0 := by
    intro eq
    rw [eq, mul_zero] at measured
    exact other measured
  have qb : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b0)
  have qpos : 0 < (a : ℚ) / b := by positivity
  have q1 : (a : ℚ) / b ≠ 1 := by
    intro eq
    have same : (a : ℚ) = b := (div_eq_one_iff_eq qb).1 eq
    exact unequal (by exact_mod_cast same)
  have qneg : (a : ℚ) / b ≠ -1 := by linarith
  have ratio : (uA hQ l - uA hP l) / (coeff 0 y₀ - coeff 0 yS) =
      algebraMap ℚ HField ((a : ℚ) / b) := by
    rw [measured, mul_div_cancel_right₀ _ denom]
  have identity := suffix_first_continuation_difference hA fit gap slab cut₀ cutS y₀ yS
    supp₀ suppS test₀ testS
  have psi : (∑ x, (((stripSuffix gap cut₀ fit).mask hA).inverse 0 x -
      ((stripSuffix slab cutS fit).mask hA).inverse 0 x) * postForce (uS hA) (n + R) x.val) ≠ 0 := by
    intro zero
    rw [zero, neg_zero] at identity
    exact denom identity
  exact ⟨q1, qneg, denom, other, ratio, psi⟩

/-- If the measured suffix discrepancy is actually read from the first item of
a second fitted word pair, the non-unit weighted comparison forces that first
item to match. The two word-pair realizations and the read are explicit. -/
theorem measured_weighted_slope_matches_item {P Q U V : Diagram}
    (hP : IsConnectedSkew P) (hQ : IsConnectedSkew Q)
    (hU : IsConnectedSkew U) (hV : IsConnectedSkew V)
    {l m eP eQ eU eV : ℕ} (l0 : 1 ≤ l) (m0 : 1 ≤ m)
    (cutP : IsCut P (l - 1)) (cutU : IsCut U (m - 1))
    (priorPQ : ∀ i < l, wordX Q i = wordX P i ∧ wordY Q i = wordY P i)
    (priorUV : ∀ i < m, wordX V i = wordX U i ∧ wordY V i = wordY U i)
    (endP : ItemEnd P l eP) (endQ : ItemEnd Q l eQ)
    (endU : ItemEnd U m eU) (endV : ItemEnd V m eV)
    (companion : eU ≠ eV ∨ ∃ i, m ≤ i ∧ i ≤ eU ∧
      ¬ (wordX V i = wordX U i ∧ wordY V i = wordY U i))
    (y₀ yS : PowerSeries HField)
    (targetRead : coeff 0 y₀ - coeff 0 yS = uA hQ l - uA hP l)
    (a b : ℕ) (a0 : 0 < a) (b0 : 0 < b) (unequal : a ≠ b)
    (measured : uA hV m - uA hU m =
      algebraMap ℚ HField ((a : ℚ) / b) * (coeff 0 y₀ - coeff 0 yS)) :
    eP = eQ ∧ ∀ i, l ≤ i → i ≤ eP → wordX Q i = wordX P i ∧ wordY Q i = wordY P i := by
  have qb : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b0)
  have qpos : 0 < (a : ℚ) / b := by positivity
  have q1 : (a : ℚ) / b ≠ 1 := by
    intro eq
    have same : (a : ℚ) = b := (div_eq_one_iff_eq qb).1 eq
    exact unequal (by exact_mod_cast same)
  have qneg : (a : ℚ) / b ≠ -1 := by linarith
  refine first_items_agree_of_compensated_slope hP hQ hU hV l0 m0 cutP cutU priorPQ priorUV
    endP endQ endU endV companion ((a : ℚ) / b) q1 qneg (fun _ => ?_)
  simpa only [targetRead] using measured

end SkewExistenceAyb.DescLoad
