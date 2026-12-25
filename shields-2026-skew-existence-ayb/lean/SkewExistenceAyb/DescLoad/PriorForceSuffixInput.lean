/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceSuffixBase

/-! # The first continued input of the physical suffix

A real common whole closes on both suffixes. Matching both boundary alphabets
through that cut identifies the first inverse row, and hence the first continued
input. The first-discrepancy alternative uses the actual primitive-slope theorem. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.Coefficient
open PowerSeries (coeff)

variable {A : Diagram} {n R M s : ℕ}

/-- Real cuts and literal labels through the first common whole identify the
whole zero-offset inverse row of the two actual suffix masks. -/
theorem matching_suffix_first_row (hA : IsConnectedSkew A)
    (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (k : Fin (M - R + 1))
    (end₀ : IsCut A (n + R + k.val)) (endS : IsCut A (s + R + k.val))
    (sameY : ∀ x ≤ k.val, (n + R + x ∈ boundaryY A ↔ s + R + x ∈ boundaryY A))
    (sameX : ∀ x ≤ k.val, (n + R + x ∈ boundaryX A ↔ s + R + x ∈ boundaryX A)) :
    postRow (uS hA) ((stripSuffix gap cut₀ fit).mask hA).inverse 0 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse 0 0 := by
  let G := stripSuffix gap cut₀ fit
  let T := stripSuffix slab cutS fit
  have gstop : (G.mask hA).IsStop k := by
    apply (gapMask_isStop_iff hA G.pos G.before G.after k).2
    exact end₀
  have tstop : (T.mask hA).IsStop k := by
    apply (gapMask_isStop_iff hA T.pos T.before T.after k).2
    exact endS
  have S : ((G.mask hA).S.filter (· ≤ k)) = ((T.mask hA).S.filter (· ≤ k)) := by
    ext x
    simp only [CutGap.mask, gapMask, gapS, mem_filter, mem_univ, true_and, Fin.le_def]
    exact and_congr_left fun hk => sameY x.val hk
  have P : ((G.mask hA).P.filter (· ≤ k)) = ((T.mask hA).P.filter (· ≤ k)) := by
    ext x
    simp only [CutGap.mask, gapMask, gapP, mem_filter, mem_univ, true_and, Fin.le_def]
    exact and_congr_left fun hk => sameX x.val hk
  have row := row_zero_eq_of_common_stop (G.mask hA) (T.mask hA) k gstop tstop S P
  simpa only [actual_zero_postRow] using row

/-- With the actual common unit and physical continuation on the slab suffix,
matching the two first wholes proves equality of their first inputs at `n+R`. -/
theorem matching_suffix_first_input (hA : IsConnectedSkew A)
    (fit : R ≤ M) (gap : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (k : Fin (M - R + 1))
    (end₀ : IsCut A (n + R + k.val)) (endS : IsCut A (s + R + k.val))
    (sameY : ∀ x ≤ k.val, (n + R + x ∈ boundaryY A ↔ s + R + x ∈ boundaryY A))
    (sameX : ∀ x ≤ k.val, (n + R + x ∈ boundaryX A ↔ s + R + x ∈ boundaryX A))
    (V : PowerSeries HField)
    (prior : ∀ i < n + R, coeff i V = coeff i (uS hA))
    (supp : ∀ x : Fin (M - R + 1), x ∉ ((stripSuffix slab cutS fit).mask hA).S →
      coeff (n + R + x.val) V = 0)
    (tests : ∀ p ∈ ((stripSuffix slab cutS fit).mask hA).P,
      coeff (n + R + p.val) (hS * V) = 0) :
    coeff (n + R) (uS hA) = coeff (n + R) V := by
  have row := matching_suffix_first_row hA fit gap slab cut₀ cutS k end₀ endS sameY sameX
  have inv : ((stripSuffix gap cut₀ fit).mask hA).inverse 0 =
      ((stripSuffix slab cutS fit).mask hA).inverse 0 := by
    simpa only [actual_zero_postRow] using row
  have ψ : ∑ l, (((stripSuffix gap cut₀ fit).mask hA).inverse 0 l -
      ((stripSuffix slab cutS fit).mask hA).inverse 0 l) * postForce (uS hA) (n + R) l.val = 0 := by
    refine sum_eq_zero fun l _ => ?_
    rw [congrFun inv l, sub_self, zero_mul]
  exact (suffix_psi_of_measured_series hA fit gap slab cut₀ cutS V prior supp tests).1 ψ

/-- Literal labels on two connected word items transfer to the two actual suffix
windows, provided the four physical label identifications are supplied. -/
theorem matched_words_give_suffix_labels {P Q : Diagram} {l e : ℕ}
    (k : Fin (M - R + 1)) (room : l + k.val ≤ e)
    (matchWords : ∀ i, l ≤ i → i ≤ e → wordX Q i = wordX P i ∧ wordY Q i = wordY P i)
    (leftY : ∀ x ≤ k.val, (n + R + x ∈ boundaryY A ↔ wordY P (l + x) = 1))
    (rightY : ∀ x ≤ k.val, (s + R + x ∈ boundaryY A ↔ wordY Q (l + x) = 1))
    (leftX : ∀ x ≤ k.val, (n + R + x ∈ boundaryX A ↔ wordX P (l + x) = 1))
    (rightX : ∀ x ≤ k.val, (s + R + x ∈ boundaryX A ↔ wordX Q (l + x) = 1)) :
    (∀ x ≤ k.val, (n + R + x ∈ boundaryY A ↔ s + R + x ∈ boundaryY A)) ∧
    (∀ x ≤ k.val, (n + R + x ∈ boundaryX A ↔ s + R + x ∈ boundaryX A)) := by
  constructor
  · intro x hx
    rw [leftY x hx, rightY x hx, (matchWords (l + x) (by omega) (by omega)).2]
  · intro x hx
    rw [leftX x hx, rightX x hx, (matchWords (l + x) (by omega) (by omega)).1]

/-- At `v=R`, literal equality of the actual two first wholes pays the combined
earlier-force low relation, without assuming its scalar is zero. -/
theorem matching_suffix_pays_earlier_low (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (R0 : 0 < R) (fit : R ≤ M) (gap : CutGap A n M) (next : CutGap A (R + n) M)
    (slab : CutGap A s M) (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (w : Fin (M + 1)) (wR : w.val = R)
    (shortGap : ((gap.mask hA).stopFrom w).val < R + n)
    (shortSlab : ((slab.mask hA).stopFrom w).val < R + n)
    (k : Fin (M - R + 1))
    (end₀ : IsCut A (n + R + k.val)) (endS : IsCut A (s + R + k.val))
    (sameY : ∀ x ≤ k.val, (n + R + x ∈ boundaryY A ↔ s + R + x ∈ boundaryY A))
    (sameX : ∀ x ≤ k.val, (n + R + x ∈ boundaryX A ↔ s + R + x ∈ boundaryX A)) :
    (∑ l, ((gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val)
        ∈ lettersBefore (R + n) := by
  have row := matching_suffix_first_row hA fit gap slab cut₀ cutS k end₀ endS sameY sameX
  have shifted : postRow (uS hA) ((stripSuffix gap cut₀ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 := by
    simpa only [wR, Nat.sub_self, Fin.zero_eta] using row
  exact earlier_scalar_low_of_shifted_row hA hN R0 fit gap next slab cut₀ cutS w
    (by omega) shortGap shortSlab shifted

/-- The true first-coefficient lemma excludes a non-unit rational compensated
slope between two genuine first item discrepancies. Both pairs are physical
connected words with their own common prefix and real item endings. -/
theorem first_items_agree_of_compensated_slope {B C D : Diagram}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hC : IsConnectedSkew C) (hD : IsConnectedSkew D)
    {l l' eA eB eC eD : ℕ} (l0 : 1 ≤ l) (l0' : 1 ≤ l')
    (cutA : IsCut A (l - 1)) (cutC : IsCut C (l' - 1))
    (priorAB : ∀ i < l, wordX B i = wordX A i ∧ wordY B i = wordY A i)
    (priorCD : ∀ i < l', wordX D i = wordX C i ∧ wordY D i = wordY C i)
    (endA : ItemEnd A l eA) (endB : ItemEnd B l eB)
    (endC : ItemEnd C l' eC) (endD : ItemEnd D l' eD)
    (companion : eC ≠ eD ∨ ∃ i, l' ≤ i ∧ i ≤ eC ∧
      ¬ (wordX D i = wordX C i ∧ wordY D i = wordY C i))
    (q : ℚ) (q1 : q ≠ 1) (qneg : q ≠ -1)
    (slope : (eA ≠ eB ∨ ∃ i, l ≤ i ∧ i ≤ eA ∧
      ¬ (wordX B i = wordX A i ∧ wordY B i = wordY A i)) →
      uA hD l' - uA hC l' = algebraMap ℚ HField q * (uA hB l - uA hA l)) :
    eA = eB ∧ ∀ i, l ≤ i → i ≤ eA → wordX B i = wordX A i ∧ wordY B i = wordY A i := by
  classical
  have noDiff : ¬ (eA ≠ eB ∨ ∃ i, l ≤ i ∧ i ≤ eA ∧
      ¬ (wordX B i = wordX A i ∧ wordY B i = wordY A i)) := by
    intro diff
    have first := (first_coefficient_spans hA hB l0 cutA priorAB endA endB diff).2.2
    have second := (first_coefficient_spans hC hD l0' cutC priorCD endC endD companion).2.2
    rcases GaussUnit.ratio_eq_one_or first second q (slope diff) with h | h
    · exact q1 h
    · exact qneg h
  constructor
  · by_contra neq
    exact noDiff (Or.inl neq)
  · intro i lo hi
    by_contra neq
    exact noDiff (Or.inr ⟨i, lo, hi, neq⟩)

end SkewExistenceAyb.DescLoad
