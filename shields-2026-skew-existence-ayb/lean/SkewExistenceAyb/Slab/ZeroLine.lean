/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.WindowWords
import SkewExistenceAyb.Boundary.Width

/-!
# The zero-shift equation

The second line of `eq:cut-difference`, from compensated idempotence on two diagrams with equal
cell Schur functions whose difference vanishes strictly above the diagonal.  `c x p` is the
individual entry of the interval from `x` to `p`, `y x p` the entry of the difference.

* `idempotence_upper`: compensated idempotence at an entry strictly above the diagonal.
* `zero_line_of_words`: at two placements with equal profiles and equal longer entries,
  `(y x x + y j j) * (c x j - c x' j') = 0`.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {N x x' j T : ℕ} {A B : Diagram} (h : Coequal A B N)

/-- The individual entry of the interval from `x` to `p`. -/
noncomputable def cI (x p : ℕ) : HField := ent (cM h.left h.span_left) x (N - p)

/-- The entry of the difference. -/
noncomputable def yI (x p : ℕ) : HField := ent h.xM x (N - p)

/-- The weight `H W`. -/
noncomputable def heatW : PowerSeries HField := wS h.left * hS

/-- The closing-side coefficient at excess `s`. -/
noncomputable def alphaC (s j : ℕ) : HField :=
  ∑ u ∈ range (s + 1), coeff (s - u) (heatW h) * yI h (j + u) j

/-- The opening-side coefficient at excess `s`. -/
noncomputable def betaC (s x : ℕ) : HField :=
  ∑ a ∈ range (s + 1), coeff (s - a) (heatW h) * if a ≤ x then yI h x (x - a) else 0

lemma constantCoeff_heatW : coeff 0 (heatW h) = 1 := by
  have h1 : coeff 0 (wS h.left) = 1 := by
    rw [coeff_wS, pairedW]
    simp [uA_zero]
  have h2 : coeff 0 (hS : PowerSeries HField) = 1 := by
    rw [hS, PowerSeries.coeff_mk, hK, hPos_zero, map_one]
  rw [heatW, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h1, h2, mul_one]

/-- An entry of `P H_{HW} Q` in interval coordinates. -/
private lemma sandwich (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (hx : x ≤ N)
    (hj : j ≤ N) :
    ent (P * (hankelW N (wS h.left) * toep N hS) * Q) x (N - j)
      = ∑ p ∈ range (N + 1), ∑ n ∈ range (N + 1),
          ent P x (N - p) * (if n ≤ p then coeff (p - n) (heatW h) else 0)
            * ent Q n (N - j) := by
  have hM : ∀ m n : Fin (N + 1), (hankelW N (wS h.left) * toep N hS) m n
      = if n.val ≤ N - m.val then coeff (N - m.val - n.val) (heatW h) else 0 := by
    intro m n
    have e : hankelW N (wS h.left) * toep N hS = (toep N (heatW h)).submatrix Fin.rev id := by
      rw [heatW, ← toep_mul]
      rfl
    have r : m.rev.val = N - m.val := by rw [Fin.val_rev]; omega
    rw [e, submatrix_apply, id_eq]
    simp only [toep, of_apply, Fin.le_def, r]
  rw [ent_of_lt _ (by omega) (by omega), mul_apply]
  have inner : ∀ (y n : Fin (N + 1)), (P * (hankelW N (wS h.left) * toep N hS)) y n
      = ∑ m, P y m * (hankelW N (wS h.left) * toep N hS) m n := fun _ _ => mul_apply
  simp only [inner, sum_mul]
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range (fun p => ∑ n ∈ range (N + 1),
    ent P x (N - p) * (if n ≤ p then coeff (p - n) (heatW h) else 0) * ent Q n (N - j))]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun m => ?_
  have hm := m.isLt
  have r : (Fin.revPerm m).val = N - m.val := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [← Fin.sum_univ_eq_sum_range (fun n => ent P x (N - (Fin.revPerm m).val)
    * (if n ≤ (Fin.revPerm m).val then coeff ((Fin.revPerm m).val - n) (heatW h) else 0)
    * ent Q n (N - j))]
  refine sum_congr rfl fun n _ => ?_
  have hn := n.isLt
  rw [r, show N - (N - m.val) = m.val by omega, hM,
    ent_of_lt P (by omega) m.isLt, ent_of_lt Q n.isLt (by omega)]

private lemma yI_upper (hreach : ∀ i k, i + k + 0 < N → ent h.xM i k = 0) {i p : ℕ}
    (hip : i < p) (hp : p ≤ N) : yI h i p = 0 :=
  hreach _ _ (by omega)

/-- **Compensated idempotence above the diagonal** (`subsec:full-read`). -/
theorem idempotence_upper (hreach : ∀ i k, i + k + 0 < N → ent h.xM i k = 0) (hxj : x < j)
    (hj : j ≤ N) :
    ∑ s ∈ range (N + 1), cI h x (j + s) * alphaC h s j
      + ∑ s ∈ range (N + 1), cI h (x - s) j * betaC h s x = 0 := by
  have hx : x ≤ N := by omega
  have key := congrArg (fun M => ent M x (N - j)) (h.compensated_idempotence)
  have add : ∀ P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) HField,
      ent (P + Q) x (N - j) = ent P x (N - j) + ent Q x (N - j) := fun P Q => by
    rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
      ent_of_lt _ (by omega) (by omega), Matrix.add_apply]
  have neg : ent (-h.xM) x (N - j) = -ent h.xM x (N - j) := by
    rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega), Matrix.neg_apply]
  simp only [add, neg, sandwich h _ _ hx hj] at key
  have y0 : ent h.xM x (N - j) = 0 := yI_upper h hreach hxj hj
  rw [y0, neg_zero] at key
  -- the quadratic term vanishes
  have quad : ∑ p ∈ range (N + 1), ∑ n ∈ range (N + 1),
      ent h.xM x (N - p) * (if n ≤ p then coeff (p - n) (heatW h) else 0)
        * ent h.xM n (N - j) = 0 := by
    refine sum_eq_zero fun p hp => sum_eq_zero fun n _ => ?_
    have hp' := mem_range.1 hp
    by_cases h1 : x < p
    · rw [show ent h.xM x (N - p) = 0 from yI_upper h hreach h1 (by omega), zero_mul, zero_mul]
    by_cases h2 : n ≤ p
    · rw [show ent h.xM n (N - j) = 0 from yI_upper h hreach (by omega) hj, mul_zero]
    · rw [ite_eq_right h2, mul_zero, zero_mul]
  rw [quad, add_zero] at key
  refine Eq.trans ?_ key
  congr 1
  · -- the closing side
    have e1 : ∑ p ∈ range (N + 1), ∑ n ∈ range (N + 1),
        ent (cM h.left h.span_left) x (N - p) * (if n ≤ p then coeff (p - n) (heatW h) else 0)
          * ent h.xM n (N - j)
        = ∑ p ∈ range (N + 1), cI h x p
            * ∑ n ∈ range (p + 1), coeff (p - n) (heatW h) * yI h n j := by
      refine sum_congr rfl fun p hp => ?_
      have hp' := mem_range.1 hp
      rw [mul_sum]
      rw [← sum_subset (range_mono (show p + 1 ≤ N + 1 by omega)) fun n _ hn => by
        rw [mem_range] at hn
        rw [ite_eq_right (by omega), mul_zero, zero_mul]]
      refine sum_congr rfl fun n hn => ?_
      rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hn)), mul_assoc]
      rfl
    have e2 : ∀ p, p < j → cI h x p
        * ∑ n ∈ range (p + 1), coeff (p - n) (heatW h) * yI h n j = 0 := by
      intro p hp
      rw [sum_eq_zero, mul_zero]
      intro n hn
      have := mem_range.1 hn
      rw [yI_upper h hreach (by omega) hj, mul_zero]
    have c0 : ∀ p, N < p → cI h x p = 0 := fun p hp => by
      unfold cI
      rw [show N - p = 0 by omega]
      exact ent_cM_col_zero _ _ _
    rw [e1]
    -- shift the summation index by `j`
    have e3 : ∑ p ∈ range (N + 1), cI h x p
          * ∑ n ∈ range (p + 1), coeff (p - n) (heatW h) * yI h n j
        = ∑ p ∈ range (j + (N + 1)), cI h x p
          * ∑ n ∈ range (p + 1), coeff (p - n) (heatW h) * yI h n j := by
      refine sum_subset (range_mono (by omega)) fun p _ hp => ?_
      rw [mem_range] at hp
      rw [c0 p (by omega), zero_mul]
    rw [e3]
    conv_rhs => rw [sum_range_add, sum_eq_zero fun p hp => e2 p (mem_range.1 hp), zero_add]
    refine sum_congr rfl fun s _ => ?_
    unfold alphaC
    congr 1
    have low : ∑ n ∈ range j, coeff (j + s - n) (heatW h) * yI h n j = 0 :=
      sum_eq_zero fun n hn => by rw [yI_upper h hreach (mem_range.1 hn) hj, mul_zero]
    conv_rhs => rw [show j + s + 1 = j + (s + 1) by omega, sum_range_add, low, zero_add]
    refine sum_congr rfl fun u _ => ?_
    rw [show j + s - (j + u) = s - u by omega]
  · -- the opening side
    have e1 : ∑ p ∈ range (N + 1), ∑ n ∈ range (N + 1),
        ent h.xM x (N - p) * (if n ≤ p then coeff (p - n) (heatW h) else 0)
          * ent (cM h.left h.span_left) n (N - j)
        = ∑ p ∈ range (x + 1), ∑ n ∈ range (p + 1),
            yI h x p * coeff (p - n) (heatW h) * cI h n j := by
      rw [← sum_subset (range_mono (show x + 1 ≤ N + 1 by omega)) fun p hp hp' => ?_]
      · refine sum_congr rfl fun p hp => ?_
        have hp' := mem_range.1 hp
        rw [← sum_subset (range_mono (show p + 1 ≤ N + 1 by omega)) fun n _ hn => by
          rw [mem_range] at hn
          rw [ite_eq_right (by omega), mul_zero, zero_mul]]
        refine sum_congr rfl fun n hn => ?_
        rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hn))]
        rfl
      · rw [mem_range] at hp hp'
        refine sum_eq_zero fun n _ => ?_
        rw [show ent h.xM x (N - p) = 0 from yI_upper h hreach (by omega) (by omega), zero_mul,
          zero_mul]
    have r0 : ∀ s, x < s → cI h (x - s) j * betaC h s x = 0 := fun s hs => by
      unfold cI
      rw [show x - s = 0 by omega, ent_cM_row_zero, zero_mul]
    rw [e1, ← sum_subset (range_mono (show x + 1 ≤ N + 1 by omega)) fun s _ hs => by
      rw [mem_range] at hs
      exact r0 s (by omega)]
    -- reindex by the excess `s = x - n` and `a = x - p`
    unfold betaC
    simp only [mul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun q => ⟨x - q.2, x - q.1⟩) (fun q => ⟨x - q.2, x - q.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨s, a⟩ hq
      simp only [mem_sigma, mem_range] at hq ⊢
      omega
    · rintro ⟨p, n⟩ hq
      simp only [mem_sigma, mem_range] at hq ⊢
      omega
    · rintro ⟨s, a⟩ hq
      simp only [mem_sigma, mem_range] at hq
      simp only [Sigma.mk.inj_iff, heq_eq_eq]
      omega
    · rintro ⟨p, n⟩ hq
      simp only [mem_sigma, mem_range] at hq
      simp only [Sigma.mk.inj_iff, heq_eq_eq]
      omega
    · rintro ⟨s, a⟩ hq
      simp only [mem_sigma, mem_range] at hq
      dsimp only
      rw [ite_eq_left (show a ≤ x by omega), show x - a - (x - s) = s - a by omega]
      ring

/-- **The zero-shift equation from two words** (`eq:cut-difference`, second line).  At two
placements of reach `T` whose end and start profiles agree and whose longer entries agree, the
difference of the entries is annihilated by the sum of the two diagonal values. -/
theorem zero_line_of_words (hreach : ∀ i k, i + k + 0 < N → ent h.xM i k = 0) (hT : 0 < T)
    (hx : x + T ≤ N) (hx' : x' + T ≤ N)
    (ends : ∀ u, yI h (x + T + u) (x + T) = yI h (x' + T + u) (x' + T))
    (starts : ∀ a, a ≤ x → a ≤ x' → yI h x (x - a) = yI h x' (x' - a))
    (longC : ∀ s, 0 < s → cI h x (x + T + s) = cI h x' (x' + T + s))
    (longO : ∀ s, 0 < s → cI h (x - s) (x + T) = cI h (x' - s) (x' + T)) :
    (yI h x x + yI h (x + T) (x + T)) * (cI h x (x + T) - cI h x' (x' + T)) = 0 := by
  have h1 := idempotence_upper h hreach (x := x) (j := x + T) (by omega) hx
  have h2 := idempotence_upper h hreach (x := x') (j := x' + T) (by omega) hx'
  have alpha : ∀ s, alphaC h s (x + T) = alphaC h s (x' + T) := fun s =>
    sum_congr rfl fun u _ => by rw [ends u]
  have row0 : ∀ z s k, z < s → cI h (z - s) k = 0 := fun z s k hz => by
    unfold cI
    rw [show z - s = 0 by omega, ent_cM_row_zero]
  have beta : ∀ s, 0 < s → cI h (x - s) (x + T) * betaC h s x
      = cI h (x' - s) (x' + T) * betaC h s x' := by
    intro s hs
    by_cases hc : x < s ∨ x' < s
    · have z1 : cI h (x - s) (x + T) = 0 := by
        rcases hc with hc | hc
        · exact row0 _ _ _ hc
        · rw [longO s hs, row0 _ _ _ hc]
      rw [z1, ← longO s hs, z1, zero_mul, zero_mul]
    push Not at hc
    rw [longO s hs]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have := mem_range.1 ha
    rw [ite_eq_left (show a ≤ x by omega), ite_eq_left (show a ≤ x' by omega),
      starts a (by omega) (by omega)]
  have a0 : ∀ j, alphaC h 0 j = yI h j j := fun j => by
    unfold alphaC
    rw [sum_range_one, constantCoeff_heatW, one_mul, add_zero]
  have b0 : ∀ z, betaC h 0 z = yI h z z := fun z => by
    unfold betaC
    rw [sum_range_one, constantCoeff_heatW, one_mul, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
  have d0 : yI h x x = yI h x' x' := by simpa using starts 0 (Nat.zero_le _) (Nat.zero_le _)
  have e0 : yI h (x + T) (x + T) = yI h (x' + T) (x' + T) := by simpa using ends 0
  have closing : ∑ s ∈ range N, cI h x (x + T + (s + 1)) * alphaC h (s + 1) (x + T)
      = ∑ s ∈ range N, cI h x' (x' + T + (s + 1)) * alphaC h (s + 1) (x' + T) :=
    sum_congr rfl fun s _ => by rw [longC _ (Nat.succ_pos s), alpha]
  have opening : ∑ s ∈ range N, cI h (x - (s + 1)) (x + T) * betaC h (s + 1) x
      = ∑ s ∈ range N, cI h (x' - (s + 1)) (x' + T) * betaC h (s + 1) x' :=
    sum_congr rfl fun s _ => beta _ (Nat.succ_pos s)
  rw [sum_range_succ', sum_range_succ' (fun s => cI h (x - s) (x + T) * betaC h s x), closing,
    opening] at h1
  rw [sum_range_succ', sum_range_succ' (fun s => cI h (x' - s) (x' + T) * betaC h s x')] at h2
  simp only [add_zero, Nat.sub_zero, a0, b0] at h1 h2
  rw [← d0, ← e0] at h2
  linear_combination h1 - h2

end SkewExistenceAyb.Slab
