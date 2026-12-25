/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Polarization

/-!
# The first nonzero diagonals

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:pivot` and `eq:reach-bound`: the two
lists on the first nonzero diagonals of `X` and `Y` are odd and satisfy `eq:lowest`, and
`eq:log-row` bounds the reach of `∂ log R`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N m n : ℕ}

/-- All entries of total below `m` vanish. -/
def VanishesBelow (X : ℕ → ℕ → HField) (N m : ℕ) : Prop :=
  ∀ i j, i ≤ N → j ≤ N → i + j < m → X i j = 0

/-- The list `a_i = X_{i,m-i}` on the diagonal of total `m`, zero for `i > m`. -/
noncomputable def diagList (X : ℕ → ℕ → HField) (m i : ℕ) : HField :=
  if i ≤ m then X i (m - i) else 0

namespace Coequal

variable {F G : Diagram}

/-- `a_{m-i} = -a_i`. -/
theorem diagList_odd (h : Coequal F G N) {i : ℕ} (hi : i ≤ m) :
    diagList (ent h.xM) m (m - i) = -diagList (ent h.xM) m i := by
  rw [diagList, diagList, ite_eq_left (Nat.sub_le m i), ite_eq_left hi, Nat.sub_sub_self hi,
    h.ent_skew]

theorem diagList_zero (h : Coequal F G N) (hm : m ≤ N) : diagList (ent h.xM) m 0 = 0 := by
  rw [diagList, ite_eq_left (Nat.zero_le m), Nat.sub_zero,
    ent_of_lt _ (Nat.succ_pos N) (Nat.lt_succ_of_le hm)]
  exact h.xM_zero_row _

theorem diagList_top (h : Coequal F G N) (hm : m ≤ N) : diagList (ent h.xM) m m = 0 := by
  have := h.diagList_odd (Nat.zero_le m)
  rwa [Nat.sub_zero, h.diagList_zero hm, neg_zero] at this

private theorem sum_eq {G' : Diagram} (hF : Coequal F G N) (hG : Coequal F G' N)
    (hm : m ≤ N) (hn : n ≤ N)
    (vX : VanishesBelow (ent hF.xM) N m) (vY : VanishesBelow (ent hG.xM) N n)
    {i j k : ℕ} (hi : i ≤ N) (hk : k ≤ N) (hsum : i + j + k = m + n) :
    ∑ p ∈ Finset.range (j + 1), ent hF.xM i p * ent hG.xM (j - p) k
      = -(diagList (ent hF.xM) m i * diagList (ent hG.xM) n k) := by
  have zero : ∀ p ∈ Finset.range (j + 1), i + p ≠ m →
      ent hF.xM i p * ent hG.xM (j - p) k = 0 := by
    intro p hp hne
    have := Finset.mem_range.mp hp
    rcases lt_or_gt_of_ne hne with h | h
    · rw [vX i p hi (by omega) h, zero_mul]
    · rw [vY (j - p) k (by omega) hk (by omega), mul_zero]
  by_cases hc : i ≤ m ∧ m - i ≤ j
  · rw [Finset.sum_eq_single (m - i)]
    · have hkn : k ≤ n := by omega
      rw [diagList, diagList, ite_eq_left hc.1, ite_eq_left hkn,
        show j - (m - i) = n - k by omega, hG.ent_skew (n - k), mul_neg]
    · exact fun p hp hne => zero p hp (by omega)
    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero fun p hp => zero p hp (by have := Finset.mem_range.mp hp; omega)]
    by_cases him : i ≤ m
    · have : ¬ k ≤ n := by omega
      have e : diagList (ent hG.xM) n k = 0 := ite_eq_right this
      rw [e, mul_zero, neg_zero]
    · have e : diagList (ent hF.xM) m i = 0 := ite_eq_right him
      rw [e, zero_mul, neg_zero]

/-- One cyclic term on the diagonal of total `m + n`. -/
private theorem polTerm_eq (h : Coequal F G N) (hm : m ≤ N) (hn : n ≤ N)
    (vX : VanishesBelow (ent h.xM) N m) (vY : VanishesBelow (ent h.turn.xM) N n)
    {i j k : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hk : k ≤ N) (hsum : i + j + k = m + n) :
    polTerm (ent h.xM) (ent h.turn.xM) i j k
      = -(diagList (ent h.xM) m i * diagList (ent h.turn.xM) n k)
        - diagList (ent h.xM) m j * diagList (ent h.turn.xM) n k := by
  have h1 := sum_eq h h.turn hm hn vX vY (j := j) hi hk hsum
  have e : ∑ p ∈ Finset.range (i + 1), ent h.xM p j * ent h.turn.xM k (i - p)
      = ∑ p ∈ Finset.range (i + 1), ent h.xM j p * ent h.turn.xM (i - p) k := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h.ent_skew p, h.turn.ent_skew k, neg_mul_neg]
  have h2 := sum_eq h h.turn hm hn vX vY (i := j) (j := i) hj hk (by omega)
  rw [polTerm, h1, e, h2, sub_eq_add_neg]

/-- **`eq:lowest`.**  With `a`, `b` the lists on the first diagonals of `X` and `Y`,
`∑_cyc a_i (b_j + b_k) = 0` for `i + j + k = m + n`. -/
theorem lowest_equation (h : Coequal F G N) (hm : m ≤ N) (hn : n ≤ N)
    (vX : VanishesBelow (ent h.xM) N m) (vY : VanishesBelow (ent h.turn.xM) N n)
    {i j k : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hk : k ≤ N) (hsum : i + j + k = m + n) :
    let a := diagList (ent h.xM) m
    let b := diagList (ent h.turn.xM) n
    a i * (b j + b k) + a j * (b k + b i) + a k * (b i + b j) = 0 := by
  intro a b
  have H := h.polarized hi hj hk
  rw [h.polTerm_eq hm hn vX vY hi hj hk hsum,
    h.polTerm_eq hm hn vX vY hj hk hi (by omega),
    h.polTerm_eq hm hn vX vY hk hi hj (by omega)] at H
  linear_combination -H

/-! ## The reach bound -/

/-- **`eq:reach-bound`**, vanishing: with `H = N - m`, `∂_{h_ℓ} c_i = 0` for `ℓ > i + H`. -/
theorem reach_bound (h : Coequal F G N) (vX : VanishesBelow (ent h.xM) N m) (ℓ : ℕ+)
    (hℓ : (ℓ : ℕ) ≤ N) {i : ℕ} (hi : i ≤ N) (hlt : i + (N - m) < ℓ) :
    coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) = 0 := by
  rw [h.log_row ℓ hℓ hi]
  refine Finset.sum_eq_zero fun a ha => ?_
  have := Finset.mem_range.mp ha
  rw [vX i a hi (by omega) (by omega), zero_mul]

/-- **`eq:reach-bound`**, first term: `∂_{h_{i+H}} c_i = a_i` for `i ≤ m`. -/
theorem reach_eq (h : Coequal F G N) (hm : m ≤ N) (vX : VanishesBelow (ent h.xM) N m) (ℓ : ℕ+)
    {i : ℕ} (hi : i ≤ m) (hℓ : (ℓ : ℕ) = i + (N - m)) :
    coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) = diagList (ent h.xM) m i := by
  have hw : coeff 0 (wS h.left) = 1 := by rw [coeff_wS, pairedW]; simp [uA_zero]
  rw [h.log_row ℓ (by omega) (by omega), diagList, ite_eq_left hi,
    Finset.sum_eq_single (m - i)]
  · rw [show N - (ℓ : ℕ) - (m - i) = 0 by omega, hw, mul_one]
  · intro a ha hne
    have := Finset.mem_range.mp ha
    rw [vX i a (by omega) (by omega) (by omega), zero_mul]
  · intro hne
    exact absurd (Finset.mem_range.mpr (by omega)) hne

end Coequal

end SkewExistenceAyb
