-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopCost.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopCost.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopCost.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.TopRecursion
import SkewRibbonPeriod.CellCut.Saturation.Transport.LeastMonomial

/-!
# Squared costs of merged rows and the least monomial of a board determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the claim in "The original unit records and
simultaneous cut signs" that every nontrivial coarsening increases the squared cost.

On a strictly decreasing upper Hessenberg board with adjacent gaps in `{0, 1}`, a block `[j, n]`
whose internal gaps are all one carries `h_{x_j - y_n} h_1^{n - j}`, and every row next to a
gap-one edge has length at least two.  With `λ = λ_0 + ∑_S a` and `a ≥ 1` on `S`,
`(λ_0 + ∑ a)^2 + |S| ≥ λ_0^2 + ∑ (a + 1)^2 + 2 (λ_0 - 1) |S| + |S| (|S| - 1)` (`block_cost`), so
merging strictly raises the cost.  Hence the leading determinant `D n` has least-cost degree-`n`
monomial `∏_k h_{ℓ_k}`, of coefficient one (`topD_dom`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

/-- The exponent of a single factor `h_m`. -/
noncomputable def sg (m : ℕ) : ℕ+ →₀ ℕ := Finsupp.single (Nat.toPNat' m) 1

theorem degree_sg (m : ℕ) : (sg m).degree = 1 := by simp [sg]

theorem costExpo_sg {m : ℕ} (hm : 0 < m) : costExpo (sg m) = m ^ 2 := costExpo_single hm

theorem costExpo_zero : costExpo 0 = 0 := by simp [costExpo]

theorem costExpo_nsmul (k : ℕ) (e : ℕ+ →₀ ℕ) : costExpo (k • e) = k * costExpo e := by
  induction k with
  | zero => simp [costExpo_zero]
  | succ k ih => rw [succ_nsmul, costExpo_add, ih]; ring

theorem costExpo_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ+ →₀ ℕ) :
    costExpo (∑ i ∈ S, f i) = ∑ i ∈ S, costExpo (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [costExpo_zero]
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, costExpo_add, ih]

theorem complete_monomial_sg {a : ℤ} (ha : 0 < a) : complete a = monomial (sg a.toNat) 1 := by
  have := complete_eq_monomial (n := a.toNat) (by omega)
  rw [show ((a.toNat : ℕ) : ℤ) = a by omega] at this
  exact this

/-- **The cost of a merge.** -/
theorem block_cost (l0 : ℤ) (hl0 : 1 ≤ l0) (S : Finset ℕ) (a : ℕ → ℤ)
    (ha : ∀ k ∈ S, 1 ≤ a k) :
    l0 ^ 2 + ∑ k ∈ S, (a k + 1) ^ 2 + 2 * (l0 - 1) * S.card + S.card * (S.card - 1) ≤
      (l0 + ∑ k ∈ S, a k) ^ 2 + S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    have ih := ih (fun k hk => ha k (mem_insert_of_mem hk))
    have hab := ha b (mem_insert_self _ _)
    have hA : (S.card : ℤ) ≤ ∑ k ∈ S, a k := by
      have := Finset.card_nsmul_le_sum S a 1 (fun k hk => ha k (mem_insert_of_mem hk))
      simpa using this
    rw [sum_insert hb, sum_insert hb, card_insert_of_notMem hb]
    push_cast
    set A := ∑ k ∈ S, a k
    set e : ℤ := (S.card : ℤ)
    have h1 : 0 ≤ (l0 - 1) * (a b - 1) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ A * (a b - 1) := mul_nonneg (by omega) (by omega)
    nlinarith

section Board

variable {L : ℕ} {x y : ℕ → ℤ} {t : ℤ} {N : ℕ}

/-- The row length `ℓ_k = x_k - y_k`. -/
def rowLen (x y : ℕ → ℤ) (k : ℕ) : ℕ := (x k - y k).toNat

/-- The diagonal monomial `∏_{k < n} h_{ℓ_k}`. -/
noncomputable def muD (x y : ℕ → ℤ) (n : ℕ) : ℕ+ →₀ ℕ := ∑ k ∈ range n, sg (rowLen x y k)

open Classical in
/-- The number of gap-one edges `k ∈ [j, n)`. -/
noncomputable def ones (x y : ℕ → ℤ) (j n : ℕ) : ℕ :=
  ((Ico j n).filter fun k => x (k + 1) - y k = 1).card

theorem degree_muD (n : ℕ) : (muD x y n).degree = n := by
  simp [muD, map_sum, degree_sg]

theorem ones_le (j n : ℕ) : ones x y j n ≤ n - j := by
  classical
  unfold ones
  exact (card_filter_le _ _).trans (by simp)

theorem ones_split {j m n : ℕ} (h1 : j ≤ m) (h2 : m ≤ n) :
    ones x y j n = ones x y j m + ones x y m n := by
  classical
  unfold ones
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive j m n)

theorem all_one_of_ones {j n : ℕ} (h : ones x y j n = n - j) :
    ∀ k ∈ Ico j n, x (k + 1) - y k = 1 := by
  classical
  unfold ones at h
  have : (Ico j n).filter (fun k => x (k + 1) - y k = 1) = Ico j n :=
    Finset.eq_of_subset_of_card_le (filter_subset _ _) (by simp [h])
  intro k hk
  rw [← this] at hk
  exact (mem_filter.mp hk).2

theorem ones_of_all_one {j n : ℕ} (h : ∀ k ∈ Ico j n, x (k + 1) - y k = 1) :
    ones x y j n = n - j := by
  classical
  unfold ones
  rw [filter_true_of_mem h]; simp

theorem ones_succ (j n : ℕ) (hjn : j ≤ n) :
    ones x y j (n + 1) = ones x y j n + if x (n + 1) - y n = 1 then 1 else 0 := by
  classical
  unfold ones
  rw [← Finset.Ico_union_Ico_eq_Ico hjn (Nat.le_succ n), filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
  rw [Nat.Ico_succ_singleton]
  split_ifs with h <;> simp [filter_singleton, h]

variable (hxa : ∀ i j, i < j → j < N → x j < x i) (hya : ∀ i j, i < j → j < N → y j < y i)
  (hr : ∀ i, i < N → y i < x i)
  (hg : ∀ k, k + 1 < N → x (k + 1) - y k = 0 ∨ x (k + 1) - y k = 1)

include hg in
/-- The subdiagonal product of a block is `h_1` to the number of its gap-one edges. -/
theorem topSub_eq {j : ℕ} : ∀ n, j ≤ n → n < N →
    topSub x y j n = monomial (ones x y j n • sg 1) 1 := by
  intro n
  induction n with
  | zero =>
    intro hj _
    have : j = 0 := by omega
    subst this
    simp [topSub, ones]
  | succ n ih =>
    intro hj hn
    rcases Nat.eq_or_lt_of_le hj with h | h
    · subst h; simp [topSub, ones]
    · have hjn : j ≤ n := by omega
      unfold topSub
      rw [Finset.prod_Ico_succ_top hjn, ← topSub, ih hjn (by omega), ones_succ j n hjn]
      unfold topU
      rcases hg n (by omega) with h0 | h1
      · rw [h0, complete_zero, mul_one]
        simp [h0]
      · rw [h1, if_pos rfl, complete_monomial_sg (by norm_num), monomial_mul, one_mul,
          add_nsmul, one_nsmul]
        rfl

include hxa hya in
theorem len_two_left {k : ℕ} (hk : k + 1 < N) (h1 : x (k + 1) - y k = 1) : 2 ≤ x k - y k := by
  have := hxa k (k + 1) (by omega) hk; omega

include hxa hya in
theorem len_two_right {k : ℕ} (hk : k + 1 < N) (h1 : x (k + 1) - y k = 1) :
    2 ≤ x (k + 1) - y (k + 1) := by
  have := hya k (k + 1) (by omega) hk; omega

/-- Telescoping the left end of a gap-one run. -/
theorem tele_left {j : ℕ} : ∀ m, (∀ k ∈ Ico j (j + m), x (k + 1) - y k = 1) →
    x j - x (j + m) = ∑ k ∈ Ico j (j + m), ((x k - y k) - 1) := by
  intro m
  induction m with
  | zero => intro; simp
  | succ m ih =>
    intro h
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have h1 := h (j + m) (by simp)
    rw [← ih (fun k hk => h k (by simp at hk ⊢; omega))]
    omega

/-- Telescoping the right end of a gap-one run. -/
theorem tele_right {q : ℕ} : ∀ m, (∀ k ∈ Ico q (q + m), x (k + 1) - y k = 1) →
    y q - y (q + m) = ∑ k ∈ Ico (q + 1) (q + m + 1), ((x k - y k) - 1) := by
  intro m
  induction m with
  | zero => intro; simp
  | succ m ih =>
    intro h
    rw [show q + (m + 1) + 1 = q + m + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have h1 := h (q + m) (by simp)
    rw [← ih (fun k hk => h k (by simp at hk ⊢; omega))]
    rw [show q + m + 1 = q + (m + 1) by ring] at h1 ⊢
    omega

include hr in
theorem rowLen_cast {k : ℕ} (hk : k < N) : ((rowLen x y k : ℕ) : ℤ) = x k - y k := by
  have := hr k hk; unfold rowLen; omega

include hr in
theorem rowLen_pos {k : ℕ} (hk : k < N) : 0 < rowLen x y k := by
  have := hr k hk; unfold rowLen; omega

include hr in
theorem costExpo_muD {n : ℕ} (hn : n ≤ N) :
    (costExpo (muD x y n) : ℤ) = ∑ k ∈ range n, (x k - y k) ^ 2 := by
  unfold muD
  rw [costExpo_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [costExpo_sg (rowLen_pos hr (by omega))]
  push_cast
  rw [rowLen_cast hr (by omega)]

/-- **A merged unmarked block costs strictly more** than its rows. -/
theorem merge_lt {j n : ℕ} (hjn : j < n) (hn : n < N)
    (hxa : ∀ i j, i < j → j < N → x j < x i) (hya : ∀ i j, i < j → j < N → y j < y i)
    (h1 : ∀ k ∈ Ico j n, x (k + 1) - y k = 1) :
    ∑ k ∈ Ico j (n + 1), (x k - y k) ^ 2 < (x j - y n) ^ 2 + (n - j : ℕ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by omega⟩
  have ht := tele_left m h1
  have hl : 2 ≤ x (j + m) - y (j + m) := by
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    subst hm'
    have := h1 (j + m') (by simp)
    have h2 := len_two_right hxa hya (k := j + m') (by omega) this
    rwa [show j + m' + 1 = j + (m' + 1) by ring] at h2
  have hb := block_cost (x (j + m) - y (j + m)) (by omega) (Ico j (j + m))
    (fun k => (x k - y k) - 1) (fun k hk => by
      have := len_two_left hxa hya (k := k) (by simp at hk; omega) (h1 k hk); omega)
  simp only [sub_add_cancel, Nat.card_Ico] at hb
  rw [Finset.sum_Ico_succ_top (by omega)]
  have e : x j - y (j + m) = x (j + m) - y (j + m) + ∑ k ∈ Ico j (j + m), ((x k - y k) - 1) := by
    rw [← ht]; ring
  rw [e, show j + m - j = m by omega]
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  push_cast at hb ⊢
  nlinarith

/-- A term `± h_λ h_1^k · Z` with `Z` dominated. -/
theorem term_dom {Z : CompleteRing} {e : ℕ} {ζ : ℕ+ →₀ ℕ} (hZ : CostDom Z e ζ) (hζ : ζ.degree = e)
    (l k s : ℕ) :
    CostDom ((-1 : CompleteRing) ^ s * (monomial (sg l + k • sg 1) 1 * Z)) (1 + k + e)
        (sg l + k • sg 1 + ζ) ∧
      ((-1 : CompleteRing) ^ s * (monomial (sg l + k • sg 1) 1 * Z)).coeff
        (sg l + k • sg 1 + ζ) = (-1 : ℚ) ^ s * Z.coeff ζ := by
  have hm := CostDom.monomial (ν := sg l + k • sg 1) (1 : ℚ)
  have hdeg : (sg l + k • sg 1).degree = 1 + k := by
    rw [map_add, map_nsmul, degree_sg, degree_sg]; simp
  rw [hdeg] at hm
  have hmul := hm.mul hZ
  refine ⟨hmul.neg_one_pow_mul s, ?_⟩
  rw [coeff_neg_one_pow_mul,
    CostDom.coeff_mul (CostDom.monomial (ν := sg l + k • sg 1) 1) hZ rfl hζ]
  simp

/-- A dominated term either has smaller degree or strictly larger target cost. -/
theorem dom_zero {T : CompleteRing} {d D : ℕ} {ν μ : ℕ+ →₀ ℕ} (h : CostDom T d ν)
    (hμ : μ.degree = D) (hc : d < D ∨ (d = D ∧ costExpo μ < costExpo ν)) :
    CostDom T D μ ∧ T.coeff μ = 0 := by
  rcases hc with hc | ⟨rfl, hc⟩
  · refine ⟨CostDom.of_lt h.1 hc, ?_⟩
    by_contra hz
    have := h.1 μ hz
    omega
  · exact ⟨h.retarget hc, h.coeff_eq_zero hc hμ⟩

end Board

end SkewRibbonPeriod
