-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopDet.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.TopCost

/-!
# The least monomial of a leading board determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`): on a strictly decreasing upper Hessenberg board with
adjacent gaps in `{0, 1}`, the degree-`n` part of the leading `n × n` determinant has the row
monomial `∏_k h_{ℓ_k}` as its unique least squared-cost monomial, with coefficient one.  Every
nontrivial coarsening at top degree merges rows across gap-one edges, which strictly raises the
cost (`merge_lt`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

theorem CostDom.sum_coeff {ι : Type*} (S : Finset ι) {f : ι → CompleteRing} {c : ι → ℚ}
    {d : ℕ} {μ : ℕ+ →₀ ℕ} (h : ∀ i ∈ S, CostDom (f i) d μ ∧ (f i).coeff μ = c i) :
    CostDom (∑ i ∈ S, f i) d μ ∧ (∑ i ∈ S, f i).coeff μ = ∑ i ∈ S, c i := by
  refine ⟨CostDom.sum S fun i hi => (h i hi).1, ?_⟩
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

theorem CostDom.one : CostDom 1 0 0 := by
  have := CostDom.monomial (ν := (0 : ℕ+ →₀ ℕ)) (1 : ℚ)
  simpa [monomial_zero'] using this

/-- A block term written as a monomial times a remainder. -/
theorem block_term {a : ℤ} (ha : 0 < a) (s k : ℕ) (Z : CompleteRing) :
    (-1 : CompleteRing) ^ s * (complete a * monomial (k • sg 1) 1) * Z =
      (-1 : CompleteRing) ^ s * (monomial (sg a.toNat + k • sg 1) 1 * Z) := by
  rw [complete_monomial_sg ha, monomial_mul, one_mul]
  ring

/-- The cost of a block target `h_λ h_1^k · ζ`. -/
theorem costExpo_block {l : ℕ} (hl : 0 < l) (k : ℕ) (ζ : ℕ+ →₀ ℕ) :
    costExpo (sg l + k • sg 1 + ζ) = l ^ 2 + k + costExpo ζ := by
  rw [costExpo_add, costExpo_add, costExpo_nsmul, costExpo_sg hl, costExpo_sg one_pos]
  ring

section Board

variable {x y : ℕ → ℤ} {N : ℕ}
  (hxa : ∀ i j, i < j → j < N → x j < x i) (hya : ∀ i j, i < j → j < N → y j < y i)
  (hr : ∀ i, i < N → y i < x i)
  (hg : ∀ k, k + 1 < N → x (k + 1) - y k = 0 ∨ x (k + 1) - y k = 1)
  (hH : ∀ r c, c + 1 < r → r < N → x r < y c)

theorem muD_succ (n : ℕ) : muD x y (n + 1) = muD x y n + sg (rowLen x y n) := by
  simp [muD, Finset.sum_range_succ]

include hr in
theorem costExpo_muD_split {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ N) :
    (costExpo (muD x y n) : ℤ) = costExpo (muD x y j) + ∑ k ∈ Ico j n, (x k - y k) ^ 2 := by
  rw [costExpo_muD hr hn, costExpo_muD hr (hjn.trans hn), Finset.range_eq_Ico,
    Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le j) hjn]

include hxa hya hr hg hH in
/-- **The least monomial of the leading determinant.** -/
theorem topD_dom : ∀ n, n ≤ N →
    CostDom (topD x y n) n (muD x y n) ∧ (topD x y n).coeff (muD x y n) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | n
    · have h0 : topD x y 0 = 1 := leadDet_zero _
      have hm : muD x y 0 = 0 := by simp [muD]
      rw [h0, hm]
      exact ⟨CostDom.one, by simp⟩
    rw [topD_succ hH n (by omega)]
    have key := CostDom.sum_coeff (range (n + 1))
      (c := fun j => if j = n then (1 : ℚ) else 0) (d := n + 1) (μ := muD x y (n + 1))
      (f := fun j => (-1 : CompleteRing) ^ (n - j) * (topU x y j n * topSub x y j n) *
        topD x y j) ?_
    · refine ⟨key.1, ?_⟩
      rw [key.2, Finset.sum_ite_eq' (range (n + 1)) n, if_pos (by simp)]
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨hDj, hcj⟩ := ih j (by omega) (by omega)
    have hpos : 0 < x j - y n := by
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with h | h
      · subst h; have := hr j (by omega); omega
      · have := hxa j n h (by omega); have := hr n (by omega); omega
    rw [topSub_eq hg n (Nat.lt_succ_iff.mp hj) (by omega), topU,
      block_term hpos (n - j) (ones x y j n) (topD x y j)]
    obtain ⟨hT, hTc⟩ := term_dom hDj (degree_muD j) (x j - y n).toNat (ones x y j n) (n - j)
    have hdeg_mu : (muD x y (n + 1)).degree = n + 1 := degree_muD _
    by_cases hjn : j = n
    · subst hjn
      have h0 : ones x y j j = 0 := by simp [ones]
      have hτ : sg (x j - y j).toNat + ones x y j j • sg 1 + muD x y j = muD x y (j + 1) := by
        rw [h0, zero_smul, add_zero, muD_succ, add_comm]; rfl
      rw [show 1 + ones x y j j + j = j + 1 by omega] at hT
      rw [hτ] at hT hTc
      refine ⟨hT, ?_⟩
      rw [hTc, hcj]; simp
    rw [if_neg hjn]
    have hle := ones_le (x := x) (y := y) j n
    rcases Nat.lt_or_ge (ones x y j n) (n - j) with hlt | hge
    · exact dom_zero hT hdeg_mu (Or.inl (by omega))
    · have hall := all_one_of_ones (show ones x y j n = n - j by omega)
      refine dom_zero hT hdeg_mu (Or.inr ⟨by omega, ?_⟩)
      have hm := merge_lt (N := N) (by omega : j < n) (by omega) hxa hya hall
      have hc1 := costExpo_block (l := (x j - y n).toNat) (by omega) (ones x y j n) (muD x y j)
      have hc2 := costExpo_muD_split hr (x := x) (y := y) (Nat.le_succ_of_le
        (Nat.lt_succ_iff.mp hj)) (by omega : n + 1 ≤ N)
      zify at hc1 ⊢
      rw [hc1, hc2, show ones x y j n = n - j by omega]
      push_cast [show ((x j - y n).toNat : ℤ) = x j - y n by omega]
      push_cast at hm
      linarith

end Board

end SkewRibbonPeriod
