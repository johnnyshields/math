-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopCut.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopCut.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopCut.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.TopDet

/-!
# The least monomial of a physical cut with no window unit

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the claims in "The original unit records and
simultaneous cut signs" that the top part of the cut on the shaved board has a unique least
squared-cost monomial, with a unit coefficient.

Take a strictly decreasing upper Hessenberg board with adjacent gaps in `{0, 1}` and no zero-gap
edge whose common beta lies in `[t, L + t)`.  Let `p` be the last row with `x_p ≥ L + t` and `q`
the first column with `y_q < t`, so `p ≤ q`, every edge in `[p, q)` has gap one, and a marked block
of the cut contains `[p, q]`.  The candidate monomial `τ` is the marked block `[p, q]`, carrying
`h_{λ_0} h_1^{q-p}` with `λ_0 = x_p - y_q - L`, and every other row a singleton.  A larger marked
block costs at least as much (`block_cost`), strictly unless `λ_0 = 1` and it extends `[p, q]` by
a single row across a gap-one edge.  Each of those two ties (`U` on the left, `V` on the right)
carries the opposite sign, so the coefficient of `τ` is `(-1)^{q-p} (1 - U - V)` (`topCut_dom`).

**Differs from the paper's route.**  The paper reads the sign from the factor count of the
central vertex and of the spectators (`eq:all-cut-sign`); here the coefficient is computed
directly by the last-block recursion, including the two ties at `λ_0 = 1`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

section Board

variable {L : ℕ} {t : ℤ} {x y : ℕ → ℤ} {N p q : ℕ}

/-- The candidate least monomial of the leading cut `Cut n`, `n ≥ q + 1`. -/
noncomputable def tauC (L : ℕ) (x y : ℕ → ℤ) (p q n : ℕ) : ℕ+ →₀ ℕ :=
  muD x y p + sg (x p - y q - L).toNat + (q - p) • sg 1 +
    ∑ k ∈ Ico (q + 1) n, sg (rowLen x y k)

open Classical in
/-- The left tie: `λ_0 = 1` and the edge above `p` has gap one. -/
noncomputable def tieU (L : ℕ) (x y : ℕ → ℤ) (p q : ℕ) : ℚ :=
  if x p - y q - L = 1 ∧ 1 ≤ p ∧ x p - y (p - 1) = 1 then 1 else 0

open Classical in
/-- The right tie: `λ_0 = 1` and the edge below `q` has gap one. -/
noncomputable def tieV (L : ℕ) (x y : ℕ → ℤ) (q p n : ℕ) : ℚ :=
  if q + 2 ≤ n ∧ x p - y q - L = 1 ∧ x (q + 1) - y q = 1 then 1 else 0

/-- The coefficient of `τ` in `Cut n`. -/
noncomputable def cofC (L : ℕ) (x y : ℕ → ℤ) (p q n : ℕ) : ℚ :=
  (-1 : ℚ) ^ (q - p) * (1 - tieU L x y p q - tieV L x y q p n)

theorem degree_tauC (hpq : p ≤ q) {n : ℕ} (hn : q + 1 ≤ n) :
    (tauC L x y p q n).degree = n := by
  simp only [tauC, map_add, map_sum, map_nsmul, degree_muD, degree_sg, smul_eq_mul, mul_one,
    sum_const, Nat.card_Ico]
  omega

theorem tauC_succ {n : ℕ} (hn : q + 1 ≤ n) :
    tauC L x y p q (n + 1) = sg (rowLen x y n) + 0 • sg 1 + tauC L x y p q n := by
  unfold tauC
  rw [Finset.sum_Ico_succ_top hn, zero_smul, add_zero]
  abel

variable (hxa : ∀ i j, i < j → j < N → x j < x i) (hya : ∀ i j, i < j → j < N → y j < y i)
  (hr : ∀ i, i < N → y i < x i)
  (hg : ∀ k, k + 1 < N → x (k + 1) - y k = 0 ∨ x (k + 1) - y k = 1)
  (hH : ∀ r c, c + 1 < r → r < N → x r < y c) (hL : 2 ≤ L)
  (hpq : p ≤ q) (hqN : q < N)
  (hxp : (L : ℤ) + t ≤ x p) (hxp' : ∀ i, p < i → i < N → x i < L + t)
  (hyq : y q < t) (hyq' : ∀ j, j < q → t ≤ y j)
  (hz : ∀ k, k + 1 < N → x (k + 1) = y k → ¬ (t ≤ y k ∧ y k < L + t))

include hg hL in
theorem gap_lt_L : ∀ k, k + 1 < N → x (k + 1) - y k < L := by
  intro k hk
  rcases hg k hk with h | h <;> omega

include hg hqN hxp' hyq' hz in
/-- Every edge in `[p, q)` has gap one. -/
theorem gap_one_pq : ∀ k ∈ Ico p q, x (k + 1) - y k = 1 := by
  intro k hk
  rw [Finset.mem_Ico] at hk
  rcases hg k (by omega) with h | h
  · exfalso
    exact hz k (by omega) (by omega)
      ⟨hyq' k hk.2, by have := hxp' (k + 1) (by omega) (by omega); omega⟩
  · exact h

include hyq' in
theorem topMk_zero_of_lt {i n : ℕ} (hn : n < q) : topMk L x y t i n = 0 := by
  unfold topMk
  rw [if_neg]
  have := hyq' n hn
  omega

include hH hg hL hyq' in
/-- The cut has no term before column `q`. -/
theorem topCut_zero_le : ∀ n, n ≤ q → n ≤ N → topCut L x y t n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hnN
    rcases n with _ | n
    · simp [topCut]
    rw [topCut_succ hH (gap_lt_L hg hL) n (by omega)]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j _
      rw [topMk_zero_of_lt hyq' (by omega)]; ring
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [ih j (by omega) (by omega) (by omega)]; ring

include hxa hya in
/-- **The cost of a marked block.** -/
theorem marked_cost {j n : ℕ} (hjp : j ≤ p) (hqn : q ≤ n) (hnN : n < N) (hpq : p ≤ q)
    (h1 : ∀ k ∈ Ico j n, x (k + 1) - y k = 1) (hl0 : 1 ≤ x p - y q - L) :
    (x p - y q - L) ^ 2 + (q - p : ℕ) + ∑ k ∈ Ico j p, (x k - y k) ^ 2 +
        ∑ k ∈ Ico (q + 1) (n + 1), (x k - y k) ^ 2 +
        2 * (x p - y q - L - 1) * ((p - j + (n - q) : ℕ) : ℤ) +
        ((p - j + (n - q) : ℕ) : ℤ) * (((p - j + (n - q) : ℕ) : ℤ) - 1) ≤
      (x j - y n - L) ^ 2 + (n - j : ℕ) := by
  have hdis : Disjoint (Ico j p) (Ico (q + 1) (n + 1)) := by
    rw [Finset.disjoint_left]; intro a ha hb; simp at ha hb; omega
  have hb := block_cost (x p - y q - L) hl0 (Ico j p ∪ Ico (q + 1) (n + 1))
    (fun k => (x k - y k) - 1) (fun k hk => by
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hk
      rcases hk with hk | hk
      · have := len_two_left hxa hya (k := k) (by omega) (h1 k (by simp; omega)); omega
      · have := len_two_right hxa hya (k := k - 1) (by omega)
          (h1 (k - 1) (by simp; omega))
        rw [show k - 1 + 1 = k by omega] at this; omega)
  rw [Finset.sum_union hdis, Finset.sum_union hdis, Finset.card_union_of_disjoint hdis] at hb
  simp only [sub_add_cancel, Nat.card_Ico] at hb
  have htl := tele_left (x := x) (y := y) (j := j) (p - j)
    (fun k hk => h1 k (by simp at hk ⊢; omega))
  have htr := tele_right (x := x) (y := y) (q := q) (n - q)
    (fun k hk => h1 k (by simp at hk ⊢; omega))
  rw [show j + (p - j) = p by omega] at htl
  rw [show q + (n - q) + 1 = n + 1 by omega, show q + (n - q) = n by omega] at htr
  have e : x j - y n - L = (x p - y q - L) + ∑ k ∈ Ico j p, ((x k - y k) - 1) +
      ∑ k ∈ Ico (q + 1) (n + 1), ((x k - y k) - 1) := by linarith
  rw [e]
  have hc : ((n - j : ℕ) : ℤ) = ((p - j + (n + 1 - (q + 1)) : ℕ) : ℤ) + (q - p : ℕ) := by
    push_cast [show p - j + (n + 1 - (q + 1)) = p - j + (n - q) by omega]; omega
  rw [hc, show n + 1 - (q + 1) = n - q by omega]
  rw [show n + 1 - (q + 1) = n - q by omega] at hb
  push_cast at hb ⊢
  linarith

include hr in
theorem costExpo_tauC {n : ℕ} (hpq : p ≤ q) (hqn : q + 1 ≤ n) (hn : n ≤ N)
    (hl0 : 1 ≤ x p - y q - L) :
    (costExpo (tauC L x y p q n) : ℤ) = costExpo (muD x y p) + (x p - y q - L) ^ 2 + (q - p : ℕ) +
      ∑ k ∈ Ico (q + 1) n, (x k - y k) ^ 2 := by
  unfold tauC
  rw [costExpo_add, costExpo_add, costExpo_add, costExpo_nsmul, costExpo_sg one_pos,
    costExpo_sg (by omega), costExpo_sum]
  push_cast [show (((x p - y q - L).toNat : ℕ) : ℤ) = x p - y q - L by omega]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [costExpo_sg (rowLen_pos hr (by omega))]
    push_cast
    rw [rowLen_cast hr (by omega)]

/-- The marked block term `± h_λ h_1^k · D j`. -/
theorem mk_term {j n : ℕ} (hjn : j ≤ n) (hn : n < N) :
    (-1 : CompleteRing) ^ (n - j) * (topMk L x y t j n * topSub x y j n) * topD x y j =
      if y n < t ∧ t ≤ x j - L then
        (-1 : CompleteRing) ^ (n - j) * (complete (x j - y n - L) * topSub x y j n) * topD x y j
      else 0 := by
  unfold topMk
  split_ifs <;> ring


open Classical in
/-- The coefficient of `τ` contributed by the marked block `[j, n]`. -/
noncomputable def cofB (L : ℕ) (x y : ℕ → ℤ) (p q j n : ℕ) : ℚ :=
  if j = p ∧ n = q then (-1 : ℚ) ^ (q - p)
  else if j + 1 = p ∧ n = q then -(-1 : ℚ) ^ (q - p) * tieU L x y p q
  else if j = p ∧ n = q + 1 then -(-1 : ℚ) ^ (q - p) * tieV L x y q p (n + 1)
  else 0

theorem cofB_main : cofB L x y p q p q = (-1 : ℚ) ^ (q - p) := by simp [cofB]

theorem cofB_left {j : ℕ} (h : j + 1 = p) :
    cofB L x y p q j q = -(-1 : ℚ) ^ (q - p) * tieU L x y p q := by
  unfold cofB; rw [if_neg (by omega), if_pos ⟨h, rfl⟩]

theorem cofB_right :
    cofB L x y p q p (q + 1) = -(-1 : ℚ) ^ (q - p) * tieV L x y q p (q + 1 + 1) := by
  unfold cofB; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, rfl⟩]

theorem cofB_supp {j n : ℕ} (h : cofB L x y p q j n ≠ 0) :
    (j = p ∧ n = q) ∨
      (j + 1 = p ∧ n = q ∧ (x p - y q - L = 1 ∧ 1 ≤ p ∧ x p - y (p - 1) = 1)) ∨
      (j = p ∧ n = q + 1 ∧ (q + 2 ≤ n + 1 ∧ x p - y q - L = 1 ∧ x (q + 1) - y q = 1)) := by
  unfold cofB at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨h2.1, h2.2, ?_⟩)
    unfold tieU at h; split_ifs at h with h4
    · exact h4
    · simp at h
  · refine Or.inr (Or.inr ⟨h3.1, h3.2, ?_⟩)
    unfold tieV at h; split_ifs at h with h4
    · exact h4
    · simp at h
  · exact absurd rfl h

theorem cofB_split (hpq : p ≤ q) {n : ℕ} (hqn : q ≤ n) :
    ∑ j ∈ range (n + 1), cofB L x y p q j n =
      (if n = q then (-1 : ℚ) ^ (q - p) - (-1 : ℚ) ^ (q - p) * tieU L x y p q else 0) +
        (if n = q + 1 then -(-1 : ℚ) ^ (q - p) * tieV L x y q p (n + 1) else 0) := by
  have hpt : ∀ j, cofB L x y p q j n =
      (if j = p then ((if n = q then (-1 : ℚ) ^ (q - p) else 0) +
        (if n = q + 1 then -(-1 : ℚ) ^ (q - p) * tieV L x y q p (n + 1) else 0)) else 0) +
      (if j + 1 = p then (if n = q then -(-1 : ℚ) ^ (q - p) * tieU L x y p q else 0) else 0) := by
    intro j
    unfold cofB
    split_ifs <;> first | (exfalso; omega) | ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib,
    Finset.sum_ite_eq' (range (n + 1)) p, if_pos (Finset.mem_range.mpr (by omega))]
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    have hU : tieU L x y 0 q = 0 := by unfold tieU; rw [if_neg (by omega)]
    rw [Finset.sum_eq_zero (fun j _ => by rw [if_neg (by omega)]), hU]
    split_ifs <;> first | ring | omega
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have : ∀ j, (if j + 1 = p' + 1 then (if n = q then -(-1 : ℚ) ^ (q - (p' + 1)) *
        tieU L x y (p' + 1) q else 0) else 0) =
        if p' = j then (if n = q then -(-1 : ℚ) ^ (q - (p' + 1)) *
        tieU L x y (p' + 1) q else 0) else 0 := by
      intro j; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_ite_eq (range (n + 1)) p',
      if_pos (Finset.mem_range.mpr (by omega))]
    split_ifs <;> first | ring | omega

theorem cofC_step (hpq : p ≤ q) {n : ℕ} (hqn : q ≤ n) :
    (if q + 1 ≤ n then cofC L x y p q n else 0) + ∑ j ∈ range (n + 1), cofB L x y p q j n =
      cofC L x y p q (n + 1) := by
  rw [cofB_split hpq hqn]
  unfold cofC tieV
  rcases (show n = q ∨ n = q + 1 ∨ q + 2 ≤ n by omega) with h | h | h
  · subst h
    simp only [show ¬ (n + 1 ≤ n) by omega, if_false, if_true, show ¬ (n = n + 1) by omega,
      show ¬ (n + 2 ≤ n + 1) by omega, false_and]
    ring
  · subst h
    simp only [le_refl, if_true, show ¬ (q + 1 = q) by omega, if_false,
      show ¬ (q + 2 ≤ q + 1) by omega, false_and, show q + 2 ≤ q + 1 + 1 by omega, true_and]
    split_ifs <;> ring
  · simp only [show q + 1 ≤ n by omega, if_true, show ¬ (n = q) by omega,
      show ¬ (n = q + 1) by omega, if_false, show q + 2 ≤ n by omega,
      show q + 2 ≤ n + 1 by omega, true_and]
    ring

include hxa hya hr hg hH hL hpq hqN hxp hxp' hyq hyq' hz in
/-- **The least monomial of the cut.** -/
theorem topCut_dom : ∀ n, q + 1 ≤ n → n ≤ N →
    CostDom (topCut L x y t n) n (tauC L x y p q n) ∧
      (topCut L x y t n).coeff (tauC L x y p q n) = cofC L x y p q n := by
  have hgL := gap_lt_L hg hL
  have hone := gap_one_pq hg hqN hxp' hyq' hz
  have hl0 : 1 ≤ x p - y q - L := by omega
  have hl0n : 0 < (x p - y q - L).toNat := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hqn hnN
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hnN' : n < N := by omega
    have hdegτ := degree_tauC (L := L) (x := x) (y := y) hpq hqn
    rw [topCut_succ hH hgL n hnN']
    -- the unmarked blocks
    have hA := CostDom.sum_coeff (range (n + 1)) (d := n + 1) (μ := tauC L x y p q (n + 1))
      (c := fun j => if j = n ∧ q + 1 ≤ n then cofC L x y p q n else 0)
      (f := fun j => (-1 : CompleteRing) ^ (n - j) * (topU x y j n * topSub x y j n) *
        topCut L x y t j) (by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hjq : j ≤ q
      · rw [topCut_zero_le hg hH hL hyq' j hjq (by omega), mul_zero,
          if_neg (by omega)]
        exact ⟨CostDom.zero, by simp⟩
      obtain ⟨hCj, hcj⟩ := ih j (by omega) (by omega) (by omega)
      have hpos : 0 < x j - y n := by
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with h | h
        · subst h; have := hr j (by omega); omega
        · have := hxa j n h (by omega); have := hr n (by omega); omega
      rw [topSub_eq hg n (Nat.lt_succ_iff.mp hj) (by omega), topU,
        block_term hpos (n - j) (ones x y j n) (topCut L x y t j)]
      obtain ⟨hT, hTc⟩ := term_dom hCj (degree_tauC hpq (by omega)) (x j - y n).toNat
        (ones x y j n) (n - j)
      by_cases hjn : j = n
      · subst hjn
        have h0 : ones x y j j = 0 := by simp [ones]
        have hτ : sg (x j - y j).toNat + ones x y j j • sg 1 + tauC L x y p q j =
            tauC L x y p q (j + 1) := by
          rw [h0, tauC_succ (by omega), zero_smul]; rfl
        rw [show 1 + ones x y j j + j = j + 1 by omega] at hT
        rw [hτ] at hT hTc
        refine ⟨hT, ?_⟩
        rw [hTc, hcj, if_pos ⟨rfl, by omega⟩]; simp
      rw [if_neg (by omega)]
      have hle := ones_le (x := x) (y := y) j n
      rcases Nat.lt_or_ge (ones x y j n) (n - j) with hlt | hge
      · exact dom_zero hT hdegτ (Or.inl (by omega))
      · have hall := all_one_of_ones (show ones x y j n = n - j by omega)
        refine dom_zero hT hdegτ (Or.inr ⟨by omega, ?_⟩)
        have hm := merge_lt (N := N) (by omega : j < n) (by omega) hxa hya hall
        have hc1 := costExpo_block (l := (x j - y n).toNat) (by omega) (ones x y j n)
          (tauC L x y p q j)
        have hc2 := costExpo_tauC hr (n := n + 1) hpq (by omega) (by omega) hl0
        have hc3 := costExpo_tauC hr (n := j) hpq (by omega) (by omega) hl0
        have hsplit : ∑ k ∈ Ico (q + 1) (n + 1), (x k - y k) ^ 2 =
            ∑ k ∈ Ico (q + 1) j, (x k - y k) ^ 2 + ∑ k ∈ Ico j (n + 1), (x k - y k) ^ 2 :=
          (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
        zify at hc1 ⊢
        rw [hc1, hc2, hc3, hsplit, show ones x y j n = n - j by omega]
        push_cast [show ((x j - y n).toNat : ℤ) = x j - y n by omega]
        push_cast at hm
        linarith)
    -- the marked blocks
    have hB := CostDom.sum_coeff (range (n + 1)) (d := n + 1) (μ := tauC L x y p q (n + 1))
      (c := fun j => cofB L x y p q j n)
      (f := fun j => (-1 : CompleteRing) ^ (n - j) * (topMk L x y t j n * topSub x y j n) *
        topD x y j) (by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [mk_term (Nat.lt_succ_iff.mp hj) hnN']
      have hsupp := cofB_supp (L := L) (x := x) (y := y) (p := p) (q := q) (j := j) (n := n)
      by_cases hmk : y n < t ∧ t ≤ x j - L
      swap
      · rw [if_neg hmk]
        refine ⟨CostDom.zero, ?_⟩
        rw [MvPolynomial.coeff_zero]
        by_contra hc
        apply hmk
        have h12 : q ≤ n ∧ j ≤ p := by
          rcases hsupp (Ne.symm hc) with h | h | h <;> omega
        refine ⟨?_, ?_⟩
        · rcases Nat.eq_or_lt_of_le h12.1 with h | h
          · subst h; exact hyq
          · have := hya q n h hnN'; omega
        · rcases Nat.eq_or_lt_of_le h12.2 with h | h
          · subst h; omega
          · have := hxa j p h (by omega); omega
      rw [if_pos hmk]
      have hjp : j ≤ p := by
        by_contra h; have := hxp' j (by omega) (by omega); omega
      have hqn' : q ≤ n := by
        by_contra h; have := hyq' n (by omega); omega
      obtain ⟨hDj, hcj⟩ := topD_dom hxa hya hr hg hH j (by omega)
      have hpos : 0 < x j - y n - L := by omega
      rw [topSub_eq hg n (Nat.lt_succ_iff.mp hj) (by omega),
        block_term hpos (n - j) (ones x y j n) (topD x y j)]
      obtain ⟨hT, hTc⟩ := term_dom hDj (degree_muD j) (x j - y n - L).toNat
        (ones x y j n) (n - j)
      have hle := ones_le (x := x) (y := y) j n
      rcases Nat.lt_or_ge (ones x y j n) (n - j) with hlt | hge
      · -- some edge in `[j, n)` has gap zero: lower degree
        have hz' := dom_zero hT hdegτ (Or.inl (by omega))
        refine ⟨hz'.1, ?_⟩
        rw [hz'.2]
        by_contra hc
        have hall : ∀ k ∈ Ico j n, x (k + 1) - y k = 1 := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          rcases hsupp (Ne.symm hc) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact hone k (by simp; omega)
          · rcases Nat.eq_or_lt_of_le hk.1 with h | h
            · subst h
              rw [show j + 1 = p by omega]
              have := h3.2.2; rwa [show p - 1 = j by omega] at this
            · exact hone k (by simp; omega)
          · rcases Nat.lt_or_ge k q with h | h
            · exact hone k (by simp; omega)
            · rw [show k = q by omega]; exact h3.2.2
        rw [ones_of_all_one hall] at hlt; omega
      have hall := all_one_of_ones (show ones x y j n = n - j by omega)
      have hones : ones x y j n = n - j := by omega
      have hmc := marked_cost hxa hya (j := j) (n := n) hjp hqn' hnN' hpq hall hl0
      have hc1 := costExpo_block (l := (x j - y n - L).toNat) (by omega) (ones x y j n)
        (muD x y j)
      have hc2 := costExpo_tauC hr (n := n + 1) hpq (by omega) (by omega) hl0
      have hc3 := costExpo_muD_split hr (x := x) (y := y) hjp (by omega : p ≤ N)
      have hcost : (costExpo (tauC L x y p q (n + 1)) : ℤ) +
          2 * (x p - y q - L - 1) * ((p - j + (n - q) : ℕ) : ℤ) +
          ((p - j + (n - q) : ℕ) : ℤ) * (((p - j + (n - q) : ℕ) : ℤ) - 1) ≤
          costExpo (sg (x j - y n - L).toNat + ones x y j n • sg 1 + muD x y j) := by
        zify at hc1
        rw [hc1, hc2, hc3, hones]
        push_cast [show ((x j - y n - L).toNat : ℤ) = x j - y n - L by omega]
        push_cast at hmc
        linarith
      rw [show 1 + ones x y j n + j = n + 1 by omega] at hT
      by_cases hS : p - j + (n - q) = 0
      · -- the block `[p, q]` itself
        have hjp' : j = p := by omega
        have hnq : n = q := by omega
        subst hjp' hnq
        have hτ : sg (x j - y n - L).toNat + ones x y j n • sg 1 + muD x y j =
            tauC L x y j n (n + 1) := by
          rw [hones]; simp [tauC]; abel
        rw [hτ] at hT hTc
        refine ⟨hT, ?_⟩
        rw [hTc, hcj, cofB_main]; simp
      by_cases htie : x p - y q - L = 1 ∧ p - j + (n - q) = 1
      · -- a tie: one extra row across a gap-one edge, with `λ_0 = 1`
        rcases (show (j + 1 = p ∧ n = q) ∨ (j = p ∧ n = q + 1) by omega) with
          ⟨hj1, hnq⟩ | ⟨hj1, hnq⟩
        · subst hnq
          have hgj := hall j (by simp; omega)
          rw [hj1] at hgj
          have hu : x p - y (p - 1) = 1 := by rwa [show p - 1 = j by omega]
          have hτ : sg (x j - y n - L).toNat + ones x y j n • sg 1 + muD x y j =
              tauC L x y p n (n + 1) := by
            have e1 : x j - y n - L = x j - y j := by omega
            have e2 : n - j = (n - p) + 1 := by omega
            rw [hones, e1, e2, add_nsmul, one_nsmul, ← hj1]
            simp only [tauC, Finset.Ico_self, Finset.sum_empty, add_zero, muD_succ]
            have hxj : x (j + 1) = x p := by rw [hj1]
            rw [show (x (j + 1) - y n - L).toNat = 1 by omega]
            unfold rowLen
            abel
          rw [hτ] at hT hTc
          refine ⟨hT, ?_⟩
          rw [hTc, hcj, cofB_left hj1, tieU, if_pos ⟨htie.1, by omega, hu⟩,
            show n - j = (n - p) + 1 by omega, pow_succ]
          ring
        · subst hj1 hnq
          have hv : x (q + 1) - y q = 1 := hall q (by simp; omega)
          have hτ : sg (x j - y (q + 1) - L).toNat + ones x y j (q + 1) • sg 1 + muD x y j =
              tauC L x y j q (q + 1 + 1) := by
            have e1 : x j - y (q + 1) - L = x (q + 1) - y (q + 1) := by omega
            rw [hones, e1, show q + 1 - j = (q - j) + 1 by omega, add_nsmul, one_nsmul]
            simp only [tauC, Finset.sum_Ico_succ_top (le_refl (q + 1)), Finset.Ico_self,
              Finset.sum_empty, zero_add]
            rw [show (x j - y q - L).toNat = 1 by omega]
            unfold rowLen
            abel
          rw [hτ] at hT hTc
          refine ⟨hT, ?_⟩
          rw [hTc, hcj, cofB_right, tieV, if_pos ⟨by omega, htie.1, hv⟩,
            show q + 1 - j = (q - j) + 1 by omega, pow_succ]
          ring
      · -- strictly more expensive
        have hlt : costExpo (tauC L x y p q (n + 1)) <
            costExpo (sg (x j - y n - L).toNat + ones x y j n • sg 1 + muD x y j) := by
          have : 0 < 2 * (x p - y q - L - 1) * ((p - j + (n - q) : ℕ) : ℤ) +
              ((p - j + (n - q) : ℕ) : ℤ) * (((p - j + (n - q) : ℕ) : ℤ) - 1) := by
            rcases (show 2 ≤ p - j + (n - q) ∨ p - j + (n - q) = 1 by omega) with h | h
            · have : (2 : ℤ) ≤ ((p - j + (n - q) : ℕ) : ℤ) := by exact_mod_cast h
              have : 0 ≤ 2 * (x p - y q - L - 1) * ((p - j + (n - q) : ℕ) : ℤ) :=
                mul_nonneg (by omega) (by omega)
              nlinarith
            · have : 2 ≤ x p - y q - L := by
                by_contra hc; exact htie ⟨by omega, h⟩
              rw [h]; push_cast; omega
          have := hcost
          zify; linarith
        have hz' := dom_zero hT hdegτ (Or.inr ⟨rfl, hlt⟩)
        refine ⟨hz'.1, ?_⟩
        rw [hz'.2]
        by_contra hc
        rcases hsupp (Ne.symm hc) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · omega
        · exact htie ⟨h3.1, by omega⟩
        · exact htie ⟨h3.2.1, by omega⟩)
    obtain ⟨hAd, hAc⟩ := hA
    obtain ⟨hBd, hBc⟩ := hB
    refine ⟨hAd.add hBd, ?_⟩
    rw [MvPolynomial.coeff_add, hAc, hBc, ← cofC_step hpq (show q ≤ n by omega)]
    congr 1
    by_cases h : q + 1 ≤ n
    · simp only [h, and_true, if_true]
      rw [Finset.sum_ite_eq' (range (n + 1)) n, if_pos (Finset.mem_range.mpr (by omega))]
    · simp [h]

end Board

end SkewRibbonPeriod
