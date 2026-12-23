-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Monomials.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Monomials.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Monomials.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.SegmentMask

/-!
# Monomials, squared row cost and coefficients of a ribbon polynomial

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the least squared-row-cost argument behind
`eq:vertex-saturation`.

The coarsening `K` of a ribbon of area `N` contributes the monomial `∏ H_len` with exponent
`ribExpo N K`.  The squared row cost `ribCost N K = ∑ len²` and the number of blocks are functions
of the monomial.  A strict sub-coarsening has strictly larger cost.  Consequently the coefficient
of a monomial `μ` in `Q_E(N)` is `(-1)^{|K|}` times the number of `K` realizing `μ`, and for `μ`
of minimal cost it is `(-1)^{|E|}` if `μ` is the diagonal monomial of `E` and `0` otherwise.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

/-- The exponent of the monomial `∏ H_len` of the coarsening `K` of an area-`N` ribbon. -/
noncomputable def ribExpo (N : ℕ) (K : Finset ℕ) : ℕ+ →₀ ℕ :=
  (((cutList K N).zip (cutList K N).tail).map
    fun p => Finsupp.single (Nat.toPNat' (p.1 - p.2)) 1).sum

/-- The squared row cost of the coarsening `K` of an area-`N` ribbon. -/
def ribCost (N : ℕ) (K : Finset ℕ) : ℕ :=
  (((cutList K N).zip (cutList K N).tail).map fun p => (p.1 - p.2) ^ 2).sum

theorem ribExpo_insert (N i : ℕ) (K : Finset ℕ) (hK : ∀ k ∈ K, k < i) :
    ribExpo N (insert i K) = Finsupp.single (Nat.toPNat' (N - i)) 1 + ribExpo i K := by
  have hi : i ∉ K := fun h => lt_irrefl _ (hK i h)
  unfold ribExpo cutList
  rw [Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (hK b hb).le) hi]
  simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]

theorem ribCost_insert (N i : ℕ) (K : Finset ℕ) (hK : ∀ k ∈ K, k < i) :
    ribCost N (insert i K) = (N - i) ^ 2 + ribCost i K := by
  have hi : i ∉ K := fun h => lt_irrefl _ (hK i h)
  unfold ribCost cutList
  rw [Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (hK b hb).le) hi]
  simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]

theorem ribExpo_empty (N : ℕ) : ribExpo N ∅ = Finsupp.single (Nat.toPNat' N) 1 := by
  simp [ribExpo, cutList]

theorem ribCost_empty (N : ℕ) : ribCost N ∅ = N ^ 2 := by
  simp [ribCost, cutList]

theorem complete_eq_monomial {n : ℕ} (hn : 0 < n) :
    complete (n : ℤ) = monomial (Finsupp.single (Nat.toPNat' n) 1) (1 : ℚ) := by
  have h := complete_nat (Nat.toPNat' n)
  have e : ((Nat.toPNat' n : ℕ+) : ℕ) = n := by
    simp [Nat.toPNat'_coe, hn]
  rw [e] at h
  rw [h]; rfl

/-- The monomial of a coarsening. -/
theorem ribMon_eq_monomial : ∀ (K : Finset ℕ) (N : ℕ), 0 < N → (∀ k ∈ K, 0 < k ∧ k < N) →
    ribMon N K = monomial (ribExpo N K) 1 := by
  intro K
  induction K using Finset.induction_on_max with
  | empty =>
    intro N hN _
    rw [ribMon_empty, ribExpo_empty, complete_eq_monomial hN]
  | insert a s hlt ih =>
    intro N hN hK
    have ha := hK a (Finset.mem_insert_self _ _)
    have hs : ∀ k ∈ s, k < a := hlt
    rw [ribMon_insert N a s hs, ribExpo_insert N a s hs,
      ih a ha.1 (fun k hk => ⟨(hK k (Finset.mem_insert_of_mem hk)).1, hs k hk⟩)]
    have : ((N : ℤ) - a) = ((N - a : ℕ) : ℤ) := by rw [Nat.cast_sub ha.2.le]
    rw [this, complete_eq_monomial (by omega), monomial_mul, one_mul]

/-- Inserting a cut above all existing cuts strictly lowers the cost. -/
theorem ribCost_insert_lt : ∀ (K : Finset ℕ) (a N : ℕ), (∀ k ∈ K, k < a) → 0 < a → a < N →
    ribCost N (insert a K) < ribCost N K := by
  intro K
  induction K using Finset.induction_on_max with
  | empty =>
    intro a N _ ha hN
    rw [ribCost_insert N a ∅ (by simp), ribCost_empty, ribCost_empty]
    zify [hN.le, ha.le]
    nlinarith
  | insert k s hlt _ =>
    intro a N hK ha hN
    have hk : k < a := hK k (Finset.mem_insert_self _ _)
    have hs : ∀ x ∈ s, x < k := hlt
    have hKa : ∀ x ∈ insert k s, x < a := hK
    rw [ribCost_insert N a (insert k s) hKa, ribCost_insert a k s hs, ribCost_insert N k s hs]
    zify [hN.le, hk.le, (show k ≤ N by omega)]
    nlinarith

/-- A strict sub-coarsening has strictly larger squared row cost. -/
theorem ribCost_le_lt : ∀ (E : Finset ℕ) (N : ℕ) (K : Finset ℕ), (∀ k ∈ E, 0 < k ∧ k < N) →
    K ⊆ E → ribCost N E ≤ ribCost N K ∧ (K ≠ E → ribCost N E < ribCost N K) := by
  intro E
  induction E using Finset.induction_on_max with
  | empty =>
    intro N K _ hKE
    have : K = ∅ := Finset.subset_empty.mp hKE
    subst this
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  | insert a s hlt ih =>
    intro N K hE hKE
    have ha := hE a (Finset.mem_insert_self _ _)
    have hs : ∀ k ∈ s, k < a := hlt
    have hsE : ∀ k ∈ s, 0 < k ∧ k < a := fun k hk => ⟨(hE k (Finset.mem_insert_of_mem hk)).1, hs k hk⟩
    have han : a ∉ s := fun h => lt_irrefl _ (hs a h)
    by_cases haK : a ∈ K
    · set K' := K.erase a with hK'
      have hKK : K = insert a K' := (Finset.insert_erase haK).symm
      have hK's : K' ⊆ s := by
        intro x hx
        have := hKE (Finset.mem_of_mem_erase hx)
        rw [Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd h (Finset.ne_of_mem_erase hx)
        · exact h
      have hK'lt : ∀ k ∈ K', k < a := fun k hk => hs k (hK's hk)
      rw [hKK, ribCost_insert N a K' hK'lt, ribCost_insert N a s hs]
      obtain ⟨h1, h2⟩ := ih a K' hsE hK's
      refine ⟨by omega, fun hne => ?_⟩
      have : K' ≠ s := by
        intro h; exact hne (congrArg (insert a) h)
      have := h2 this
      omega
    · have hKs : K ⊆ s := by
        intro x hx
        have := hKE hx
        rw [Finset.mem_insert] at this
        rcases this with h | h
        · subst h; exact absurd hx haK
        · exact h
      have hKlt : ∀ k ∈ K, k < a := fun k hk => hs k (hKs hk)
      have hne : K ≠ insert a s := by
        intro h; apply haK; rw [h]; exact Finset.mem_insert_self _ _
      have h1 := (ih a K hsE hKs).1
      have h2 := ribCost_insert_lt K a N hKlt ha.1 ha.2
      rw [ribCost_insert N a K hKlt] at h2
      rw [ribCost_insert N a s hs]
      refine ⟨by omega, fun _ => by omega⟩

/-- The squared row cost of a monomial. -/
noncomputable def costExpo (e : ℕ+ →₀ ℕ) : ℕ := e.sum fun n k => k * (n : ℕ) ^ 2

/-- The number of factors of a monomial. -/
noncomputable def degExpo (e : ℕ+ →₀ ℕ) : ℕ := e.sum fun _ k => k

theorem costExpo_add (e f : ℕ+ →₀ ℕ) : costExpo (e + f) = costExpo e + costExpo f := by
  unfold costExpo
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem degExpo_add (e f : ℕ+ →₀ ℕ) : degExpo (e + f) = degExpo e + degExpo f := by
  unfold degExpo
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem costExpo_single {n : ℕ} (hn : 0 < n) :
    costExpo (Finsupp.single (Nat.toPNat' n) 1) = n ^ 2 := by
  unfold costExpo
  rw [Finsupp.sum_single_index (by simp)]
  simp [Nat.toPNat'_coe, hn]

theorem degExpo_single (n : ℕ) : degExpo (Finsupp.single (Nat.toPNat' n) 1) = 1 := by
  unfold degExpo
  rw [Finsupp.sum_single_index (by simp)]

theorem costExpo_ribExpo : ∀ (K : Finset ℕ) (N : ℕ), 0 < N → (∀ k ∈ K, 0 < k ∧ k < N) →
    costExpo (ribExpo N K) = ribCost N K := by
  intro K
  induction K using Finset.induction_on_max with
  | empty =>
    intro N hN _
    rw [ribExpo_empty, ribCost_empty, costExpo_single hN]
  | insert a s hlt ih =>
    intro N hN hK
    have ha := hK a (Finset.mem_insert_self _ _)
    have hs : ∀ k ∈ s, k < a := hlt
    rw [ribExpo_insert N a s hs, ribCost_insert N a s hs, costExpo_add,
      costExpo_single (by omega),
      ih a ha.1 (fun k hk => ⟨(hK k (Finset.mem_insert_of_mem hk)).1, hs k hk⟩)]

theorem degExpo_ribExpo : ∀ (K : Finset ℕ) (N : ℕ), 0 < N → (∀ k ∈ K, 0 < k ∧ k < N) →
    degExpo (ribExpo N K) = K.card + 1 := by
  intro K
  induction K using Finset.induction_on_max with
  | empty =>
    intro N hN _
    rw [ribExpo_empty, degExpo_single]; simp
  | insert a s hlt ih =>
    intro N hN hK
    have ha := hK a (Finset.mem_insert_self _ _)
    have hs : ∀ k ∈ s, k < a := hlt
    have han : a ∉ s := fun h => lt_irrefl _ (hs a h)
    rw [ribExpo_insert N a s hs, degExpo_add, degExpo_single,
      ih a ha.1 (fun k hk => ⟨(hK k (Finset.mem_insert_of_mem hk)).1, hs k hk⟩),
      Finset.card_insert_of_notMem han]
    ring

theorem coeff_ribQ (C : Finset ℕ) {N : ℕ} (hN : 0 < N) (e0 : ℕ+ →₀ ℕ) :
    (ribQ C N).coeff e0 = ∑ K ∈ ((Ioo 0 N).filter (· ∈ C)).powerset,
      (-1 : ℚ) ^ K.card * (if ribExpo N K = e0 then 1 else 0) := by
  unfold ribQ
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.mem_powerset] at hK
  have hK' : ∀ k ∈ K, 0 < k ∧ k < N := fun k hk => by
    have := Finset.mem_Ioo.mp (Finset.mem_filter.mp (hK hk)).1
    exact this
  rw [ribMon_eq_monomial K N hN hK']
  have : (-1 : CompleteRing) ^ K.card = MvPolynomial.C ((-1 : ℚ) ^ K.card) := by simp [map_pow]
  rw [this, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]

/-- For a monomial of cost at most that of the diagonal of `E`, its coefficient in `Q_E(N)` is the
signed indicator of the diagonal monomial. -/
theorem coeff_ribQ_min (E : Finset ℕ) {N : ℕ} (hN : 0 < N) (hE : ∀ k ∈ E, 0 < k ∧ k < N)
    (e0 : ℕ+ →₀ ℕ) (hc : costExpo e0 ≤ ribCost N E) :
    (ribQ E N).coeff e0 = (-1 : ℚ) ^ E.card * (if ribExpo N E = e0 then 1 else 0) := by
  rw [coeff_ribQ E hN]
  have hf : (Ioo 0 N).filter (· ∈ E) = E := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨hE k h, h⟩
  rw [hf, Finset.sum_eq_single E]
  · intro K hK hne
    rw [Finset.mem_powerset] at hK
    have hlt := (ribCost_le_lt E N K hE hK).2 hne
    have hK' : ∀ k ∈ K, 0 < k ∧ k < N := fun k hk => hE k (hK hk)
    rw [if_neg, mul_zero]
    intro h
    have := costExpo_ribExpo K N hN hK'
    rw [h] at this
    omega
  · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h

end SkewRibbonPeriod
