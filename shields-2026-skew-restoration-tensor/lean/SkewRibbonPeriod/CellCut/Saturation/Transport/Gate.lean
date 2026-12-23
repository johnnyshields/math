-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Gate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Gate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Gate.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.VertexSaturation
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# A vanishing derivative forbids a block of that length

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`): "For any ribbon, `∂_{H_j} Q = 0` exactly when there is
no contiguous row interval of weight `j`", used for the creation zero `∂_{H_{L-1}} Q_{β_0} = 0` of
`eq:ribbon-vertex-gates`.

All coarsening occurrences of one monomial have the same number of factors, so they have the same
sign and cannot cancel.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

theorem pderiv_ne_zero_of_mem_support (i : ℕ+) (f : CompleteRing) (s : ℕ+ →₀ ℕ)
    (hs : s ∈ f.support) (hi : 1 ≤ s i) : pderiv i f ≠ 0 := by
  intro h
  have key : (pderiv i f).coeff (s - Finsupp.single i 1) = f.coeff s * (s i : ℚ) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    simp only [pderiv_monomial, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single s]
    · rw [if_pos rfl]
    · intro t _ ht
      split_ifs with h1
      · have : t i = 0 := by
          by_contra hne
          apply ht
          ext j
          have h2 := DFunLike.congr_fun h1 j
          by_cases hj : i = j
          · subst hj; simp [Finsupp.tsub_apply] at h2; omega
          · simp [Finsupp.tsub_apply, Finsupp.single_apply, hj] at h2; omega
        simp [this]
      · rfl
    · intro hn; exact absurd hs hn
  rw [h, MvPolynomial.coeff_zero] at key
  have h1 : f.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have h2 : (s i : ℚ) ≠ 0 := by exact_mod_cast (by omega : s i ≠ 0)
  exact mul_ne_zero h1 h2 key.symm

theorem ribExpo_block : ∀ (K : Finset ℕ) (N : ℕ), (∀ k ∈ K, 0 < k ∧ k < N) → ∀ a b : ℕ,
    (a = 0 ∨ a ∈ K) → (b = N ∨ b ∈ K) → a < b → (∀ k ∈ K, ¬ (a < k ∧ k < b)) →
    1 ≤ ribExpo N K (Nat.toPNat' (b - a)) := by
  intro K
  induction K using Finset.induction_on_max with
  | empty =>
    intro N _ a b ha hb hab _
    have ha0 : a = 0 := by simpa using ha
    have hbN : b = N := by simpa using hb
    subst ha0; subst hbN
    rw [ribExpo_empty]; simp
  | insert x s hlt ih =>
    intro N hK a b ha hb hab hbetween
    have hx := hK x (Finset.mem_insert_self _ _)
    have hs : ∀ k ∈ s, k < x := hlt
    rw [ribExpo_insert N x s hs, Finsupp.add_apply]
    by_cases hbN : b = N
    · subst hbN
      by_cases hax : a = x
      · subst hax
        have : 1 ≤ (Finsupp.single (Nat.toPNat' (b - a)) 1 : ℕ+ →₀ ℕ) (Nat.toPNat' (b - a)) := by simp
        omega
      · exfalso
        have hax' : a < x := by
          rcases ha with h | h
          · omega
          · rcases Finset.mem_insert.mp h with h | h
            · exact absurd h hax
            · exact hs a h
        exact hbetween x (Finset.mem_insert_self _ _) ⟨hax', hx.2⟩
    · have hbK : b ∈ insert x s := by
        rcases hb with h | h
        · exact absurd h hbN
        · exact h
      have hbx : b ≤ x := by
        rcases Finset.mem_insert.mp hbK with h | h
        · omega
        · exact (hs b h).le
      have has : a = 0 ∨ a ∈ s := by
        rcases ha with h | h
        · exact Or.inl h
        · rcases Finset.mem_insert.mp h with h | h
          · omega
          · exact Or.inr h
      have hbs : b = x ∨ b ∈ s := by
        rcases Finset.mem_insert.mp hbK with h | h
        · exact Or.inl h
        · exact Or.inr h
      have := ih x (fun k hk => ⟨(hK k (Finset.mem_insert_of_mem hk)).1, hs k hk⟩) a b has hbs hab
        (fun k hk => hbetween k (Finset.mem_insert_of_mem hk))
      omega

theorem ribQ_coeff_ne_zero (C : Finset ℕ) {N : ℕ} (hN : 0 < N) (K : Finset ℕ)
    (hKC : K ⊆ (Ioo 0 N).filter (· ∈ C)) : (ribQ C N).coeff (ribExpo N K) ≠ 0 := by
  have hK' : ∀ k ∈ K, 0 < k ∧ k < N := fun k hk => by
    have := Finset.mem_Ioo.mp (Finset.mem_filter.mp (hKC hk)).1
    exact this
  rw [coeff_ribQ C hN]
  have : ∀ K' ∈ ((Ioo 0 N).filter (· ∈ C)).powerset,
      (-1 : ℚ) ^ K'.card * (if ribExpo N K' = ribExpo N K then 1 else 0) =
      if ribExpo N K' = ribExpo N K then (-1 : ℚ) ^ K.card else 0 := by
    intro K' hK'm
    rw [Finset.mem_powerset] at hK'm
    by_cases h : ribExpo N K' = ribExpo N K
    · have h1 := degExpo_ribExpo K' N hN (fun k hk => by
        have := Finset.mem_Ioo.mp (Finset.mem_filter.mp (hK'm hk)).1
        exact this)
      have h2 := degExpo_ribExpo K N hN hK'
      rw [h] at h1
      have : K'.card = K.card := by omega
      simp [h, this]
    · simp [h]
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < (((Ioo 0 N).filter (· ∈ C)).powerset.filter
      (fun K' => ribExpo N K' = ribExpo N K)).card := by
    rw [Finset.card_pos]
    exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKC, rfl⟩⟩
  apply mul_ne_zero
  · exact_mod_cast hpos.ne'
  · exact pow_ne_zero _ (by norm_num)

/-- **A vanishing derivative forbids a block.**  If `∂_{H_i} Q_C(N) = 0`, no two boundary positions
of the ribbon are at distance `i`. -/
theorem gate_of_pderiv (C : Finset ℕ) {N : ℕ} (hN : 0 < N) (hC : ∀ k ∈ C, 0 < k ∧ k < N)
    {i : ℕ} (hi : 1 ≤ i) (hz : pderiv (Nat.toPNat' i) (ribQ C N) = 0) :
    ∀ a b : ℕ, (a = 0 ∨ a ∈ C) → (b = N ∨ b ∈ C) → a < b → b = a + i → False := by
  intro a b ha hb hab hbi
  set K := C.filter (fun j => j ≤ a ∨ b ≤ j) with hKdef
  have hKC : K ⊆ (Ioo 0 N).filter (· ∈ C) := by
    intro k hk
    rw [hKdef, Finset.mem_filter] at hk
    rw [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨hC k hk.1, hk.1⟩
  have hK' : ∀ k ∈ K, 0 < k ∧ k < N := fun k hk => hC k (Finset.mem_filter.mp hk).1
  have hblock := ribExpo_block K N hK' a b
    (by rcases ha with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_filter.mpr ⟨h, Or.inl le_rfl⟩))
    (by rcases hb with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_filter.mpr ⟨h, Or.inr le_rfl⟩))
    hab
    (fun k hk ⟨h1, h2⟩ => by
      have := (Finset.mem_filter.mp hk).2
      omega)
  have hb' : b - a = i := by omega
  rw [hb'] at hblock
  have hne := ribQ_coeff_ne_zero C hN K hKC
  have hsupp : ribExpo N K ∈ (ribQ C N).support := MvPolynomial.mem_support_iff.mpr hne
  exact pderiv_ne_zero_of_mem_support _ _ _ hsupp hblock hz

end SkewRibbonPeriod
