/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Action

/-!
# Witnesses for `thm:action`

Concrete canonical lists with two nonpalindromic entries: `K3 ∘ K3` (weights `3 · 3`) and
`K3 ∘ K4` (weights `3 · 4`), with `K3 = ⟨3, {1}⟩`, `K4 = ⟨4, {1}⟩`.  In each case the list is
canonical, the nonpalindromic positions are `{0, 1}`, the Schur class has `2 ^ 2` members of the
common weight, pairwise distinct, and `action_system` provides the action system on them.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings SkewRibbonAYB Finset

namespace ActionExample

/-- The weight-three ribbon with a single cut. -/
def K3 : Rib := ⟨3, {1}⟩

lemma atomic_of_prime {K : Rib} (hp : Nat.Prime K.w) : K.IsAtomic := by
  intro f g ⟨hf, hg, hfg⟩
  have hw : f.w * g.w = K.w := by rw [← hfg]; rfl
  have := (Nat.dvd_prime hp).1 (Dvd.intro _ hw)
  rcases this with h | h
  · exact Or.inl (by unfold Rib.IsUnit; exact h)
  · right; left
    unfold Rib.IsUnit
    rw [h] at hw
    have := hf.1
    nlinarith

lemma K3_notUnit : ¬ K3.IsUnit := by
  show ¬ (3 = 1)
  decide

lemma K3_na : K3.Valid ∧ ¬ K3.IsUnit ∧ K3.IsAtomic :=
  ⟨⟨by decide, show ({1} : Finset ℕ) ⊆ Finset.Ioo 0 3 by decide⟩, K3_notUnit,
    atomic_of_prime (by show Nat.Prime 3; decide)⟩

lemma K3_canonical : Rib.IsCanonicalList [K3, K3] := by
  refine Rib.IsCanonicalList.cons K3_na (Rib.IsCanonicalList.singleton K3_na) ?_
  rw [Rib.trivialPair_iff K3_notUnit K3_notUnit]
  rintro ⟨b, h1, h2⟩
  cases b
  · have : ({1} : Finset ℕ) = ∅ := h1
    simp at this
  · have : ({1} : Finset ℕ) = Finset.Ioo 0 3 := h1
    revert this
    decide

lemma nonpalPos_K3 : nonpalPos [K3, K3] = {0, 1} := by decide

/-- The Schur class of `K3 ∘ K3` has `2 ^ 2` members, all of weight nine and pairwise distinct, and
the action system of `thm:action` exists for it. -/
theorem K3_witness :
    nonpalPos [K3, K3] = {0, 1} ∧ Nat.card (Cube [K3, K3]) = 4 ∧
    (∀ ε ∈ ({0, 1} : Finset ℕ).powerset, (memberRib [K3, K3] ε).w = 9) ∧
    (∀ ε ∈ ({0, 1} : Finset ℕ).powerset, ∀ ε' ∈ ({0, 1} : Finset ℕ).powerset, ε ≠ ε' →
      memberRib [K3, K3] ε ≠ memberRib [K3, K3] ε') ∧
    ∃ M : ∀ ε ε' : Cube [K3, K3], CoarMor (Rib.prod [K3, K3]).w (memberRib [K3, K3] ε.1).c
      (memberRib [K3, K3] ε'.1).c, IsActionSystem [K3, K3] M := by
  refine ⟨nonpalPos_K3, ?_, by decide, by decide, action_system K3_canonical⟩
  have : Nat.card (Cube [K3, K3]) = Nat.card ↥(nonpalPos [K3, K3]).powerset :=
    Nat.card_congr (Equiv.subtypeEquivRight fun ε => (Finset.mem_powerset (s := ε)
      (t := nonpalPos [K3, K3])).symm)
  rw [this, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset, nonpalPos_K3]
  decide

/-- The weight-four ribbon with a single cut. -/
def K4 : Rib := ⟨4, {1}⟩

lemma K4_notUnit : ¬ K4.IsUnit := by
  show ¬ (4 = 1)
  decide

lemma cut_two {c : Finset ℕ} (h : IsCutSet 2 c) : c = ∅ ∨ c = {1} := by
  have : c ⊆ Finset.Ioo 0 2 := h
  have h2 : Finset.Ioo 0 2 = {1} := by decide
  rw [h2] at this
  exact Finset.subset_singleton_iff.1 this

lemma K4_atomic : K4.IsAtomic := by
  intro f g ⟨hf, hg, hfg⟩
  have hw : f.w * g.w = 4 := congrArg Rib.w hfg
  have hc : compCuts f.w f.c g.w g.c = {1} := congrArg Rib.c hfg
  have hfd : f.w ∈ Nat.divisors 4 := Nat.mem_divisors.2 ⟨Dvd.intro _ hw, by norm_num⟩
  have hdiv : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [hdiv] at hfd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hfd
  rcases hfd with h | h | h
  · exact Or.inl h
  · have hg2 : g.w = 2 := by rw [h] at hw; omega
    have hfc : IsCutSet 2 f.c := by have := hf.2; rwa [h] at this
    have hgc : IsCutSet 2 g.c := by have := hg.2; rwa [hg2] at this
    rw [h, hg2] at hc
    rcases cut_two hfc with h1 | h1 <;> rcases cut_two hgc with h2 | h2 <;>
      (rw [h1, h2] at hc; exact absurd hc (by decide))
  · right; left
    show g.w = 1
    rw [h] at hw
    omega

lemma K4_na : K4.Valid ∧ ¬ K4.IsUnit ∧ K4.IsAtomic :=
  ⟨⟨by decide, show ({1} : Finset ℕ) ⊆ Finset.Ioo 0 4 by decide⟩, K4_notUnit, K4_atomic⟩

lemma K34_canonical : Rib.IsCanonicalList [K3, K4] := by
  refine Rib.IsCanonicalList.cons K3_na (Rib.IsCanonicalList.singleton K4_na) ?_
  rw [Rib.trivialPair_iff K3_notUnit K4_notUnit]
  rintro ⟨b, h1, h2⟩
  cases b
  · have : ({1} : Finset ℕ) = ∅ := h1
    simp at this
  · have : ({1} : Finset ℕ) = Finset.Ioo 0 3 := h1
    revert this
    decide

/-- A second witness, with unequal factors of weights three and four. -/
theorem K34_witness :
    nonpalPos [K3, K4] = {0, 1} ∧
    (∀ ε ∈ ({0, 1} : Finset ℕ).powerset, (memberRib [K3, K4] ε).w = 12) ∧
    (∀ ε ∈ ({0, 1} : Finset ℕ).powerset, ∀ ε' ∈ ({0, 1} : Finset ℕ).powerset, ε ≠ ε' →
      memberRib [K3, K4] ε ≠ memberRib [K3, K4] ε') ∧
    ∃ M : ∀ ε ε' : Cube [K3, K4], CoarMor (Rib.prod [K3, K4]).w (memberRib [K3, K4] ε.1).c
      (memberRib [K3, K4] ε'.1).c, IsActionSystem [K3, K4] M :=
  ⟨by decide, by decide, by decide, action_system K34_canonical⟩

end ActionExample

end SkewRibbonCuts
