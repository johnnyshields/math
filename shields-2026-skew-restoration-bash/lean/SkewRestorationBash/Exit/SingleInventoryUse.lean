/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleInventoryCore
import SkewRestorationBash.Exit.SingleFaithfulMonicEq
import SkewRestorationBash.Exit.SingleInVarsDeriv

/-!
# The hypotheses of the inventory algebra for a profile's whole

For a profile with top label `N`, the whole is of positive degree in `h_N`, and its derivative in
`h_N` is nonzero and free of `h_N`.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewRibbonPeriod.Response Hprod MvPolynomial

theorem profile_schur_hder {r : ℕ} (P : Profile r) (N : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) :
    1 ≤ P.schur.degreeOf N ∧ pderiv N P.schur ≠ 0 ∧ (pderiv N P.schur).degreeOf N = 0 := by
  have hne : pderiv N P.schur ≠ 0 := by
    intro h0
    have := profile_top_derivative_ne_zero P N hN
    rw [h0, map_zero] at this
    exact this rfl
  exact ⟨Faithful.one_le_degreeOf_of_pderiv_ne_zero N hne, hne,
    Faithful.degreeOf_eq_zero_of_notMem_vars
      (fun h => notMem_rawsBelow N N le_rfl (profile_top_deriv_vars P N hN h))⟩

open Polynomial in
theorem logDeriv_prod_eq_sum (v : ℕ+) (M : Multiset Lambda) (hM : ∀ s ∈ M, s ≠ 0) :
    iota (pderiv v M.prod) / iota M.prod = (M.map fun s => iota (pderiv v s) / iota s).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : a ≠ 0 := hM a (Multiset.mem_cons_self a M)
    have hM' : ∀ s ∈ M, s ≠ 0 := fun s hs => hM s (Multiset.mem_cons_of_mem hs)
    have hP : M.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hM' 0 h rfl)
    have h1 := iota_ne_zero ha
    have h2 := iota_ne_zero hP
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, ← ih hM']
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp
    ring

/-- A multiset of irreducible wholes of top label `v` is recovered from the sum of the
logarithmic derivatives in `h_v`. -/
theorem schur_multiset_eq_of_sum (v : ℕ+) (Ms Mt : Multiset Lambda)
    (hirr : ∀ s ∈ Ms + Mt, Irreducible s) (hdeg : ∀ s ∈ Ms + Mt, 1 ≤ s.degreeOf v)
    (hder : ∀ s ∈ Ms + Mt, pderiv v s ≠ 0 ∧ (pderiv v s).degreeOf v = 0)
    (hassoc : ∀ s ∈ Ms + Mt, ∀ t ∈ Ms + Mt, Associated s t → s = t)
    (h : (Ms.map fun s => iota (pderiv v s) / iota s).sum =
      (Mt.map fun s => iota (pderiv v s) / iota s).sum) : Ms = Mt := by
  have hM : ∀ s ∈ Ms, s ≠ 0 := fun s hs =>
    (hirr s (Multiset.mem_add.mpr (Or.inl hs))).ne_zero
  have hN : ∀ s ∈ Mt, s ≠ 0 := fun s hs =>
    (hirr s (Multiset.mem_add.mpr (Or.inr hs))).ne_zero
  rw [← logDeriv_prod_eq_sum v Ms hM, ← logDeriv_prod_eq_sum v Mt hN] at h
  have hP : iota Ms.prod ≠ 0 := iota_ne_zero (Multiset.prod_ne_zero (fun h => hM 0 h rfl))
  have hQ : iota Mt.prod ≠ 0 := iota_ne_zero (Multiset.prod_ne_zero (fun h => hN 0 h rfl))
  rw [div_eq_div_iff hP hQ] at h
  refine InvCore.schur_multiset_eq v Ms Mt hirr hdeg hder hassoc ?_
  apply IsFractionRing.injective Lambda LamK
  change iota _ = iota _
  simp only [map_mul]
  linear_combination h

end Bridge

end SkewRestorationBash
