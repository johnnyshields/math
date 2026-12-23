-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/ExtCount.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Contacts.Leading.ExtSets
import SkewRibbonPeriod.Contacts.Leading.SignTwo

/-!
# The count parity of the column-extension pair

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization
of the scalar" (`app:alternative`, `lem:column-extension`).

For `t < z < v ≤ m` off `Y`, the count `#{I₁ > z} + #{C₁ < z} + #{I₂ > z} + #{C₂ > z}` of the
extension system `(X \ {v}, C₁)` and the contact system `(I₂, C₂)` of `(m, t)` has the parity of
`[v ∈ X] + #Y`, independent of `z`.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

variable {X Y ZE ZF : Finset ℤ} {m t v : ℤ}

namespace ExtStanding

variable (S : ExtStanding X Y ZE ZF m t v)

include S in
theorem m_mem : m ∈ X := S.S.H.top_mem S.one_le_m

include S in
theorem ext_count {z : ℤ} (htz : t < z) (hzv : z < v) (hzY : z ∉ Y) :
    (cG (X.erase v) z + cL (extC X Y v) z + cG (I0s X ZE m t) z + cG (C0s Y ZE m t) z) % 2 =
      ((if v ∈ X then 1 else 0) + Y.card) % 2 := by
  have hm := S.m_mem
  have hmz : z < m := by have := S.vm; omega
  have hmE : m ∉ ZE := fun h => S.S.ZE_not_X h hm
  have h0 := S.zero_mem'
  have a1 : cG (X.erase v) z + (if v ∈ X then 1 else 0) = cG X z := by
    by_cases hv : v ∈ X
    · have := cG_erase hv z
      simp only [hzv, ite_true] at this
      simp only [hv, ite_true]
      omega
    · rw [Finset.erase_eq_of_notMem hv]
      simp [hv]
  have a2 : cG (I0s X ZE m t) z + 1 = cG X z := by
    have e := cG_erase hm z
    simp only [hmz, ite_true] at e
    unfold I0s
    by_cases ht : t ∈ ZE
    · have hn : t ∉ X.erase m := fun h => S.S.ZE_not_X ht (mem_of_mem_erase h)
      simp only [ht, ↓reduceIte]
      rw [cG_insert hn]
      have : ¬ z < t := by omega
      simp only [this, ite_false]
      omega
    · simp only [ht, ↓reduceIte]
      omega
  have a3 : cL (extC X Y v) z + 1 = cL Y z := by
    have e := cL_erase h0 z
    have h0z : (0 : ℤ) < z := by have := S.S.t0; omega
    simp only [h0z, ite_true] at e
    unfold extC
    by_cases hv : v ∈ X
    · simp only [hv, ↓reduceIte]
      omega
    · have hn : v ∉ Y.erase 0 := fun h => S.hvY (mem_of_mem_erase h)
      simp only [hv, ↓reduceIte]
      rw [cL_insert hn]
      have : ¬ v < z := by omega
      simp only [this, ite_false]
      omega
  have a4 : cG (C0s Y ZE m t) z = cG Y z := by
    unfold C0s
    simp only [hmE, ↓reduceIte]
    by_cases ht : t ∈ Y
    · have := cG_erase ht z
      have : ¬ z < t := by omega
      simp only [this, ite_false] at *
      omega
    · rw [Finset.erase_eq_of_notMem ht]
  have a5 := cL_add_cG hzY
  omega

end ExtStanding

end Contacts

end SkewRibbonPeriod
