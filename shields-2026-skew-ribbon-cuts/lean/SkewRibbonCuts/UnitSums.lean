/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Unit

/-!
# Distinct subset sums of the exterior of a birth

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `lem:unit` (the last assertion: the subset sums of
`M_t` are distinct and lie in `K_0 ∪ K_t`) as used in `prop:obstruction`:
`2 ^ ℓ(M_t) ≤ t + 1`.

By induction on the birth: the subset sums of `M_s` lie in the component of `0` (`birthData_reach`);
a sum containing the new part `t - s` is the reflection in `t` of such a sum, so lies in the
component of `t`; the two components are different at a birth.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- The subset sums of `M_t` are distinct. -/
lemma birthData_sums_nodup {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) :
    ((birthData P Q t).1.powerset.map Multiset.sum).Nodup := by
  classical
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ha : (t ∈ P ↔ t ∉ Q)
    · rw [birthData_a ht ha]
      have ht1 := births_birth_pos ht
      have : ({t} : Multiset ℕ).powerset = 0 ::ₘ {{t}} := by
        rw [show ({t} : Multiset ℕ) = t ::ₘ 0 from rfl, Multiset.powerset_cons,
          Multiset.powerset_zero]
        simp
      rw [this]
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_zero,
        Multiset.sum_singleton]
      rw [Multiset.nodup_cons]
      simp only [Multiset.mem_singleton, Multiset.nodup_singleton, and_true]
      omega
    · obtain ⟨s, hs, _, _, hd⟩ := birthData_b ht ha
      have hst := births_subset hs
      have hsb := mem_births_self hs
      have ihs := ih s (by omega) hsb
      have hnew : t ∉ births P Q (t - 1) := fun h => by
        have := (births_subset h).2; omega
      have hsum : (birthData P Q s).1.sum = s := birthData_sum hsb
      rw [hd]
      simp only
      rw [add_comm, Multiset.singleton_add, Multiset.powerset_cons, Multiset.map_add,
        Multiset.map_map]
      have hf : (Multiset.sum ∘ Multiset.cons (t - s)) = (fun x => (t - s) + x) ∘ Multiset.sum := by
        funext N; simp [Multiset.sum_cons]
      rw [hf, ← Multiset.map_map]
      rw [Multiset.nodup_add]
      refine ⟨ihs, ihs.map (fun x y h => by simpa using h), ?_⟩
      rw [Multiset.disjoint_left]
      intro x hx hx'
      obtain ⟨N₁, hN₁, hx1⟩ := Multiset.mem_map.1 hx
      obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 hx'
      obtain ⟨N₂, hN₂, hy2⟩ := Multiset.mem_map.1 hy
      have hN₁' := Multiset.mem_powerset.1 hN₁
      have hN₂' := Multiset.mem_powerset.1 hN₂
      have hmono : ∀ a b, Reach (births P Q s) s a b → Reach (births P Q (t - 1)) t a b :=
        fun a b h => reach_mono (births_mono (by omega)) (by omega) h
      have h0x := hmono _ _ (birthData_reach hsb N₁ hN₁')
      rw [hx1] at h0x
      obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.1 hN₂'
      have hCs : C.sum = s - N₂.sum := by
        have : (birthData P Q s).1.sum = N₂.sum + C.sum := by rw [hC]; simp
        omega
      have hle : N₂.sum ≤ s := by rw [← hsum]; exact sum_le_of_le hN₂'
      have h0C := hmono _ _ (birthData_reach hsb C (by rw [hC]; exact Multiset.le_add_left _ _))
      have hrefl := reach_reflect (by omega) (by omega) h0C
      rw [hCs, show t - 0 = t by omega, show t - (s - N₂.sum) = (t - s) + N₂.sum by omega,
        hy2, hxy] at hrefl
      exact birth_not_reach ht hnew (reach_trans h0x (reach_symm hrefl))

/-- `2 ^ ℓ(M_t) ≤ t + 1`. -/
lemma two_pow_card_le {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t) :
    2 ^ Multiset.card (birthData P Q t).1 ≤ t + 1 := by
  classical
  have hnd := birthData_sums_nodup ht
  set A := (birthData P Q t).1.powerset.map Multiset.sum with hA
  have hcard : Multiset.card A = 2 ^ Multiset.card (birthData P Q t).1 := by
    rw [hA, Multiset.card_map, Multiset.card_powerset]
  have hsub : A.toFinset ⊆ Finset.range (t + 1) := by
    intro x hx
    obtain ⟨N, hN, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hx)
    have := sum_le_of_le (Multiset.mem_powerset.1 hN)
    rw [birthData_sum ht] at this
    exact Finset.mem_range.2 (by omega)
  have := Finset.card_le_card hsub
  rw [Multiset.toFinset_card_of_nodup hnd, Finset.card_range] at this
  omega

end SkewRibbonCuts
