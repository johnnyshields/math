-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/ProductCuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/ProductCuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/ProductCuts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Classification.CutsOfRibbon

/-!
# Cut sets of composition products

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal ...").

`mem_properCuts_product`: membership in the cut set of a composition product.
`properCuts_product_assoc`, `properCuts_product_one_right`, `properCuts_product_one_left`,
`properCuts_product_reverse`: the cut sets of `(X ∘ β₁) ∘ β₂` and `X ∘ (β₁ ∘ β₂)` agree, the
weight-one composition is a two-sided unit on cut sets, and `(X ∘ β)^rev` has the cuts of
`X^rev ∘ β^rev`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

theorem mem_properCuts_product {m n : ℕ} (γ : Composition m) (ε : Composition n) (x : ℕ) :
    x ∈ properCuts (compositionProduct γ ε) ↔
      x < m * n ∧ (if x % n = 0 then x / n ∈ properCuts γ else x % n ∈ properCuts ε) := by
  rw [properCuts_compositionProduct, Finset.mem_filter, Finset.mem_range]

/-- The weight-one composition. -/
def oneComposition : Composition 1 := Composition.single 1 Nat.one_pos

theorem properCuts_one : properCuts oneComposition = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have := properCuts_bounds _ x hx
  omega

theorem properCuts_product_one_right {m : ℕ} (γ : Composition m) (β : Composition 1) :
    properCuts (compositionProduct γ β) = properCuts γ := by
  ext x
  rw [mem_properCuts_product]
  simp only [Nat.mod_one, if_true, Nat.div_one, mul_one]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨(properCuts_bounds γ x h).2, h⟩

theorem properCuts_product_one_left {n : ℕ} (ε : Composition n) :
    properCuts (compositionProduct oneComposition ε) = properCuts ε := by
  ext x
  rw [mem_properCuts_product, properCuts_one]
  simp only [one_mul]
  constructor
  · rintro ⟨hx, h⟩
    by_cases h0 : x % n = 0
    · simp [h0] at h
    · rw [if_neg h0] at h
      rw [Nat.mod_eq_of_lt hx] at h
      exact h
  · intro h
    have hb := properCuts_bounds ε x h
    refine ⟨hb.2, ?_⟩
    rw [Nat.mod_eq_of_lt hb.2, if_neg (by omega)]
    exact h

theorem properCuts_product_assoc {M n₁ n₂ : ℕ} (X : Composition M) (β₁ : Composition n₁)
    (β₂ : Composition n₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    properCuts (compositionProduct (compositionProduct X β₁) β₂) =
      properCuts (compositionProduct X (compositionProduct β₁ β₂)) := by
  ext x
  simp only [mem_properCuts_product]
  have e1 : M * (n₁ * n₂) = M * n₁ * n₂ := by ring
  rw [e1, mul_comm n₁ n₂]
  have hmod : x % (n₂ * n₁) = x % n₂ + n₂ * (x / n₂ % n₁) := Nat.mod_mul
  have hdiv : x / (n₂ * n₁) = x / n₂ / n₁ := (Nat.div_div_eq_div_mul x n₂ n₁).symm
  have hr : x % n₂ < n₂ := Nat.mod_lt _ hn₂
  have hq : x / n₂ % n₁ < n₁ := Nat.mod_lt _ hn₁
  have hy1 : (x % n₂ + n₂ * (x / n₂ % n₁)) % n₂ = x % n₂ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hy2 : (x % n₂ + n₂ * (x / n₂ % n₁)) / n₂ = x / n₂ % n₁ := by
    rw [Nat.add_mul_div_left _ _ hn₂, Nat.div_eq_of_lt hr, zero_add]
  have hy3 : x % n₂ + n₂ * (x / n₂ % n₁) < n₂ * n₁ := by
    have := Nat.mul_le_mul_left n₂ (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at this
    omega
  have hqM : x < M * n₁ * n₂ → x / n₂ < M * n₁ := fun h => (Nat.div_lt_iff_lt_mul hn₂).mpr h
  rw [hmod, hdiv, hy1, hy2]
  by_cases hx : x < M * n₁ * n₂
  · have hqx := hqM hx
    simp only [hx, true_and, hy3, hqx]
    by_cases h0 : x % n₂ = 0
    · by_cases h1 : x / n₂ % n₁ = 0
      · simp [h0, h1]
      · have h2 : ¬ (x % n₂ + n₂ * (x / n₂ % n₁) = 0) := by
          intro h
          apply h1
          have : n₂ * (x / n₂ % n₁) = 0 := by omega
          rcases Nat.mul_eq_zero.mp this with h | h
          · omega
          · exact h
        rw [if_pos h0, if_neg h2, if_pos h0, if_neg h1]
    · have h2 : ¬ (x % n₂ + n₂ * (x / n₂ % n₁) = 0) := by omega
      rw [if_neg h0, if_neg h2, if_neg h0]
  · simp [hx]

theorem divmod_of {n y d m : ℕ} (hn : 0 < n) (h : y = m + n * d) (hm : m < n) :
    y / n = d ∧ y % n = m :=
  (Nat.div_mod_unique hn).mpr ⟨h.symm, hm⟩

theorem properCuts_product_reverse {M n : ℕ} (X : Composition M) (β : Composition n)
    (hM : 0 < M) (hn : 0 < n) :
    properCuts (compositionProduct X β).reverse =
      properCuts (compositionProduct X.reverse β.reverse) := by
  have hMn : 0 < M * n := Nat.mul_pos hM hn
  ext x
  rw [properCuts_reverse _ hMn, mem_properCuts_product]
  simp only [mem_properCuts_product, properCuts_reverse X hM, properCuts_reverse β hn]
  constructor
  · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
    have hyb : 0 < y := by
      by_cases h0 : y % n = 0
      · rw [if_pos h0] at hyc
        have := (properCuts_bounds X _ hyc).1
        have := Nat.div_add_mod y n
        rw [h0] at this
        rcases Nat.eq_zero_or_pos y with h | h
        · subst h; simp at hyc; exact absurd (properCuts_bounds X 0 hyc).1 (lt_irrefl 0)
        · exact h
      · exact Nat.pos_of_ne_zero (fun h => h0 (by simp [h]))
    have hyd := Nat.div_add_mod y n
    have hyl : y / n < M := (Nat.div_lt_iff_lt_mul hn).mpr hy
    refine ⟨by omega, ?_⟩
    by_cases h0 : y % n = 0
    · rw [if_pos h0] at hyc
      have hx : M * n - y = 0 + n * (M - y / n) := by
        have : y = n * (y / n) := by omega
        have h2 : M * n = n * M := mul_comm _ _
        have h3 : n * (M - y / n) = n * M - n * (y / n) := Nat.mul_sub _ _ _
        have := Nat.mul_le_mul_left n hyl.le
        omega
      obtain ⟨hd, hm⟩ := divmod_of hn hx hn
      rw [if_pos hm, hd]
      exact ⟨y / n, hyc, rfl⟩
    · rw [if_neg h0] at hyc
      have hx : M * n - y = (n - y % n) + n * (M - y / n - 1) := by
        have h2 : M * n = n * M := mul_comm _ _
        have h3 : n * (M - y / n - 1) + n = n * (M - y / n) := by
          calc n * (M - y / n - 1) + n = n * ((M - y / n - 1) + 1) := (Nat.mul_succ _ _).symm
            _ = n * (M - y / n) := by rw [Nat.sub_add_cancel (by omega)]
        have h4 : n * (M - y / n) = n * M - n * (y / n) := Nat.mul_sub _ _ _
        have := Nat.mul_le_mul_left n hyl.le
        have := Nat.mod_lt y hn
        omega
      obtain ⟨hd, hm⟩ := divmod_of hn hx (by have := Nat.mod_lt y hn; omega)
      rw [if_neg (by have := Nat.mod_lt y hn; omega), hm]
      exact ⟨y % n, hyc, rfl⟩
  · rintro ⟨hx, hc⟩
    have hxd := Nat.mod_add_div x n
    have ha : x / n < M := (Nat.div_lt_iff_lt_mul hn).mpr hx
    by_cases h0 : x % n = 0
    · rw [if_pos h0] at hc
      obtain ⟨z, hz, hza⟩ := hc
      obtain ⟨hz0, hzM⟩ := properCuts_bounds X z hz
      have hxe : x = n * (M - z) := by
        rw [← hza]
        omega
      have hy : n * z < M * n := by
        rw [mul_comm M n]
        exact Nat.mul_lt_mul_of_pos_left hzM hn
      refine ⟨n * z, ⟨hy, ?_⟩, ?_⟩
      · rw [show n * z % n = 0 by simp, if_pos rfl, show n * z / n = z from Nat.mul_div_cancel_left z hn]
        exact hz
      · rw [hxe, Nat.mul_sub, mul_comm M n]
    · rw [if_neg h0] at hc
      obtain ⟨w, hw, hbw⟩ := hc
      obtain ⟨hw0, hwn⟩ := properCuts_bounds β w hw
      have hyx : M * n - x = w + n * (M - 1 - x / n) := by
        have h3 : n * (M - 1 - x / n) + n = n * (M - x / n) := by
          calc n * (M - 1 - x / n) + n = n * ((M - 1 - x / n) + 1) := (Nat.mul_succ _ _).symm
            _ = n * (M - x / n) := by rw [show M - 1 - x / n + 1 = M - x / n by omega]
        have h4 : n * (M - x / n) = n * M - n * (x / n) := Nat.mul_sub _ _ _
        have := Nat.mul_le_mul_left n ha.le
        rw [mul_comm M n]
        omega
      have hy : w + n * (M - 1 - x / n) < M * n := by
        rw [← hyx]
        have : 0 < x := by
          rcases Nat.eq_zero_or_pos x with h | h
          · subst h; simp at h0
          · exact h
        have := Nat.mul_pos hM hn
        omega
      refine ⟨w + n * (M - 1 - x / n), ⟨hy, ?_⟩, by omega⟩
      obtain ⟨-, hm⟩ := divmod_of hn (rfl : w + n * (M - 1 - x / n) = w + n * (M - 1 - x / n)) hwn
      rw [hm, if_neg (by omega)]
      exact hw

end SkewRibbonPeriod
