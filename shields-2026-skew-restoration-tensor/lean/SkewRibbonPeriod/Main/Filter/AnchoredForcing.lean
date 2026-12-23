-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/AnchoredForcing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/AnchoredForcing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/AnchoredForcing.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Poles.EndFilter.LocalForcing

/-!
# The anchored forcing from the limiting equations on a component

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`, `eq:cap-pole-regular`: the three anchor cases).

A row vector `(1, ℓ_I, ℓ_σ)` on the rows `(top, I, σ)` that annihilates the core columns and the
bottom column of a component, with `F_D ≠ 0`, is the cap vector of `LocalForcing`, and the
nonvanishing of the denominator is a consequence: the combination of the bottom equation with the
core equations weighted by `-K⁻¹ b` reads `F_D + ℓ_σ f_σ = 0` (vacancy anchor), respectively
`F_D = 0` when `d_σ = 0` (proper core column anchor).

* `vacancy_forcing`: `f_σ ≠ 0` and `G_z = g_z - F_D k(σ, z) / f_σ`.
* `coreColumn_forcing`: `d_σ ≠ 0` and `G_z = g_z - F_D U_z`.
* `bottom_forcing`: `G_z = g_z`.

**Differs from the paper's route.**  The paper reads the denominators as actual weak Cramer
coefficients; here their nonvanishing follows from `F_D ≠ 0` and the existence of the limiting
vector, with no sign argument.

Sorry-free.
-/

namespace SkewRibbonPeriod.LocalForcing

open Matrix

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {Km : Matrix n n F} {a0 b mσ : n → F} {hs hσ : F}

theorem vecMul_col (ℓI : n → F) (k : n) :
    ℓI ⬝ᵥ (fun i => Km i k) = (ℓI ᵥ* Km) k := rfl

/-- The weighted sum of the core equations and the bottom equation. -/
theorem combo_eq (hK : IsUnit Km.det) {ℓI : n → F} {ℓσ : F}
    (hcol : ∀ c : n, rowVal ℓI ℓσ (a0 c) (fun i => Km i c) (mσ c) = 0)
    (h0 : rowVal ℓI ℓσ hs b hσ = 0) :
    localFD Km a0 b hs + ℓσ * freshF Km b mσ hσ = 0 := by
  set w : n → F := -(Km⁻¹ *ᵥ b) with hw
  have hKw : Km *ᵥ w = -b := by
    rw [hw, mulVec_neg, mulVec_mulVec, mul_nonsing_inv Km hK, one_mulVec]
  have hsum : ∑ k, w k * rowVal ℓI ℓσ (a0 k) (fun i => Km i k) (mσ k) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hcol k, mul_zero]
  have e1 : ∑ k, w k * rowVal ℓI ℓσ (a0 k) (fun i => Km i k) (mσ k)
      = w ⬝ᵥ a0 + (ℓI ᵥ* Km) ⬝ᵥ w + ℓσ * (w ⬝ᵥ mσ) := by
    simp only [rowVal, mul_add, Finset.sum_add_distrib, vecMul_col]
    simp only [dotProduct, mul_comm (w _)]
    rw [Finset.mul_sum]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun x _ => by ring)
  have e2 : (ℓI ᵥ* Km) ⬝ᵥ w = -(ℓI ⬝ᵥ b) := by
    rw [← dotProduct_mulVec, hKw, dotProduct_neg]
  have e3 : rowVal ℓI ℓσ hs b hσ = hs + ℓI ⬝ᵥ b + ℓσ * hσ := rfl
  have hwa : w ⬝ᵥ a0 = -(a0 ⬝ᵥ (Km⁻¹ *ᵥ b)) := by
    rw [hw, neg_dotProduct, dotProduct_comm]
  have hwm : w ⬝ᵥ mσ = -(mσ ⬝ᵥ (Km⁻¹ *ᵥ b)) := by
    rw [hw, neg_dotProduct, dotProduct_comm]
  unfold localFD freshF
  rw [e1, e2, hwa, hwm] at hsum
  rw [e3] at h0
  linear_combination hsum + h0

/-- **`eq:cap-pole-regular`, vacancy anchor, from the limiting equations.** -/
theorem vacancy_forcing (hK : IsUnit Km.det) (hFD : localFD Km a0 b hs ≠ 0) {ℓI : n → F} {ℓσ : F}
    (hcol : ∀ c : n, rowVal ℓI ℓσ (a0 c) (fun i => Km i c) (mσ c) = 0)
    (h0 : rowVal ℓI ℓσ hs b hσ = 0) :
    freshF Km b mσ hσ ≠ 0 ∧
      ∀ (hsz hσz : F) (Mz : n → F), rowVal ℓI ℓσ hsz Mz hσz =
        localG Km a0 hsz Mz - localFD Km a0 b hs * (crossK Km mσ hσz Mz / freshF Km b mσ hσ) := by
  have hc := combo_eq hK hcol h0
  have hf : freshF Km b mσ hσ ≠ 0 := by
    intro h; rw [h, mul_zero, add_zero] at hc; exact hFD hc
  refine ⟨hf, fun hsz hσz Mz => ?_⟩
  obtain ⟨h1, h2⟩ := capVec_eq_of_annihilates hK hf hcol h0
  rw [h1, h2, capForcing_vacancy]

/-- **`eq:cap-pole-regular`, proper-core-column anchor, from the limiting equations.** -/
theorem coreColumn_forcing (hK : IsUnit Km.det) (hFD : localFD Km a0 b hs ≠ 0) (σ : n)
    {ℓI : n → F}
    (hcol : ∀ c : n, c ≠ σ → a0 c + ℓI ⬝ᵥ (fun i => Km i c) = 0) (h0 : hs + ℓI ⬝ᵥ b = 0) :
    coreD Km b σ ≠ 0 ∧ ∀ (hsz : F) (Mz : n → F),
      hsz + ℓI ⬝ᵥ Mz = localG Km a0 hsz Mz - localFD Km a0 b hs * coreU Km b σ Mz := by
  have hKw : ∀ w : n → F, Km *ᵥ (Km⁻¹ *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, mul_nonsing_inv Km hK, one_mulVec]
  have hd : coreD Km b σ ≠ 0 := by
    intro hd0
    set w : n → F := Km⁻¹ *ᵥ b with hw
    have hwσ : w σ = 0 := hd0
    have hsum : ∑ k, (if k = σ then 0 else -(w k)) * (a0 k + ℓI ⬝ᵥ (fun i => Km i k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        by_cases hk : k = σ
        · simp [hk]
        · rw [if_neg hk, hcol k hk, mul_zero]
    have hpt : ∀ k, (if k = σ then (0 : F) else -(w k)) = -(w k) := fun k => by
      by_cases hk : k = σ
      · simp [hk, hwσ]
      · simp [hk]
    simp only [hpt] at hsum
    have e1 : ∑ k, -(w k) * (a0 k + ℓI ⬝ᵥ (fun i => Km i k))
        = (fun k => -(w k)) ⬝ᵥ a0 + (ℓI ᵥ* Km) ⬝ᵥ (fun k => -(w k)) := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := vecMul_col (Km := Km) ℓI k
      simp only [dotProduct] at this
      rw [this]; ring
    have e2 : (ℓI ᵥ* Km) ⬝ᵥ (fun k => -(w k)) = -(ℓI ⬝ᵥ b) := by
      have : (fun k => -(w k)) = -w := rfl
      rw [this, ← dotProduct_mulVec, mulVec_neg, hw, hKw, dotProduct_neg]
    rw [e1, e2] at hsum
    have e3 : (fun k => -(w k)) ⬝ᵥ a0 = -(a0 ⬝ᵥ (Km⁻¹ *ᵥ b)) := by
      have : (fun k => -(w k)) = -w := rfl
      rw [this, neg_dotProduct, hw, dotProduct_comm]
    rw [e3] at hsum
    apply hFD
    unfold localFD
    linear_combination hsum + h0
  refine ⟨hd, fun hsz Mz => ?_⟩
  rw [coreColCap_unique hK hd hcol h0, capForcing_coreColumn]

/-- **`eq:cap-pole-regular`, bottom-column anchor, from the limiting equations.** -/
theorem bottom_forcing (hK : IsUnit Km.det) {ℓI : n → F}
    (hcol : ∀ c : n, a0 c + ℓI ⬝ᵥ (fun i => Km i c) = 0) (hsz : F) (Mz : n → F) :
    hsz + ℓI ⬝ᵥ Mz = localG Km a0 hsz Mz := by
  have hrow : Kmᵀ *ᵥ ℓI = -a0 := by
    ext c
    have := hcol c
    have key : (Kmᵀ *ᵥ ℓI) c = ℓI ⬝ᵥ (fun i => Km i c) := by
      simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [key, Pi.neg_apply]; linear_combination this
  have hI : ℓI = -(Km⁻¹ᵀ *ᵥ a0) := by
    have := congrArg (fun v => Km⁻¹ᵀ *ᵥ v) hrow
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv Km hK, transpose_one,
      one_mulVec] at this
    rw [this, mulVec_neg]
  rw [hI, capForcing_bottom]

end SkewRibbonPeriod.LocalForcing
