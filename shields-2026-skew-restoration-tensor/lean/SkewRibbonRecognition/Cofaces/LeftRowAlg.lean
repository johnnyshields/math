-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LeftRowAlg.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LeftRowAlg.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LeftRowAlg.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.InverseCoeff
import SkewRibbonRecognition.Cofaces.LetterTransfer

/-!
# The one-period row `λ` of a fixed block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): for the fixed block
`D(u) = (ℋ_{ρ_b - κ_c}(u))` and the row record `ℓ = e_σ^T D(u)^{-1}`, the one-period row
`λ = ellResp` has `λ_{ρ_b} = [u¹] ℓ_b` and `λ_{r + ρ_b} = [u⁰] ℓ_b`, and the coefficients of
`ℓ D = e_σ^T` are the two relations `∑_b [u⁰]ℓ_b h_{ρ_b - κ_c} = δ_{σ c}` and
`∑_b ([u¹]ℓ_b h_{ρ_b - κ_c} + [u⁰]ℓ_b h_{r + ρ_b - κ_c}) = 0`.

* `ellResp_row`, `ellResp_row_high`, `ellResp_eq_zero`: the values of `ellResp`.
* `ell_zero_rel`, `ell_one_rel`: the relations.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewRibbonRecognition.Comparison

section Generic

variable {K : Type*} [Field K] (h : ℤ → K) (r : ℕ) {k : ℕ} (ρ κ : Fin k → ℤ) (σ : Fin k)

theorem ellResp_row (hρi : Function.Injective ρ) (b : Fin k) :
    ellResp h r ρ κ σ (ρ b) = PowerSeries.coeff 1 (mixedEll h r ρ κ σ b) := by
  classical
  unfold ellResp
  have hx : ∃ i, ρ i = ρ b := ⟨b, rfl⟩
  rw [dif_pos hx]
  rw [hρi hx.choose_spec]

theorem ellResp_row_high (hρi : Function.Injective ρ) (hpos : ∀ i, 0 ≤ ρ i)
    (hlt : ∀ i, ρ i < r) (b : Fin k) :
    ellResp h r ρ κ σ ((r : ℤ) + ρ b) = PowerSeries.coeff 0 (mixedEll h r ρ κ σ b) := by
  classical
  unfold ellResp
  have hn : ¬ ∃ i, ρ i = (r : ℤ) + ρ b := fun ⟨i, hi⟩ => by
    have := hlt i; have := hpos b; omega
  rw [dif_neg hn]
  have hb : ∃ i, ρ i = (r : ℤ) + ρ b - r := ⟨b, by ring⟩
  rw [dif_pos hb]
  have : hb.choose = b := hρi (by rw [hb.choose_spec]; ring)
  rw [this]

theorem ellResp_eq_zero {x : ℤ} (h1 : ∀ i, ρ i ≠ x) (h2 : ∀ i, ρ i ≠ x - r) :
    ellResp h r ρ κ σ x = 0 := by
  classical
  unfold ellResp
  rw [dif_neg (fun ⟨i, hi⟩ => h1 i hi), dif_neg (fun ⟨i, hi⟩ => h2 i hi)]

theorem mixedEll_mul (hdet : (jtG h ρ κ).det ≠ 0) (c : Fin k) :
    ∑ b, mixedEll h r ρ κ σ b * fixedBlock h r ρ κ b c = if σ = c then 1 else 0 := by
  have hdet' : IsUnit (fixedBlock h r ρ κ).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    refine isUnit_iff_ne_zero.mpr ?_
    convert hdet using 2
    ext i j
    simp [fixedBlock, respSeries, jtG]
  have := congrFun (congrFun (nonsing_inv_mul (fixedBlock h r ρ κ) hdet') σ) c
  simpa [Matrix.mul_apply, mixedEll, Matrix.one_apply] using this

/-- **`[u⁰](ℓ D) = e_σ`.** -/
theorem ell_zero_rel (hdet : (jtG h ρ κ).det ≠ 0) (c : Fin k) :
    ∑ b, PowerSeries.coeff 0 (mixedEll h r ρ κ σ b) * h (ρ b - κ c) =
      if σ = c then 1 else 0 := by
  have := congrArg (PowerSeries.coeff 0) (mixedEll_mul h r ρ κ σ hdet c)
  rw [map_sum] at this
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul] at this
  have e : ∀ b, PowerSeries.constantCoeff (fixedBlock h r ρ κ b c) = h (ρ b - κ c) := fun b => by
    simp [fixedBlock, respSeries]
  simp only [e] at this
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this ⊢
  rw [this]
  split_ifs <;> simp

/-- **`[u¹](ℓ D) = 0`.** -/
theorem ell_one_rel (hdet : (jtG h ρ κ).det ≠ 0) (c : Fin k) :
    ∑ b, (PowerSeries.coeff 1 (mixedEll h r ρ κ σ b) * h (ρ b - κ c) +
      PowerSeries.coeff 0 (mixedEll h r ρ κ σ b) * h ((r : ℤ) + ρ b - κ c)) = 0 := by
  have := congrArg (PowerSeries.coeff 1) (mixedEll_mul h r ρ κ σ hdet c)
  rw [map_sum] at this
  have e1 : ∀ b, PowerSeries.coeff 1 (mixedEll h r ρ κ σ b * fixedBlock h r ρ κ b c) =
      PowerSeries.coeff 1 (mixedEll h r ρ κ σ b) * h (ρ b - κ c) +
        PowerSeries.coeff 0 (mixedEll h r ρ κ σ b) * h ((r : ℤ) + ρ b - κ c) := fun b => by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [fixedBlock, respSeries]
    ring_nf
  simp only [e1] at this
  rw [this]
  split_ifs <;> simp

end Generic

end SkewRibbonRecognition
