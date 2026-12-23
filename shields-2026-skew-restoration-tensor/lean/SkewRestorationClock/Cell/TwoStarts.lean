/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStarts.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Cell.TwoStartsJet
import SkewRestorationClock.Cell.JetAlgebra

/-!
# `lem:two-starts`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): "If both first heads start cells, `π Δ_+|_{R_0} = 0`."

`two_starts_jet`: the second-derivative calculation of the proof (see `Cell.TwoStartsJet` for the
objects).  For a variation `D` fixing `A_σ, T_σ, ρ, χ` and a driver `u ∈ R_0`, the data
`b_σ` with `\dot b_σ = χ⁻¹(Δ_σ u + r_σ(u) e)` (`eq:cell-dot`) and `r_σ = ℓ + b_{-σ}^♭`
(`eq:cell-blocks`) satisfy: if the paired sum of `A_σ - Q_σ` is a constant on `R` (`hsum`) and the
sum over the two readings of `projExpr` (`eq:cell-projected`) is constant along the variation
(`hconst`), then `ρ(u Δ_+ u) ≠ 0` implies `π Δ_+ u = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] [CharZero K] {w : ℕ}

/-- The row `r_σ = ℓ + b_{-σ}^♭` of `eq:cell-blocks`. -/
noncomputable def readRow (G : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (ℓ : Fin (w + 1) → K)
    (b : ℤˣ → Fin (w + 1) → K) (σ : ℤˣ) : Fin (w + 1) → K := rowOf G ℓ (b (-σ))

omit [CharZero K] in
theorem rhoRow_mono_top (W : K⟦X⟧) : rhoRow w W ⬝ᵥ mono w w = constantCoeff W := by
  rw [dotProduct, Finset.sum_eq_single (Fin.last w)]
  · simp [rhoRow, mono]
  · intro j _ hj
    have : (j : ℕ) ≠ w := fun h => hj (Fin.ext (by simpa using h))
    simp [mono, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **`lem:two-starts`, the second-derivative calculation.** -/
theorem two_starts_jet {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (E : EndHeads K w W)
    (D : Derivation ℤ K K) {χ : K} (hχ : χ ≠ 0) (hDχ : D χ = 0)
    {u ℓ : Fin (w + 1) → K} (b : ℤˣ → Fin (w + 1) → K)
    (hu : rhoRow w W ⬝ᵥ u = 0) (hDu : FixedV D u)
    (hDA : ∀ σ, FixedM D (E.A σ)) (hDT : ∀ σ, FixedM D (E.T σ))
    (hDρ : FixedV D (rhoRow w W)) (hDG : FixedM D (gram w W))
    (hdb : ∀ σ, dv D (b σ) =
      χ⁻¹ • (E.Δ σ *ᵥ u + (readRow (gram w W) ℓ b σ ⬝ᵥ u) • e0 w))
    (hsum : ∀ x, InKe w ((E.Δ 1 *ᵥ x - (rhoRow w W ⬝ᵥ x) • b 1) +
      (E.Δ (-1) *ᵥ x - (rhoRow w W ⬝ᵥ x) • b (-1))))
    (hconst : ∀ x, FixedV D x → InKe w (dv D
      (projExpr (E.A 1) (E.T 1) (rhoRow w W) (b 1) (readRow (gram w W) ℓ b 1) u x +
        projExpr (E.A (-1)) (E.T (-1)) (rhoRow w W) (b (-1)) (readRow (gram w W) ℓ b (-1)) u x))) :
    bilG W u (E.Δ 1 *ᵥ u) ≠ 0 → InKe w (E.Δ 1 *ᵥ u) := by
  intro hq
  have hDχi : D χ⁻¹ = 0 := by rw [Derivation.leibniz_inv, hDχ]; simp
  -- the test vector
  set x : Fin (w + 1) → K := mono w w with hx
  have hDx : FixedV D x := by
    intro i; simp only [hx, mono]; split_ifs <;> simp
  have hωx : rhoRow w W ⬝ᵥ x = constantCoeff W := rhoRow_mono_top W
  have hDω : D (rhoRow w W ⬝ᵥ x) = 0 := FixedV.dot hDρ hDx
  -- fixedness
  have hDΔ : ∀ σ, FixedM D (E.Δ σ) := fun σ => fixedM_sub (hDA σ) (hDT σ)
  have hΔu : ∀ σ, FixedV D (E.Δ σ *ᵥ u) := fun σ => FixedV.mulVec (hDΔ σ) hDu
  have hΔx : ∀ σ, FixedV D (E.Δ σ *ᵥ x) := fun σ => FixedV.mulVec (hDΔ σ) hDx
  have hGΔu : ∀ σ, FixedV D (gram w W *ᵥ (E.Δ σ *ᵥ u)) := fun σ => FixedV.mulVec hDG (hΔu σ)
  have hDq : ∀ σ y, FixedV D y → D (bilG W y (E.Δ σ *ᵥ u)) = 0 := fun σ y hy =>
    FixedV.dot hy (hGΔu σ)
  -- notation
  set t : ℤˣ → K := fun σ => readRow (gram w W) ℓ b σ ⬝ᵥ u with ht
  set m : K := dv D ℓ ⬝ᵥ u with hm
  set m2 : K := dv D (dv D ℓ) ⬝ᵥ u with hm2
  set m2x : K := dv D (dv D ℓ) ⬝ᵥ x with hm2x
  set q : K := bilG W u (E.Δ 1 *ᵥ u) with hqdef
  -- `q` for the other reading
  have hqneg : bilG W u (E.Δ (-1) *ᵥ u) = -q := by
    have h1 : E.Δ (-1) = -adj (gram w W) (E.Δ 1) := by rw [E.adj_Δ hW]; simp
    rw [h1, Matrix.neg_mulVec, bilG_neg_right, bilG_comm, bilG_adj hW]
  -- the second derivative of `b_σ`
  have hDDb : ∀ σ, dv D (dv D (b σ)) = (χ⁻¹ * D (t σ)) • e0 w := by
    intro σ
    rw [hdb σ, dv_smul, dv_add, (hΔu σ).dv_eq, dv_smul, fixedV_e0.dv_eq]
    simp only [hDχi, zero_smul, zero_add, smul_zero, add_zero, smul_smul, ht]
  -- the first derivative of `t_σ` and of `r_σ · y`
  have hDr : ∀ σ y, FixedV D y → D (readRow (gram w W) ℓ b σ ⬝ᵥ y) =
      dv D ℓ ⬝ᵥ y + χ⁻¹ * (bilG W y (E.Δ (-σ) *ᵥ u) + t (-σ) * (rhoRow w W ⬝ᵥ y)) := by
    intro σ y hy
    rw [dv_dot, hy.dv_eq, dotProduct_zero, add_zero]
    have : dv D (readRow (gram w W) ℓ b σ) =
        dv D ℓ + gram w W *ᵥ (χ⁻¹ • (E.Δ (-σ) *ᵥ u + t (-σ) • e0 w)) := by
      unfold readRow rowOf
      rw [dv_add, dv_mulVec hDG, hdb (-σ)]
    rw [this]
    simp only [add_dotProduct, Matrix.mulVec_smul, Matrix.mulVec_add, gram_mulVec_e0,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (gram w W *ᵥ (E.Δ (-σ) *ᵥ u)) y]
    rfl
  have hDDr : ∀ σ y, FixedV D y → D (D (readRow (gram w W) ℓ b σ ⬝ᵥ y)) =
      dv D (dv D ℓ) ⬝ᵥ y + χ⁻¹ * (D (t (-σ)) * (rhoRow w W ⬝ᵥ y)) := by
    intro σ y hy
    have h1 : D (dv D ℓ ⬝ᵥ y) = dv D (dv D ℓ) ⬝ᵥ y := by
      rw [dv_dot, hy.dv_eq, dotProduct_zero, add_zero]
    have h2 : D (rhoRow w W ⬝ᵥ y) = 0 := FixedV.dot hDρ hy
    rw [hDr σ y hy]
    simp only [map_add, h1, Derivation.leibniz, hDχi, smul_eq_mul, hDq _ y hy, h2]
    ring
  -- values of the derivatives
  have hDt1 : D (t 1) = m - χ⁻¹ * q := by
    have := hDr 1 u hDu
    rw [hu, mul_zero, add_zero] at this
    rw [hqneg] at this
    simp only [ht, hm]
    rw [this]; ring
  have hDt2 : D (t (-1)) = m + χ⁻¹ * q := by
    have := hDr (-1) u hDu
    rw [hu, mul_zero, add_zero, neg_neg] at this
    simp only [ht, hm]
    rw [this]
  have hDDt : ∀ σ, D (D (t σ)) = m2 := by
    intro σ
    have h2 := hDDr σ u hDu
    simp only [hu, mul_zero, add_zero] at h2
    simp only [ht, hm2]
    rw [h2]
  have hDDs1 : D (D (readRow (gram w W) ℓ b 1 ⬝ᵥ x)) =
      m2x + χ⁻¹ * (D (t (-1)) * constantCoeff W) := by
    rw [hDDr 1 x hDx, hωx]
  have hDDs2 : D (D (readRow (gram w W) ℓ b (-1) ⬝ᵥ x)) =
      m2x + χ⁻¹ * (D (t 1) * constantCoeff W) := by
    rw [hDDr (-1) x hDx, hωx, neg_neg]
  -- the second derivative of the projected expression
  have hDDF : ∀ σ, dv D (dv D (projExpr (E.A σ) (E.T σ) (rhoRow w W) (b σ)
      (readRow (gram w W) ℓ b σ) u x)) =
      D (D (t σ)) • (E.Δ σ *ᵥ x - (rhoRow w W ⬝ᵥ x) • b σ)
        - (2 * (rhoRow w W ⬝ᵥ x) * D (t σ)) • dv D (b σ)
        + (projKappa (E.A σ) (rhoRow w W) u x - t σ * (rhoRow w W ⬝ᵥ x)) • dv D (dv D (b σ))
        + D (D (readRow (gram w W) ℓ b σ ⬝ᵥ x)) • (E.Δ σ *ᵥ u) := by
    intro σ
    rw [projExpr_decomp]
    have hy1 : FixedV D (rm u (x - E.A σ *ᵥ x)) :=
      hDu.rm (hDx.sub (FixedV.mulVec (hDA σ) hDx))
    have hy2 : FixedV D (rm (E.A σ *ᵥ u) (E.A σ *ᵥ x)) :=
      (FixedV.mulVec (hDA σ) hDu).rm (FixedV.mulVec (hDA σ) hDx)
    have hy3 : FixedV D (rm (E.A σ *ᵥ u) x) := (FixedV.mulVec (hDA σ) hDu).rm hDx
    have hc : FixedV D (projConst (E.A σ) (E.T σ) u x) :=
      ((FixedV.mulVec (hDT σ) hy1).add hy2).sub (FixedV.mulVec (hDT σ) hy3)
    have hκ : D (projKappa (E.A σ) (rhoRow w W) u x) = 0 := by
      unfold projKappa
      rw [map_sub, FixedV.dot hDρ hy1, FixedV.dot hDρ hy3, sub_zero]
    exact dd_expr (D := D) _ _ _ _ _ _ _ _ hc (hΔx σ) (hΔu σ) hκ hDω
  -- the constant of `hconst`
  obtain ⟨c3, hc3⟩ := hconst x hDx
  have hS : dv D (dv D (projExpr (E.A 1) (E.T 1) (rhoRow w W) (b 1)
        (readRow (gram w W) ℓ b 1) u x)) +
      dv D (dv D (projExpr (E.A (-1)) (E.T (-1)) (rhoRow w W) (b (-1))
        (readRow (gram w W) ℓ b (-1)) u x)) = D c3 • e0 w := by
    rw [← dv_add, ← dv_add, hc3, dv_smul, fixedV_e0.dv_eq]
    simp
  obtain ⟨c1, hc1⟩ := E.paired u hu
  obtain ⟨c2, hc2⟩ := hsum x
  rw [hDDF 1, hDDF (-1), hDDb 1, hDDb (-1), hdb 1, hdb (-1), hDDt 1, hDDt (-1), hDDs1, hDDs2,
    hDt1, hDt2, hωx] at hS
  rw [hωx] at hc2
  have hc1' : E.Δ 1 *ᵥ u + E.Δ (-1) *ᵥ u = c1 • e0 w := by
    rw [← Matrix.add_mulVec]; exact hc1
  obtain ⟨n, hn⟩ := two_starts_algebra (e0 w) (E.Δ 1 *ᵥ u) (E.Δ (-1) *ᵥ u)
    (E.Δ 1 *ᵥ x - constantCoeff W • b 1) (E.Δ (-1) *ᵥ x - constantCoeff W • b (-1))
    χ⁻¹ (constantCoeff W) q m m2 m2x (t 1) (t (-1))
    (projKappa (E.A 1) (rhoRow w W) u x) (projKappa (E.A (-1)) (rhoRow w W) u x)
    (m - χ⁻¹ * q) (m + χ⁻¹ * q) c1 c2 (D c3) rfl rfl hc1' hc2 hS
  have h6 : (6 * χ⁻¹ ^ 2 * constantCoeff W * q) ≠ 0 := by
    have h6' : (6 : K) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h6' (pow_ne_zero 2 (inv_ne_zero hχ))) hW) hq
  refine ⟨(6 * χ⁻¹ ^ 2 * constantCoeff W * q)⁻¹ * n, ?_⟩
  have := congrArg (fun v => (6 * χ⁻¹ ^ 2 * constantCoeff W * q)⁻¹ • v) hn
  simp only [smul_smul, inv_mul_cancel₀ h6, one_smul] at this
  exact this

end SkewRestorationClock.Cell
