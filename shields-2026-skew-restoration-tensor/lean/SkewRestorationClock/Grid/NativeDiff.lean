/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NativeDiff.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.NativeBoards
import SkewRestorationClock.Compensation.Comp2Caps
import SkewRestorationClock.Compensation.LastColumn
import SkewRestorationClock.Compensation.Comp2PairNativeChoices

/-!
# The two neutral projections differ by a nonzero multiple of `E_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers» (after
`lem:include`): "The two neutral projections differ by a nonzero multiple of `E_0`: their difference has only
the first row, and multiplying by `M_{1/W}` leaves only the last column by the opposite first-row test.  They are
distinct since [...] (`eq:flags`)".

`native_diff_E0`: two heads `N₀`, `N₁` that agree with the initial head `I` off the first row (`InitialCap`) and
with the terminal head `T` on `R_0 = ker ρ_W` satisfy `N₁ - N₀ = d • E_0`: the difference has only the first row
and kills `R_0`, so it is a multiple of `e ρ` (`free_action_rank_one`).
`native_projection_diff`: with the gauge of the initial board, the neutral projections of two padded inverses of
one matrix with different flags differ by `d • E_0` with `d ≠ 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Compensation
  SkewRestorationClock.Ribbon PowerSeries Matrix

theorem native_diff_E0 {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (I T N₀ N₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c₀ : InitialCap I N₀) (c₁ : InitialCap I N₁)
    (t₀ : ∀ x, rhoRow w W ⬝ᵥ x = 0 → T *ᵥ x = N₀ *ᵥ x)
    (t₁ : ∀ x, rhoRow w W ⬝ᵥ x = 0 → T *ᵥ x = N₁ *ᵥ x) :
    ∃ d : K, N₁ - N₀ = d • E0 w W := by
  set Δ := N₁ - N₀ with hΔ
  have hoff : ∀ i j, i ≠ 0 → Δ i j = 0 := by
    intro i j hi
    simp only [hΔ, Matrix.sub_apply, c₀ i j hi, c₁ i j hi, sub_self]
  have hker : ∀ x, rhoRow w W ⬝ᵥ x = 0 → Δ *ᵥ x = 0 := by
    intro x hx
    simp only [hΔ, Matrix.sub_mulVec, ← t₀ x hx, ← t₁ x hx, sub_self]
  have hrank := free_action_rank_one hW Δ hker
  refine ⟨Δ 0 (Fin.last w) / constantCoeff W, ?_⟩
  ext i j
  have h1 := congrFun (hrank (Pi.single j 1)) i
  simp only [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul] at h1
  have hρ : rhoRow w W ⬝ᵥ (Pi.single j (1 : K)) = rhoRow w W j := by simp [dotProduct_single]
  rw [hρ] at h1
  have hlast : (Δ *ᵥ lastVec w) i = Δ i (Fin.last w) := by
    rw [lastVec, mulVec_single_apply]
  rw [hlast] at h1
  simp only [Matrix.smul_apply, E0, Matrix.vecMulVec_apply, e0, smul_eq_mul]
  by_cases hi : i = 0
  · subst hi
    have : Δ 0 j = rhoRow w W j / constantCoeff W * Δ 0 (Fin.last w) := by
      simpa [Matrix.col_apply] using h1
    simp only [Pi.single_eq_same, one_mul]
    rw [this]
    field_simp
  · rw [hoff i j hi]
    simp [Pi.single_apply, hi]

theorem E0_ne_zero {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) :
    E0 w W ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) (Fin.last w)
  simp only [E0, Matrix.vecMulVec_apply, e0, Pi.single_eq_same, one_mul, Matrix.zero_apply] at this
  apply hW
  simpa [rhoRow] using this

/-- **The neutral projections of two padded inverses with different flags differ by `d • E_0`, `d ≠ 0`.**
`P_L = M_{1/U} L M_{H U}`, with the common gauge `U` (`constantCoeff U ≠ 0`); `I`, `T` the initial and terminal
heads, `W` with `constantCoeff W ≠ 0`. -/
theorem native_projection_diff {w : ℕ} {H U W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hU : constantCoeff U ≠ 0) (hHU : constantCoeff (H * U) ≠ 0)
    {M L₀ L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C₀ I₀ C₁ I₁ : Finset (Fin (w + 1))}
    (h₀ : IsPaddedInverse M L₀ C₀ I₀) (h₁ : IsPaddedInverse M L₁ C₁ I₁) (hne : C₀ ≠ C₁ ∨ I₀ ≠ I₁)
    (I T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (c₀ : InitialCap I (projOpOf L₀ H U)) (c₁ : InitialCap I (projOpOf L₁ H U))
    (t₀ : ∀ x, rhoRow w W ⬝ᵥ x = 0 → T *ᵥ x = projOpOf L₀ H U *ᵥ x)
    (t₁ : ∀ x, rhoRow w W ⬝ᵥ x = 0 → T *ᵥ x = projOpOf L₁ H U *ᵥ x) :
    ∃ d : LambdaField, d ≠ 0 ∧ projOpOf L₁ H U - projOpOf L₀ H U = d • E0 w W := by
  obtain ⟨d, hd⟩ := native_diff_E0 hW I T _ _ c₀ c₁ t₀ t₁
  refine ⟨d, ?_, hd⟩
  have hE := E0_ne_zero (w := w) hW
  refine scalar_ne_zero_of_flags_ne (Gl := mulMat w U⁻¹) (Gr := mulMat w (H * U))
    (Gl' := mulMat w U) (Gr' := mulMat w (H * U)⁻¹) ?_ ?_ h₀ h₁ hne ?_ hE
  · rw [← mulMat_mul, PowerSeries.mul_inv_cancel U hU, mulMat_one]
  · rw [← mulMat_mul, PowerSeries.mul_inv_cancel _ hHU, mulMat_one]
  · have := hd
    unfold projOpOf at this
    exact this

/-- **Item (i) at the `N = 20` mate from the general lemma**: the cap table `VV`, `R = {2}`, `C = {0}`,
`s = 1`, `t = 0`, `w = 2`; the flags of `Z_0` are `{0, 1}` (columns) and `{0, 2}` (rows), as in
`Compensation.exists_Z0_padded_inverse`. -/
theorem n20_native_padded :
    (∃ L₀ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField,
      IsPaddedInverse (mulMat 2 jtSeries) L₀
        (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 0 0).2)
        (Finset.univ.filter fun r : Fin (2 + 1) => (r : ℕ) ∈ (slotHead .b 1 0 {2} {0} 0 0).1)) ∧
    (∃ L₁ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField,
      IsPaddedInverse (mulMat 2 jtSeries) L₁
        (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 1 1).2)
        (Finset.univ.filter fun r : Fin (2 + 1) => (r : ℕ) ∈ (slotHead .b 1 0 {2} {0} 1 1).1)) := by
  obtain ⟨h01, -, -, -⟩ := capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  refine exists_native_padded (w := 2) (by unfold IsBase; decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_
  · rw [h01]; decide
  · rw [h01]
    intro x
    unfold prefixCount
    rcases Nat.lt_or_ge x 3 with hx | hx
    · interval_cases x <;> decide
    · have e1 : Finset.filter (fun r => r ≤ x) (({2}, {1, 0}) : Finset ℕ × Finset ℕ).1 =
          (({2}, {1, 0}) : Finset ℕ × Finset ℕ).1 :=
        Finset.filter_true_of_mem (by intro y hy; simp at hy; omega)
      have e2 : Finset.filter (fun r => r ≤ x) (({2}, {1, 0}) : Finset ℕ × Finset ℕ).2 =
          (({2}, {1, 0}) : Finset ℕ × Finset ℕ).2 :=
        Finset.filter_true_of_mem (by intro y hy; simp at hy; omega)
      rw [e1, e2]; decide

end SkewRestorationClock.Grid
