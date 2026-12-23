/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ProjComplement.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.StripSquare

/-!
# Two conjugated padded-inverse projections with exchanged lists are complementary

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "the image and kernel descriptions give
`Ã = 1 - SAS`", in its linear-algebra form.

For `X = Tu₂ L₂ V₂` and `Y = Tu₁ L₁ V₁`, with `L₁` a padded inverse on `(C, I)` and `L₂` a padded
inverse on `(Iᶜ, Cᶜ)`, `V₂ Tu₁ = c` and `Tu₂ V₁ = c⁻¹` (`c ≠ 0`), and both `X`, `Y` idempotent,
`X + Y = 1`.  The kernel of `Y` lies in the image of `X`, and `X Y = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix

variable {p : ℕ} {K : Type*} [Field K]

theorem L_mul_L_eq_zero {M1 M2 L1 L2 : Matrix (Fin p) (Fin p) K} {C I C' I' : Finset (Fin p)}
    (h1 : IsPaddedInverse M1 L1 C I) (h2 : IsPaddedInverse M2 L2 C' I')
    (hI : ∀ x, x ∈ I' ↔ x ∉ C) : L2 * L1 = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ C
  · rw [h2.col_eq_zero a k (fun h => (hI k).mp h hk), zero_mul]
  · rw [h1.row_eq_zero k hk b, mul_zero]

theorem proj_add_eq_one {M1 M2 L1 L2 Tu1 V1 Tu2 V2 : Matrix (Fin p) (Fin p) K}
    {C I C' I' : Finset (Fin p)} {c : K} (hc : c ≠ 0)
    (h1 : IsPaddedInverse M1 L1 C I) (h2 : IsPaddedInverse M2 L2 C' I')
    (hC : ∀ x, x ∈ C' ↔ x ∉ I) (hI : ∀ x, x ∈ I' ↔ x ∉ C)
    (e1 : V2 * Tu1 = c • (1 : Matrix (Fin p) (Fin p) K))
    (e2 : Tu2 * V1 = c⁻¹ • (1 : Matrix (Fin p) (Fin p) K))
    (hX : (Tu2 * L2 * V2) * (Tu2 * L2 * V2) = Tu2 * L2 * V2)
    (hY : (Tu1 * L1 * V1) * (Tu1 * L1 * V1) = Tu1 * L1 * V1) :
    Tu2 * L2 * V2 + Tu1 * L1 * V1 = 1 := by
  classical
  have hLL := L_mul_L_eq_zero h1 h2 hI
  have e1v : ∀ t : Fin p → K, V2 *ᵥ (Tu1 *ᵥ t) = c • t := fun t => by
    rw [Matrix.mulVec_mulVec, e1, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e2v : ∀ t : Fin p → K, Tu2 *ᵥ (V1 *ᵥ t) = c⁻¹ • t := fun t => by
    rw [Matrix.mulVec_mulVec, e2, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hXv : ∀ t, (Tu2 * L2 * V2) *ᵥ t = Tu2 *ᵥ (L2 *ᵥ (V2 *ᵥ t)) := fun t => by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hYv : ∀ t, (Tu1 * L1 * V1) *ᵥ t = Tu1 *ᵥ (L1 *ᵥ (V1 *ᵥ t)) := fun t => by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- the image of `Y` is killed by `X`
  have hXY : ∀ x, (Tu2 * L2 * V2) *ᵥ ((Tu1 * L1 * V1) *ᵥ x) = 0 := fun x => by
    rw [hYv, hXv, e1v, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hLL, Matrix.zero_mulVec,
      smul_zero, Matrix.mulVec_zero]
  -- the kernel of `Y` lies in the image of `X`
  have hker : ∀ x, (Tu1 * L1 * V1) *ᵥ x = 0 → ∃ x', (Tu2 * L2 * V2) *ᵥ x' = x := by
    intro x hx
    rw [hYv] at hx
    have h0 : L1 *ᵥ (V1 *ᵥ x) = 0 := by
      have := congrArg (fun t => V2 *ᵥ t) hx
      simp only [e1v, Matrix.mulVec_zero] at this
      exact (smul_eq_zero.mp this).resolve_left hc
    have hz := ML_kernel h1 h0
    set w : Fin p → K := c • (V1 *ᵥ x) with hw
    have hwC : ∀ a, a ∉ C' → w a = 0 := fun a ha => by
      have : a ∈ I := by_contra fun h => ha ((hC a).mpr h)
      simp only [hw, Pi.smul_apply, hz a this, smul_zero]
    have hLM := LM_mulVec h2 hwC
    refine ⟨c⁻¹ • (Tu1 *ᵥ (M2 *ᵥ w)), ?_⟩
    rw [hXv, Matrix.mulVec_smul, e1v, smul_smul, inv_mul_cancel₀ hc, one_smul, hLM, hw,
      Matrix.mulVec_smul, e2v, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have key : ∀ x, (Tu2 * L2 * V2 + Tu1 * L1 * V1) *ᵥ x = x := by
    intro x
    set y := (Tu1 * L1 * V1) *ᵥ x with hy
    have hz : (Tu1 * L1 * V1) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hy, Matrix.mulVec_mulVec, hY, sub_self]
    obtain ⟨x', hx'⟩ := hker _ hz
    have hXz : (Tu2 * L2 * V2) *ᵥ (x - y) = x - y := by
      rw [← hx', Matrix.mulVec_mulVec, hX]
    have hXy : (Tu2 * L2 * V2) *ᵥ y = 0 := hXY x
    have hxx : x = (x - y) + y := by abel
    calc (Tu2 * L2 * V2 + Tu1 * L1 * V1) *ᵥ x
        = (Tu2 * L2 * V2) *ᵥ x + y := by rw [Matrix.add_mulVec]
      _ = (Tu2 * L2 * V2) *ᵥ ((x - y) + y) + y := by rw [← hxx]
      _ = x := by rw [Matrix.mulVec_add, hXz, hXy]; abel
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, key x, Matrix.one_mulVec]

end SkewRestorationClock.Domino
