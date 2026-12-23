/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/RegisterRank.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.NERank
import SkewRestorationClock.Domino.LeadingColors

/-!
# Equal upper triangles give equal neutral lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`lem:register`): "This gives equality of the complete upper triangles of the corresponding two
neutral projections at `t = 0`.  The northeast rank test of `sec:clock` gives both neutral lists."

`lists_eq_of_upper_eq`: two projections `A₁ L₁ B₁`, `A₂ L₂ B₂` (`L_k` padded inverses of lower
triangular matrices with selected columns `C_k` and selected rows `I_k`, `A_k`, `B_k` lower
triangular units) that agree on the upper triangle (including the diagonal) have `C₁ = C₂` and
`I₁ = I₂`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix SkewRestorationClock.Operators

variable {n : ℕ} {K : Type*} [Field K]

theorem lists_eq_of_upper_eq {M₁ L₁ M₂ L₂ A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) K}
    {C₁ I₁ C₂ I₂ : Finset (Fin n)}
    (h₁ : IsPaddedInverse M₁ L₁ C₁ I₁) (h₂ : IsPaddedInverse M₂ L₂ C₂ I₂)
    (hM₁ : ∀ j c : Fin n, j < c → M₁ j c = 0) (hM₂ : ∀ j c : Fin n, j < c → M₂ j c = 0)
    (hA₁ : LowerUnit A₁) (hB₁ : LowerUnit B₁) (hA₂ : LowerUnit A₂) (hB₂ : LowerUnit B₂)
    (hP : ∀ a b, a ≤ b → (A₁ * L₁ * B₁) a b = (A₂ * L₂ * B₂) a b) :
    C₁ = C₂ ∧ I₁ = I₂ := by
  have hLE : ∀ i, neLE (A₁ * L₁ * B₁) i = neLE (A₂ * L₂ * B₂) i := fun i => by
    ext a b; exact hP _ _ (a.2.trans b.2)
  have hLT : ∀ i, neLT (A₁ * L₁ * B₁) i = neLT (A₂ * L₂ * B₂) i := fun i => by
    ext a b; exact hP _ _ (a.2.le.trans b.2)
  have hGT : ∀ i, neLEgt (A₁ * L₁ * B₁) i = neLEgt (A₂ * L₂ * B₂) i := fun i => by
    ext a b; exact hP _ _ (a.2.trans b.2.le)
  constructor
  · ext i
    rw [mem_iff_rank_ne h₁ hM₁ hA₁ hB₁, mem_iff_rank_ne h₂ hM₂ hA₂ hB₂, hLE, hLT]
  · ext i
    rw [mem_I_iff_rank_ne h₁ hM₁ hA₁ hB₁, mem_I_iff_rank_ne h₂ hM₂ hA₂ hB₂, hLE, hGT]

section Empty

open PowerSeries

variable {K' : Type*} [Field K'] [Algebra K K'] {p : ℕ} [NeZero p] {ζ : K'}

/-- **An empty color means the constant matrix has zero upper triangle.**  If every transformed
entry has order at least `1`, then `D(0)_{r,a} = 0` for `r ≤ a`. -/
theorem constantCoeff_upper_eq_zero (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)
    (D : Fin p → Fin p → K⟦X⟧) (h : ∀ i j : Fin p, OrdGe 1 (tSeries p ζ D i j))
    (r a : Fin p) (hra : r ≤ a) : constantCoeff (D r a) = 0 := by
  have hlevel : ∀ k : ℕ, k < p → levelPoly (constMat D) p k = 0 := by
    intro k hk
    by_contra hne
    obtain ⟨x, hx⟩ := levelSupport_nonempty hζ D hk hne
    have h1 := (leadCoeff_ne_iff hζ hpK D k x 0).mpr (by simpa using hx)
    exact h1 (h (toFin x) (toFin 0) _ (by omega))
  have hk : (a : ℕ) - r < p := by omega
  have := hlevel _ hk
  have hc := congrArg (fun q => Polynomial.coeff q (r : ℕ)) this
  simp only [levelPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single (r : ℕ)] at hc
  · simp only [ite_true, constMat] at hc
    have e : (r : ℕ) + ((a : ℕ) - r) = a := by omega
    simpa [e] using hc
  · intro b _ hb; simp [Ne.symm hb]
  · intro hr; exfalso; apply hr; rw [Finset.mem_range]; omega

omit [Algebra K K'] [NeZero p] in
theorem lowerUnit_phaseMat_map {g : K⟦X⟧} (hg : constantCoeff g ≠ 0) :
    LowerUnit ((phaseMat p g).map (constantCoeff : K⟦X⟧ →+* K)) := by
  refine ⟨fun a c hac => ?_, fun a => ?_⟩
  · simp only [Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_phaseMat]
    simp only [zero_mul, zero_add]
    have : ¬ (c : ℕ) ≤ a := not_le.mpr hac
    simp [this]
  · simp only [Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_phaseMat]
    simpa using hg

/-- **Empty color gives equal neutral lists** (`lem:register`, the rank test at `t = 0`).  Two
cyclic strip projections `P_k = M_{1/û_k} L_k M_{𝓗 û_k}` whose difference has all transformed
entries of order at least `1` have the same selected columns and rows. -/
theorem lists_eq_of_empty (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0) {H û₁ û₂ : K⟦X⟧}
    (hH : constantCoeff H ≠ 0) (h₁u : constantCoeff û₁ ≠ 0) (h₂u : constantCoeff û₂ ≠ 0)
    {L₁ L₂ : Matrix (Fin p) (Fin p) K⟦X⟧} {C₁ I₁ C₂ I₂ : Finset (Fin p)}
    (h₁ : IsPaddedInverse (phaseMat p H) L₁ C₁ I₁) (h₂ : IsPaddedInverse (phaseMat p H) L₂ C₂ I₂)
    (hempty : ∀ i j : Fin p, OrdGe 1 (tSeries p ζ (fun a b =>
      (phaseMat p û₁⁻¹ * L₁ * phaseMat p (H * û₁) -
        phaseMat p û₂⁻¹ * L₂ * phaseMat p (H * û₂)) a b) i j)) :
    C₁ = C₂ ∧ I₁ = I₂ := by
  have hlow := (lowerUnit_phaseMat_map (p := p) hH).1
  have hinv : ∀ u : K⟦X⟧, constantCoeff u ≠ 0 → constantCoeff u⁻¹ ≠ 0 := fun u hu => by
    rw [PowerSeries.constantCoeff_inv]; exact inv_ne_zero hu
  have hmul : ∀ u : K⟦X⟧, constantCoeff u ≠ 0 → constantCoeff (H * u) ≠ 0 := fun u hu => by
    rw [map_mul]; exact mul_ne_zero hH hu
  refine lists_eq_of_upper_eq (isPaddedInverse_map constantCoeff h₁)
    (isPaddedInverse_map constantCoeff h₂) hlow hlow
    (lowerUnit_phaseMat_map (hinv _ h₁u)) (lowerUnit_phaseMat_map (hmul _ h₁u))
    (lowerUnit_phaseMat_map (hinv _ h₂u)) (lowerUnit_phaseMat_map (hmul _ h₂u)) ?_
  intro a b hab
  have h0 := constantCoeff_upper_eq_zero hζ hpK _ hempty a b hab
  simp only [Matrix.sub_apply, map_sub] at h0
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  exact sub_eq_zero.mp h0

end Empty

end SkewRestorationClock.Domino
