/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ChainStep.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.PoleChain
import SkewRestorationClock.Ribbon.Dominance
import SkewRestorationClock.Operators.PoleSupport

/-!
# One step of the reduced triangular chain

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "Keep each selected opening column and closing
row, eliminating all other proper seats.  The eliminated diagonal blocks ... are regular and
invertible on the normal ... The entry from `x_{i-1}` to `x_i + b` ... is monic in
`h_{b+x_i-x_{i-1}}` with only lower letters elsewhere."

* `schur_cleared`: elimination of the non-seat unknowns from a square system with two seat
  columns and one seat row, with no division: if `A u_E + u_κ b_κ + u_λ b_λ = F_E` and
  `c · u_E + d_κ u_κ + d_λ u_λ = F_r`, then
  `(det A d_κ - c adj(A) b_κ) u_κ + (det A d_λ - c adj(A) b_λ) u_λ = det A F_r - c adj(A) F_E`.
* `chain_step`: in the expansion `ι` at the pole coordinate of a prime, let `A` have the
  determinant `D` of nonzero value at the pole, entries of `A`, `b_λ`, `c` in the letters below
  `h_j`, `d_λ = h_j`, and let the Schur coefficient of `u_κ` expand to `T`.  Then
  `s u_λ + T u_κ = g` with `s` a power series of positive constant coefficient and `g` of pole order
  at most that of the forcing.  This is the relation `s_i u_{i-1} + T u_i = g_i` consumed by
  `chain_leadS`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open HahnSeries SkewGluing SkewRestorationClock.Operators Matrix

section Algebra

variable {K : Type*} [CommRing K] {E : Type*} [Fintype E] [DecidableEq E]

/-- **Elimination of the non-seat unknowns, cleared of denominators.** -/
theorem schur_cleared (A : Matrix E E K) (bκ bl c : E → K) (dκ dl uκ ul Fr : K)
    (uE FE : E → K) (h1 : A *ᵥ uE + uκ • bκ + ul • bl = FE)
    (h2 : c ⬝ᵥ uE + dκ * uκ + dl * ul = Fr) :
    (A.det * dκ - c ⬝ᵥ (A.adjugate *ᵥ bκ)) * uκ + (A.det * dl - c ⬝ᵥ (A.adjugate *ᵥ bl)) * ul =
      A.det * Fr - c ⬝ᵥ (A.adjugate *ᵥ FE) := by
  have h3 : A.adjugate *ᵥ FE = A.det • uE + uκ • (A.adjugate *ᵥ bκ) + ul • (A.adjugate *ᵥ bl) := by
    rw [← h1, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h4 : c ⬝ᵥ (A.adjugate *ᵥ FE) = A.det * (c ⬝ᵥ uE) + uκ * (c ⬝ᵥ (A.adjugate *ᵥ bκ)) +
      ul * (c ⬝ᵥ (A.adjugate *ᵥ bl)) := by
    rw [h3, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination h4 + A.det * h2

end Algebra

section Laurent

theorem regular_inv_of_coeff {f : LaurentSeries KK} (hf : Regular f) (h0 : f.coeff 0 ≠ 0) :
    Regular f⁻¹ ∧ (f⁻¹).coeff 0 = (f.coeff 0)⁻¹ ∧ f * f⁻¹ = 1 := by
  obtain ⟨F, rfl⟩ := hf
  have hF0 : PowerSeries.constantCoeff F ≠ 0 := by
    rw [ofPowerSeries_coeff_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0; exact h0
  have hmul : HahnSeries.ofPowerSeries ℤ KK F * HahnSeries.ofPowerSeries ℤ KK F⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel F hF0, map_one]
  have hne : HahnSeries.ofPowerSeries ℤ KK F ≠ 0 := fun h => by
    rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  have hinv : (HahnSeries.ofPowerSeries ℤ KK F)⁻¹ = HahnSeries.ofPowerSeries ℤ KK F⁻¹ :=
    inv_eq_of_mul_eq_one_right hmul
  refine ⟨⟨F⁻¹, hinv.symm⟩, ?_, by rw [hinv]; exact hmul⟩
  rw [hinv, ofPowerSeries_coeff_zero, ofPowerSeries_coeff_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_inv]

end Laurent

section Step

theorem coeff0_mul_regular {f g : LaurentSeries KK} (hf : Regular f) (hg : Regular g) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [← map_mul, ofPowerSeries_coeff_zero, ofPowerSeries_coeff_zero, ofPowerSeries_coeff_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]

/-- The cleared coefficient expression maps through a ring homomorphism. -/
theorem map_cleared {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {E : Type*}
    [Fintype E] [DecidableEq E] (A : Matrix E E R) (b c : E → R) (d : R) :
    φ (A.det * d - c ⬝ᵥ (A.adjugate *ᵥ b)) =
      (A.map φ).det * φ d - (φ ∘ c) ⬝ᵥ ((A.map φ).adjugate *ᵥ (φ ∘ b)) := by
  have h1 : φ A.det = (A.map φ).det := RingHom.map_det φ A
  have h2 : (A.map φ).adjugate = A.adjugate.map φ := by
    have := RingHom.map_adjugate φ A
    simpa [RingHom.mapMatrix_apply] using this.symm
  rw [map_sub, map_mul, h1, RingHom.map_dotProduct, h2]
  congr 2
  funext i
  exact RingHom.map_mulVec φ A.adjugate b i

/-- **One step of the reduced chain.**  Let `ι` be the expansion at the pole coordinate of the
prime with expansion point `c₀` in the field of the letters below `h_j`.  Let the unknowns `u_E`,
`u_κ`, `u_ℓ` satisfy the eliminated equations `A u_E + u_κ b_κ + u_ℓ b_ℓ = F_E` and the seat
equation `c · u_E + d_κ u_κ + h_j u_ℓ = F_r`, where `A`, `b_ℓ`, `c` involve only letters below
`h_j`, `det A` has a nonzero value at the pole, and the cleared Schur coefficient of `u_κ`
expands to `T det A`.  If the forcing has pole order at most `a`, then
`s ι(u_ℓ) + T ι(u_κ) = g` with `s` a power series of positive constant coefficient and `g` of pole
order at most `a`. -/
theorem chain_step {b j : ℕ+} {c₀ : KK} (hc₀ : c₀ ∈ lowSub b j) (hjb : j ≠ b)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b c₀ p)
    {E : Type*} [Fintype E] [DecidableEq E]
    (A : Matrix E E Lambda) (bκ bl c : E → Lambda) (dκ : Lambda)
    (hA : ∀ e e', ∀ k ∈ (A e e').vars, k < j) (hbl : ∀ e, ∀ k ∈ (bl e).vars, k < j)
    (hc : ∀ e, ∀ k ∈ (c e).vars, k < j)
    (hD0 : (expandHom b c₀ A.det).coeff 0 ≠ 0)
    (hκ : expandHom b c₀ (A.det * dκ - c ⬝ᵥ (A.adjugate *ᵥ bκ)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * expandHom b c₀ A.det)
    (uκ ul Fr : LambdaField) (uE FE : E → LambdaField)
    (h1 : (A.map (algebraMap Lambda LambdaField)) *ᵥ uE +
      uκ • (algebraMap Lambda LambdaField ∘ bκ) + ul • (algebraMap Lambda LambdaField ∘ bl) = FE)
    (h2 : (algebraMap Lambda LambdaField ∘ c) ⬝ᵥ uE + algebraMap Lambda LambdaField dκ * uκ +
      algebraMap Lambda LambdaField (MvPolynomial.X j) * ul = Fr)
    {a : ℤ} (hFr : PoleLE (ι Fr) a) (hFE : ∀ e, PoleLE (ι (FE e)) a) :
    ∃ s g : LaurentSeries KK,
      (∃ σ : PowerSeries KK, s = HahnSeries.ofPowerSeries ℤ KK σ ∧ 0 < PowerSeries.coeff 0 σ) ∧
      PoleLE g a ∧ s * ι ul + HahnSeries.single (1 : ℤ) (1 : KK) * ι uκ = g := by
  classical
  set φ := algebraMap Lambda LambdaField with hφ
  set D : Lambda := A.det with hD
  set Nκ : Lambda := A.det * dκ - c ⬝ᵥ (A.adjugate *ᵥ bκ) with hNκ
  set Nl : Lambda := A.det * MvPolynomial.X j - c ⬝ᵥ (A.adjugate *ᵥ bl) with hNl
  -- the cleared identity over `Frac Λ`
  have hcl := schur_cleared (A.map φ) (φ ∘ bκ) (φ ∘ bl) (φ ∘ c) (φ dκ) (φ (MvPolynomial.X j))
    uκ ul Fr uE FE h1 h2
  have hdet : (A.map φ).det = φ A.det := (RingHom.map_det φ A).symm
  rw [← map_cleared φ A bκ c dκ, ← map_cleared φ A bl c (MvPolynomial.X j), hdet] at hcl
  have hcl' : φ Nκ * uκ + φ Nl * ul = φ D * Fr - (φ ∘ c) ⬝ᵥ ((A.map φ).adjugate *ᵥ FE) := by
    exact hcl
  -- apply `ι`
  have hDreg : Regular (expandHom b c₀ D) := regular_of_expand b c₀ D
  obtain ⟨hDinvreg, hDinv0, hDinv⟩ := regular_inv_of_coeff hDreg hD0
  have hDne : expandHom b c₀ D ≠ 0 := fun h => hD0 (by rw [h]; simp)
  have hιD : ι (φ D) = expandHom b c₀ D := hι D
  have hZ : ι ((φ ∘ c) ⬝ᵥ ((A.map φ).adjugate *ᵥ FE)) =
      ∑ e, expandHom b c₀ (c e) * ∑ e', expandHom b c₀ (A.adjugate e e') * ι (FE e') := by
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply, map_sum, map_mul, hι]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun e' _ => ?_
    congr 1
    have : (A.map φ).adjugate e e' = φ (A.adjugate e e') := by
      have := RingHom.map_adjugate φ A
      have h3 := congrFun (congrFun this e) e'
      simpa [RingHom.mapMatrix_apply] using h3.symm
    rw [this, hι]
  have hZle : PoleLE (∑ e, expandHom b c₀ (c e) * ∑ e', expandHom b c₀ (A.adjugate e e') * ι (FE e')) a := by
    refine PoleLE.sum _ _ fun e _ => PoleLE.mul_regular (regular_of_expand b c₀ _) ?_
    refine PoleLE.sum _ _ fun e' _ => PoleLE.mul_regular (regular_of_expand b c₀ _) (hFE e')
  have hι' := congrArg ι hcl'
  rw [map_add ι, map_mul ι (φ Nκ) uκ, map_mul ι (φ Nl) ul, map_sub ι, map_mul ι (φ D) Fr, hZ,
    hι Nκ, hι Nl, hιD, hκ] at hι'
  -- the coefficient of `u_ℓ`
  have hNlreg : Regular (expandHom b c₀ Nl) := regular_of_expand b c₀ Nl
  set s : LaurentSeries KK := expandHom b c₀ Nl * (expandHom b c₀ D)⁻¹ with hs
  have hsreg : Regular s := Regular.mul hNlreg hDinvreg
  have hscoeff : s.coeff 0 = evalAt b c₀ Nl / evalAt b c₀ D := by
    rw [hs, coeff0_mul_regular hNlreg hDinvreg, hDinv0, coeff_expandHom_zero',
      coeff_expandHom_zero', div_eq_mul_inv]
  -- positivity
  let S0 : Subalgebra ℚ Lambda := MvPolynomial.supported ℚ {k : ℕ+ | k < j}
  have hAS : ∀ e e', A e e' ∈ S0 := fun e e' =>
    MvPolynomial.mem_supported.mpr (fun k hk => hA e e' k (by exact hk))
  have hDS : D ∈ S0 := det_mem_subalgebra' S0 A hAS
  have hRS : (-(c ⬝ᵥ (A.adjugate *ᵥ bl))) ∈ S0 := by
    refine Subalgebra.neg_mem _ ?_
    refine Subalgebra.sum_mem _ fun e _ => Subalgebra.mul_mem _ ?_ ?_
    · exact MvPolynomial.mem_supported.mpr (fun k hk => hc e k (by exact hk))
    · refine Subalgebra.sum_mem _ fun e' _ => Subalgebra.mul_mem _
        (adjugate_mem_subalgebra S0 A hAS e e') ?_
      exact MvPolynomial.mem_supported.mpr (fun k hk => hbl e' k (by exact hk))
  have hDv : ∀ k ∈ D.vars, k < j := fun k hk => MvPolynomial.mem_supported.mp hDS (by exact hk)
  have hRv : ∀ k ∈ (-(c ⬝ᵥ (A.adjugate *ᵥ bl))).vars, k < j := fun k hk =>
    MvPolynomial.mem_supported.mp hRS (by exact hk)
  have hNl' : Nl = MvPolynomial.X j * D + (-(c ⬝ᵥ (A.adjugate *ᵥ bl))) := by
    rw [hNl, hD]; ring
  have hpos : 0 < toLexHom (letterHahn j) + evalAt b c₀ (-(c ⬝ᵥ (A.adjugate *ᵥ bl))) /
      evalAt b c₀ D := pos_ratio hc₀ D _ hDv hRv
  have hD0' : evalAt b c₀ D ≠ 0 := by rw [← coeff_expandHom_zero']; exact hD0
  have hspos : 0 < s.coeff 0 := by
    rw [hscoeff, hNl', map_add, map_mul, evalAt_X_ne b c₀ j hjb]
    have : (toLexHom (letterHahn j) * evalAt b c₀ D +
        evalAt b c₀ (-(c ⬝ᵥ (A.adjugate *ᵥ bl)))) / evalAt b c₀ D =
        toLexHom (letterHahn j) + evalAt b c₀ (-(c ⬝ᵥ (A.adjugate *ᵥ bl))) / evalAt b c₀ D := by
      field_simp
    rw [this]; exact hpos
  obtain ⟨σ, hσ⟩ := hsreg
  refine ⟨s, ι Fr - (expandHom b c₀ D)⁻¹ * ∑ e, expandHom b c₀ (c e) *
      ∑ e', expandHom b c₀ (A.adjugate e e') * ι (FE e'), ⟨σ, hσ.symm, ?_⟩, ?_, ?_⟩
  · rw [← ofPowerSeries_coeff_zero, hσ]; exact hspos
  · refine PoleLE.sub hFr ?_
    exact PoleLE.mul_regular hDinvreg hZle
  · rw [hs]
    linear_combination (expandHom b c₀ D)⁻¹ * hι' -
      (HahnSeries.single (1 : ℤ) (1 : KK) * ι uκ - ι Fr) * hDinv

end Step

end SkewRestorationClock.Ribbon
