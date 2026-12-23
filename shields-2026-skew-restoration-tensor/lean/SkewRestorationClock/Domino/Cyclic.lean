/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Cyclic.lean (neutral strip)
import SkewRestorationClock.Domino.Phases
import SkewRestorationClock.Operators.LogDet
import SkewRestorationClock.Operators.Projection

/-!
# The cyclic strip projection over `K⟦t⟧`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`): the operators of the domino comparison live on `𝒜 = K⟦t⟧[z]/(z^p - t)`.  With `C`
the allowed input phases and `I` the prohibited output phases of the neutral period, and
`M_𝓗 = phaseMat p 𝓗` (matrix over `K⟦t⟧`),
`L = E_C (E_I^t M_𝓗 E_C)^{-1} E_I^t` is the padded inverse of the selected square over `K⟦t⟧`
(`paddedInvR`, with `IsPaddedInverse` over any commutative ring); `u = 1 - L 𝓗`, `v = 𝓗 u`, and
`P = M_{1/u} L M_v` (`cycProj`).  Everything is `K⟦t⟧`-linear by construction.

`isPaddedInverse_paddedInvR`: the padded inverse exists whenever the selected square has a unit
determinant, i.e. nonzero constant term in `t` (the actual weak head).  `cycProj_idem`: `P² = P`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

section PaddedInverse

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  (M : Matrix n n R) {C I : Finset n} (e : C ≃ I)

/-- The inverse of the selected square, padded by zeros, over a commutative ring. -/
noncomputable def paddedInvR : Matrix n n R :=
  Matrix.of fun c i =>
    if hc : c ∈ C then (if hi : i ∈ I then (squareOf M e)⁻¹ ⟨c, hc⟩ (e.symm ⟨i, hi⟩) else 0)
    else 0

omit [Fintype n] in
/-- The padded inverse over a commutative ring, when the selected square has unit
determinant. -/
theorem isPaddedInverse_paddedInvR (h : IsUnit (squareOf M e).det) :
    IsPaddedInverse M (paddedInvR M e) C I where
  row_eq_zero c hc i := by simp [paddedInvR, hc]
  col_eq_zero c i hi := by simp [paddedInvR, hi]
  left c hc c' hc' := by
    have hS : (squareOf M e)⁻¹ * squareOf M e = 1 := Matrix.nonsing_inv_mul _ h
    have h1 : ∑ i ∈ I, paddedInvR M e c i * M i c' =
        ∑ b : C, (squareOf M e)⁻¹ ⟨c, hc⟩ b * M (e b) c' := by
      rw [← Finset.sum_coe_sort I (fun i => paddedInvR M e c i * M i c')]
      rw [← Equiv.sum_comp e (fun i : I => paddedInvR M e c i * M i c')]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [paddedInvR, hc]
    rw [h1]
    have := congrFun (congrFun hS ⟨c, hc⟩) ⟨c', hc'⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    refine this.trans ?_
    simp [Subtype.ext_iff]
  right i hi i' hi' := by
    have hS : squareOf M e * (squareOf M e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
    have h1 : ∑ c ∈ C, M i c * paddedInvR M e c i' =
        ∑ a : C, squareOf M e (e.symm ⟨i, hi⟩) a * (squareOf M e)⁻¹ a (e.symm ⟨i', hi'⟩) := by
      rw [← Finset.sum_coe_sort C (fun c => M i c * paddedInvR M e c i')]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [paddedInvR, hi', squareOf]
    rw [h1]
    have := congrFun (congrFun hS (e.symm ⟨i, hi⟩)) (e.symm ⟨i', hi'⟩)
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    refine this.trans ?_
    simp [Subtype.ext_iff]

end PaddedInverse

variable {K : Type*} [Field K] {p : ℕ}

/-- The series of `𝒜 = K⟦X⟧` with the given phases. -/
noncomputable def ofPhases (p : ℕ) (v : Fin p → K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun d => if h : 0 < p then coeff (d / p) (v ⟨d % p, Nat.mod_lt _ h⟩) else 0

theorem phase_ofPhases (v : Fin p → K⟦X⟧) (i : Fin p) : phase p (ofPhases p v) i = v i := by
  ext n
  have hp : 0 < p := by have := i.2; omega
  rw [coeff_phase]
  simp only [ofPhases, coeff_mk, hp, ↓reduceDIte]
  have h1 : (n * p + (i : ℕ)) / p = n := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt i.2, zero_add]
  have h2 : (n * p + (i : ℕ)) % p = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  simp only [h1, h2]

/-- The phases as a vector over `K⟦t⟧`. -/
noncomputable def phaseVec (p : ℕ) (u : K⟦X⟧) : Fin p → K⟦X⟧ := fun i => phase p u i

/-- The unit `u = 1 - L 𝓗` of the cyclic strip. -/
noncomputable def cycU (L : Matrix (Fin p) (Fin p) K⟦X⟧) (H : K⟦X⟧) : K⟦X⟧ :=
  1 - ofPhases p (L *ᵥ phaseVec p H)

/-- **The cyclic strip projection** `P = M_{1/u} L M_v`, `v = 𝓗 u`. -/
noncomputable def cycProj (L : Matrix (Fin p) (Fin p) K⟦X⟧) (H U : K⟦X⟧) :
    Matrix (Fin p) (Fin p) K⟦X⟧ :=
  phaseMat p U⁻¹ * L * phaseMat p (H * U)

/-- **`P² = P`** for the cyclic strip projection of a padded inverse. -/
theorem cycProj_idem {L : Matrix (Fin p) (Fin p) K⟦X⟧} {C I : Finset (Fin p)} {H U : K⟦X⟧}
    (hL : IsPaddedInverse (phaseMat p H) L C I) (hU : constantCoeff U ≠ 0) :
    cycProj L H U * cycProj L H U = cycProj L H U := by
  unfold cycProj
  have h1 : phaseMat p (H * U) * phaseMat p U⁻¹ = phaseMat p H := by
    rw [← phaseMat_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hU, mul_one]
  calc phaseMat p U⁻¹ * L * phaseMat p (H * U) * (phaseMat p U⁻¹ * L * phaseMat p (H * U))
      = phaseMat p U⁻¹ * L * (phaseMat p (H * U) * phaseMat p U⁻¹) * L * phaseMat p (H * U) := by
        simp only [Matrix.mul_assoc]
    _ = phaseMat p U⁻¹ * (L * phaseMat p H * L) * phaseMat p (H * U) := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = phaseMat p U⁻¹ * L * phaseMat p (H * U) := by rw [hL.mul_mul_self]

/-- Multiplication by `t = z^p` shifts phases: `phase (z^p u) = t · phase u`. -/
theorem phase_X_pow_mul (u : K⟦X⟧) {i : ℕ} (hi : i < p) :
    phase p (X ^ p * u) i = X * phase p u i := by
  ext j
  rw [coeff_phase, coeff_X_pow_mul']
  cases j with
  | zero => simp [Nat.not_le.mpr hi]
  | succ j =>
    rw [coeff_succ_X_mul, coeff_phase]
    have hp : p ≤ (j + 1) * p + i := by nlinarith
    have e : (j + 1) * p + i - p = j * p + i := by
      rw [Nat.succ_mul]; omega
    simp only [hp, ↓reduceIte, e]

/-- The phase zero of a constant. -/
theorem phase_C_zero (hp : 0 < p) (c : K) : phase p (C c) 0 = C c := by
  ext j
  rw [coeff_phase, coeff_C, coeff_C]
  by_cases hj : j = 0
  · subst hj; simp
  · have : j * p + 0 ≠ 0 := by
      have : 0 < j * p := Nat.mul_pos (Nat.pos_of_ne_zero hj) hp
      omega
    simp [hj, hp.ne']

/-- **The defect vanishes on every positive input.**  Let `D` be a `K⟦t⟧`-linear map on the phases
which sends each `z^k`, `k ≥ 1`, to a constant `c_k` (a scalar at physical degree zero).  Then every
`c_k = 0`: the `t`-linearity gives `D z^{k+p} = t D z^k`, whose phase zero has no constant term
and whose `t`-coefficient is `c_k`.  This is the recovery of the scalar at output zero in
`lem:period-sum`. -/
theorem defect_const_eq_zero (hp : 0 < p) (D : Matrix (Fin p) (Fin p) K⟦X⟧) (c : ℕ → K)
    (h : ∀ k, 1 ≤ k → D *ᵥ phaseVec p (X ^ k : K⟦X⟧) = phaseVec p (C (c k))) :
    ∀ k, 1 ≤ k → c k = 0 := by
  intro k hk
  have h1 := h k hk
  have h2 := h (k + p) (by omega)
  have hshift : phaseVec p (X ^ (k + p) : K⟦X⟧) = (X : K⟦X⟧) • phaseVec p (X ^ k : K⟦X⟧) := by
    funext i
    simp only [phaseVec, Pi.smul_apply, smul_eq_mul]
    rw [show (X ^ (k + p) : K⟦X⟧) = X ^ p * X ^ k by ring, phase_X_pow_mul _ i.2]
  rw [hshift, Matrix.mulVec_smul, h1] at h2
  have h3 := congrFun h2 ⟨0, hp⟩
  simp only [phaseVec, Pi.smul_apply, smul_eq_mul] at h3
  rw [phase_C_zero hp, phase_C_zero hp] at h3
  have h4 : coeff (0 + 1) (X * C (c k)) = coeff (0 + 1) (C (c (k + p))) :=
    congrArg (coeff (0 + 1)) h3
  rw [coeff_succ_X_mul] at h4
  simpa [coeff_C] using h4

end SkewRestorationClock.Domino
