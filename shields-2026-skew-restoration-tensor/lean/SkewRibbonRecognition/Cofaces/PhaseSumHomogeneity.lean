-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/PhaseSumHomogeneity.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/PhaseSumHomogeneity.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/PhaseSumHomogeneity.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryNormalizer
import SkewRibbonRecognition.Cofaces.OrdinaryF1Value
import SkewRibbonRecognition.Cofaces.LetterTransfer

/-!
# A rational proportionality of coframe coordinates forces equal weights

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair` (`ε = 0`): the scaling
`h_m ↦ 2^m h_m` is a ring endomorphism of `Λ`, and under it the left coframe of a profile at the
row `x` is multiplied by `2^{ξ_0 - x}` and the right coframe at the column `y` by `2^y`.  Hence a
relation `q · cf_x = c · g_y` with nonzero rational `q`, `c` and `g_y ≠ 0` forces `ξ_0 - x = y`.

* `cofaceGK_map`, `cofaceGK_scale`, `cfK_scale`, `gfullK_scale`.
* `weights_eq_of_proportional`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

section Gen

variable {F : Type*} [Field F] {n : ℕ}

theorem inv_mulVec_field_map {F' : Type*} [Field F'] (f : F →+* F')
    (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (j : Fin n) :
    f ((A⁻¹ *ᵥ b) j) = ((A.map f)⁻¹ *ᵥ fun i => f (b i)) j := by
  rw [Matrix.inv_def, Matrix.inv_def, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, Ring.inverse_eq_inv', Ring.inverse_eq_inv',
    map_mul, map_inv₀]
  rw [← det_map_eq f A, adjugate_map_eq f A]
  congr 1
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

theorem cofaceGK_map {F' : Type*} [Field F'] (f : F →+* F') (hk : ℤ → F)
    (Q : Profile n) (j : Fin n) :
    f (cofaceGK hk Q j) = cofaceGK (fun m => f (hk m)) Q j := by
  unfold cofaceGK
  have hmap : jtK (fun m => f (hk m)) (properRows Q) (properCols Q) =
      (jtK hk (properRows Q) (properCols Q)).map f := by
    ext a b
    simp [jtK]
  rw [hmap, map_neg, inv_mulVec_field_map]

theorem cofaceGK_scale (c : F) (hc : c ≠ 0) (hk : ℤ → F) (Q : Profile n)
    (hdet : (jtK hk (properRows Q) (properCols Q)).det ≠ 0)
    (hdet' : (jtK (fun m : ℤ => c ^ m * hk m) (properRows Q) (properCols Q)).det ≠ 0)
    (j : Fin n) :
    cofaceGK (fun m : ℤ => c ^ m * hk m) Q j = c ^ (properCols Q j) * cofaceGK hk Q j := by
  classical
  set T := jtK hk (properRows Q) (properCols Q) with hT
  set T' := jtK (fun m : ℤ => c ^ m * hk m) (properRows Q) (properCols Q) with hT'
  have hu : IsUnit T.det := isUnit_iff_ne_zero.mpr hdet
  have hu' : IsUnit T'.det := isUnit_iff_ne_zero.mpr hdet'
  set y : Fin n → F := T⁻¹ *ᵥ (fun i => hk (properRows Q i)) with hy
  have hTy : T *ᵥ y = fun i => hk (properRows Q i) := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hsol : T' *ᵥ (fun j => c ^ (properCols Q j) * y j) =
      fun i => c ^ (properRows Q i) * hk (properRows Q i) := by
    funext i
    have h1 := congrFun hTy i
    simp only [Matrix.mulVec, dotProduct] at h1 ⊢
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hT', hT, jtK, Matrix.of_apply]
    rw [zpow_sub₀ hc]
    field_simp
  have hyy : (fun j => c ^ (properCols Q j) * y j) =
      T'⁻¹ *ᵥ fun i => c ^ (properRows Q i) * hk (properRows Q i) := by
    rw [← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu', Matrix.one_mulVec]
  unfold cofaceGK
  have := congrFun hyy j
  rw [← this]
  simp only [hy]
  ring

end Gen

section Lam

/-- The scaling `h_m ↦ 2^m h_m` of `Λ`. -/
noncomputable def lamScale : Lambda →+* Lambda :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : ℚ →+* Lambda)
    (fun n : ℕ+ => MvPolynomial.C ((2 : ℚ) ^ (n : ℕ)) * MvPolynomial.X n)

noncomputable def lamScaleInv : Lambda →+* Lambda :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : ℚ →+* Lambda)
    (fun n : ℕ+ => MvPolynomial.C (((2 : ℚ)⁻¹) ^ (n : ℕ)) * MvPolynomial.X n)

theorem lamScale_injective : Function.Injective lamScale := by
  have h : lamScaleInv.comp lamScale = RingHom.id Lambda := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [lamScale, lamScaleInv]
    · intro n
      simp [lamScale, lamScaleInv, ← mul_assoc]
      rw [← map_pow, ← map_mul]
      simp
  exact fun x y hxy => by
    have := congrArg lamScaleInv hxy
    simpa [← RingHom.comp_apply, h] using this

theorem lamScale_hh (m : ℤ) :
    lamScale (hh m) = MvPolynomial.C ((2 : ℚ) ^ m.toNat) * hh m := by
  by_cases hm : m < 0
  · simp [hh, hm]
  · by_cases h0 : m.toNat = 0
    · simp [hh, hm, hPos, h0]
    · have hpos : 0 < m.toNat := by omega
      simp only [hh, hm, if_false, hPos, dif_pos hpos]
      simp only [lamScale]
      first | exact MvPolynomial.bind₁_X_right _ _ | simp

noncomputable def lamScaleF : FractionRing Lambda →+* FractionRing Lambda :=
  IsFractionRing.lift (g := (algebraMap Lambda (FractionRing Lambda)).comp lamScale)
    ((IsFractionRing.injective Lambda (FractionRing Lambda)).comp lamScale_injective)

theorem lamScaleF_hΛ (m : ℤ) : lamScaleF (hΛ m) = (2 : FractionRing Lambda) ^ m * hΛ m := by
  by_cases hm : m < 0
  · rw [hΛ_of_neg hm, map_zero, mul_zero]
  · have : lamScaleF (hΛ m) = algebraMap Lambda (FractionRing Lambda) (lamScale (hh m)) := by
      unfold hΛ lamScaleF
      rw [IsFractionRing.lift_algebraMap]; rfl
    rw [this, lamScale_hh]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm)
    rw [Int.toNat_natCast, map_mul, zpow_natCast]
    have h2 : algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C ((2 : ℚ) ^ k)) =
        (2 : FractionRing Lambda) ^ k := by
      rw [map_pow, show (MvPolynomial.C (2 : ℚ) : Lambda) = 2 from map_ofNat _ 2, map_pow, map_ofNat]
    rw [h2]; rfl

end Lam

section Weights

variable {n : ℕ}

theorem lamScaleF_ratCast (q : ℚ) : lamScaleF (q : FractionRing Lambda) = q := map_ratCast _ q

theorem det_scaled_ne_zero {k : ℕ} (ρ κ : Fin k → ℤ) (h : (jtK hΛ ρ κ).det ≠ 0) :
    (jtK (fun m : ℤ => (2 : FractionRing Lambda) ^ m * hΛ m) ρ κ).det ≠ 0 := by
  have : jtK (fun m : ℤ => (2 : FractionRing Lambda) ^ m * hΛ m) ρ κ =
      lamScaleF.mapMatrix (jtK hΛ ρ κ) := by
    ext i j; simp [jtK, lamScaleF_hΛ]
  rw [this, ← RingHom.map_det]
  exact (map_ne_zero lamScaleF).mpr h

theorem cofaceGK_hΛ_scale (Q : Profile n)
    (hdet : (jtK hΛ (properRows Q) (properCols Q)).det ≠ 0) (j : Fin n) :
    lamScaleF (cofaceGK hΛ Q j) = (2 : FractionRing Lambda) ^ (properCols Q j) * cofaceGK hΛ Q j := by
  rw [cofaceGK_map lamScaleF hΛ Q j]
  have : (fun m => lamScaleF (hΛ m)) = fun m : ℤ => (2 : FractionRing Lambda) ^ m * hΛ m :=
    funext lamScaleF_hΛ
  rw [this]
  exact cofaceGK_scale 2 (by simpa using (Rat.cast_ne_zero (α := FractionRing Lambda)).mpr (by norm_num : (2 : ℚ) ≠ 0)) hΛ Q hdet
    (det_scaled_ne_zero _ _ hdet) j

theorem cfK_scale (P : Profile n)
    (hdetR : (jtK hΛ (properRows P.rotate) (properCols P.rotate)).det ≠ 0) (x : ℤ) :
    lamScaleF (cfK hΛ P x) = (2 : FractionRing Lambda) ^ (P.xi 0 - x) * cfK hΛ P x := by
  by_cases h0 : x = P.xi 0
  · subst h0; rw [cfK_xi_zero]; simp
  by_cases hx : ∃ j : Fin n, P.xi j.succ = x
  · obtain ⟨j, rfl⟩ := hx
    rw [cfK_xi_succ, cofaceGK_hΛ_scale _ hdetR]
    have : properCols P.rotate j.rev = P.xi 0 - P.xi j.succ := by
      simp [properCols, Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev]
    rw [this]
  · have : cfK hΛ P x = 0 := by
      unfold cfK; rw [if_neg h0, dif_neg hx]
    rw [this]; simp

theorem gfullK_scale (P : Profile n)
    (hdet : (jtK hΛ (properRows P) (properCols P)).det ≠ 0) (y : ℤ) :
    lamScaleF (gfullK hΛ P y) = (2 : FractionRing Lambda) ^ y * gfullK hΛ P y := by
  by_cases h0 : y = 0
  · subst h0; rw [gfullK_zero]; simp
  by_cases hx : ∃ j : Fin n, P.zeta j.castSucc = y
  · obtain ⟨j, rfl⟩ := hx
    rw [gfullK_castSucc, cofaceGK_hΛ_scale _ hdet]
    rfl
  · have : gfullK hΛ P y = 0 := by
      apply gfullK_eq_zero
      intro i hi
      by_cases hl : i = Fin.last n
      · subst hl; rw [Profile.zeta_last] at hi; exact h0 hi.symm
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hl
        exact hx ⟨j, hi⟩
    rw [this]; simp

/-- **A rational proportionality of a left and a right coframe coordinate forces equal weights.** -/
theorem weights_eq_of_proportional (P : Profile n)
    (hdetP : (jtK hΛ (properRows P) (properCols P)).det ≠ 0)
    (hdetR : (jtK hΛ (properRows P.rotate) (properCols P.rotate)).det ≠ 0) (x y : ℤ) (q c : ℚ)
    (hc : c ≠ 0)
    (hrel : (q : FractionRing Lambda) * cfK hΛ P x = (c : FractionRing Lambda) * gfullK hΛ P y)
    (hG : gfullK hΛ P y ≠ 0) : P.xi 0 - x = y := by
  have h1 := congrArg lamScaleF hrel
  rw [map_mul, map_mul, lamScaleF_ratCast, lamScaleF_ratCast, cfK_scale P hdetR,
    gfullK_scale P hdetP] at h1
  have h2 : (2 : FractionRing Lambda) ^ (P.xi 0 - x) = (2 : FractionRing Lambda) ^ y := by
    have hcG : (c : FractionRing Lambda) * gfullK hΛ P y ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hc) hG
    have : (2 : FractionRing Lambda) ^ (P.xi 0 - x) * ((c : FractionRing Lambda) * gfullK hΛ P y) =
        (2 : FractionRing Lambda) ^ y * ((c : FractionRing Lambda) * gfullK hΛ P y) := by
      linear_combination h1 - (2 : FractionRing Lambda) ^ (P.xi 0 - x) * hrel
    exact mul_right_cancel₀ hcG this
  have h3 : (2 : ℚ) ^ (P.xi 0 - x) = (2 : ℚ) ^ y := by
    have : (((2 : ℚ) ^ (P.xi 0 - x) : ℚ) : FractionRing Lambda) =
        (((2 : ℚ) ^ y : ℚ) : FractionRing Lambda) := by
      push_cast; exact h2
    exact_mod_cast this
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) h3

end Weights

end SkewRibbonRecognition
