/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/TildeGeneric.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.MixedChain
import SkewRestorationClock.Domino.ProjComplement
import SkewRestorationClock.Domino.HeatInversion

/-!
# `Ã = 1 - ι(A)` over the field of fractions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "the image and kernel descriptions give `Ã = 1 - SAS`", before
specialization of the heat.

For a `MixedContrast` whose strips satisfy the signal inversion `ũ = c ι(𝓗 u)` through degree
`p - 1`, the two `t = 0` projections satisfy `Ã + ι(A) = 1` entrywise over `LambdaField`, where
`ι = invertHeatField`.  The selected lists are complementary
(`selection_complement`), so the image of `Ã` is the kernel of `ι(A)` and the kernel of `Ã` is the
image of `ι(A)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {p : ℕ}

/-- The lower triangular Toeplitz matrix of a series, truncated to size `p`. -/
noncomputable def toep {K : Type*} [Field K] (p : ℕ) (g : K⟦X⟧) : Matrix (Fin p) (Fin p) K :=
  constM (phaseMat p g)

theorem toep_mul {K : Type*} [Field K] (g h : K⟦X⟧) : toep p (g * h) = toep p g * toep p h := by
  unfold toep; rw [phaseMat_mul, constM_mul]

theorem toep_one {K : Type*} [Field K] : toep p (1 : K⟦X⟧) = 1 := by
  unfold toep; rw [phaseMat_one]
  exact Matrix.map_one _ (by simp) (by simp)

theorem toep_C {K : Type*} [Field K] (c : K) :
    toep p (C c) = c • (1 : Matrix (Fin p) (Fin p) K) := by
  ext j i
  rw [toep, constM_phaseMat, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i ≤ j
  · rw [if_pos (Fin.le_def.mp h), coeff_C]
    by_cases hij : j = i
    · subst hij; simp
    · have : (j : ℕ) - i ≠ 0 := by
        have := Fin.val_ne_of_ne hij; have := Fin.le_def.mp h; omega
      simp [this, hij]
  · rw [if_neg (fun h' => h (Fin.le_def.mpr h'))]
    have : j ≠ i := fun e => h (e ▸ le_rfl)
    simp [this]

theorem toep_congr {K : Type*} [Field K] {g g' : K⟦X⟧} (h : ∀ n, n < p → coeff n g = coeff n g') :
    toep p g = toep p g' := by
  ext j i
  rw [toep, toep, constM_phaseMat, constM_phaseMat]
  split_ifs with hij
  · exact h _ (by have := j.2; omega)
  · rfl

theorem toep_map {K K' : Type*} [Field K] [Field K'] (f : K →+* K') (g : K⟦X⟧) :
    (toep p g).map f = toep p (PowerSeries.map f g) := by
  ext j i
  simp only [toep, constM_phaseMat, Matrix.map_apply]
  split_ifs
  · exact coeff_map _ _ _
  · exact map_zero f

theorem IsPaddedInverse.map {K K' : Type*} [Field K] [Field K'] (f : K →+* K')
    {M L : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)} (h : IsPaddedInverse M L C I) :
    IsPaddedInverse (M.map f) (L.map f) C I := by
  refine ⟨fun c hc i => ?_, fun c i hi => ?_, fun c hc c' hc' => ?_, fun i hi i' hi' => ?_⟩
  · simp [h.row_eq_zero c hc i]
  · simp [h.col_eq_zero c i hi]
  · have := congrArg f (h.left c hc c' hc')
    simpa [map_sum, apply_ite] using this
  · have := congrArg f (h.right i hi i' hi')
    simpa [map_sum, apply_ite] using this

theorem projConst_eq_toep (S : AnyStrip LambdaField p jtSeries) :
    projConst S = toep p (S.û⁻¹) * constM S.L * toep p (jtSeries * S.û) := by
  unfold projConst cycProj toep
  rw [constM_mul, constM_mul]

/-- **`Ã + ι(A) = 1`.** -/
theorem tilde_generic {r : ℕ} {PF PG : Profile (r + 1)} {χ χ' : Chart}
    {S T : AnyStrip LambdaField p jtSeries} (hC : MixedContrast PF PG χ χ' S T)
    (hSig : SignalInversionConcl S T) :
    projConst T + (projConst S).map invertHeatField = 1 := by
  have hp : 0 < p := by have := hC.p_gt; omega
  obtain ⟨c, hc, hcoef⟩ := hSig
  have hdiag : ∀ i : Fin p, (projConst S - projConst T) i i ≠ 0 := by
    intro i
    rw [hC.diag i]
    refine mul_ne_zero ?_ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have := hC.kinds_ne
    cases hS : S.isInp <;> cases hT : T.isInp <;> simp_all
  obtain ⟨hCS, hCT⟩ := selection_complement hp S T hC.hS hC.hT hC.lower hdiag
  have hCm : ∀ x, x ∈ neutralC (cellProfile χ'.parent).2 p ↔
      x ∉ neutralI (cellProfile χ.parent).2 p := fun x => by
    simpa using Set.ext_iff.mp hCT x
  have hIm : ∀ x, x ∈ neutralI (cellProfile χ'.parent).2 p ↔
      x ∉ neutralC (cellProfile χ.parent).2 p := fun x => by
    have := Set.ext_iff.mp hCS x
    simp only [Finset.mem_coe, Set.mem_compl_iff] at this
    rw [this, not_not]
  have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    simp [constantCoeff_jtSeries]
  have hu := S.û_const_ne hp
  have hu' := T.û_const_ne hp
  set w : PowerSeries LambdaField := PowerSeries.map invertHeatField (jtSeries * S.û) with hw
  have hwe : jtSeries * w = PowerSeries.map invertHeatField S.û := by
    rw [hw, map_mul, map_jtSeries, ← mul_assoc, PowerSeries.mul_inv_cancel _ hH, one_mul]
  have hiu : constantCoeff (PowerSeries.map invertHeatField S.û) ≠ 0 := by
    have h0 : constantCoeff (PowerSeries.map invertHeatField S.û) =
        invertHeatField (constantCoeff S.û) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    rw [h0]; exact fun h => hu ((map_eq_zero_iff invertHeatField invertHeatField.injective).mp h)
  have hg1 : PowerSeries.map invertHeatField (S.û⁻¹) * PowerSeries.map invertHeatField S.û = 1 := by
    rw [← map_mul, PowerSeries.inv_mul_cancel _ hu, map_one]
  have hũ : toep p T.û = c • toep p w := by
    have : toep p T.û = toep p (C c * w) := toep_congr fun n hn => by
      rw [coeff_C_mul, hcoef n hn, hw, coeff_map]
    rw [this, toep_mul, toep_C, Matrix.smul_mul, Matrix.one_mul]
  have e1 : toep p (jtSeries * T.û) * toep p (PowerSeries.map invertHeatField (S.û⁻¹)) =
      c • (1 : Matrix (Fin p) (Fin p) LambdaField) := by
    rw [toep_mul, hũ, Matrix.mul_smul, Matrix.smul_mul, ← toep_mul, hwe, ← toep_mul,
      mul_comm (PowerSeries.map invertHeatField S.û), hg1, toep_one]
  have e2 : toep p (T.û⁻¹) * toep p w = c⁻¹ • (1 : Matrix (Fin p) (Fin p) LambdaField) := by
    have h1 : toep p (T.û⁻¹) * toep p T.û = 1 := by
      rw [← toep_mul, PowerSeries.inv_mul_cancel _ hu', toep_one]
    rw [hũ, Matrix.mul_smul] at h1
    calc toep p (T.û⁻¹) * toep p w
        = c⁻¹ • (c • (toep p (T.û⁻¹) * toep p w)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • (1 : Matrix (Fin p) (Fin p) LambdaField) := by rw [h1]
  have hmapS : (projConst S).map invertHeatField =
      toep p (PowerSeries.map invertHeatField (S.û⁻¹)) * (constM S.L).map invertHeatField *
        toep p w := by
    rw [projConst_eq_toep, Matrix.map_mul, Matrix.map_mul, toep_map, toep_map, hw]
  have hX := projConst_idem hp T hC.hT
  have hY := projConst_idem hp S hC.hS
  have hY' : ((projConst S).map invertHeatField) * ((projConst S).map invertHeatField) =
      (projConst S).map invertHeatField := by rw [← Matrix.map_mul, hY]
  have h1 := IsPaddedInverse.map invertHeatField
    (SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hS)
  have h2 := SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hT
  rw [projConst_eq_toep T] at hX ⊢
  rw [hmapS] at hY' ⊢
  exact proj_add_eq_one hc h1 h2 hCm hIm e1 e2 hX hY'

end SkewRestorationClock.Domino
