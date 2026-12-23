/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadingNormalized.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.LeadingDomino

/-!
# The normalization by the right multiplication by `M_{1/W}`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The two leading levels»): "Multiply `P, Q, Q', P'` on the right by the same
`M_{1/W}` ... denote the resulting matrices by `C, C̃, C̃', C'`, and write `Z = C - C̃`,
`B_0 = C - C̃'`.  The Fourier columns are divided by units, so the colors and orders do not change.
Substituting `x/W, y/W` in `eq:mixed` gives the same identity for `Z, B_0`, and the weights in
`eq:skew` become `ζ^{-iw}`."

`tSeries_mul_phaseMat`: the transform of `M · M_V` has columns multiplied by `V(s ζ^j)`.  For
`V = W⁻¹` these are units of order `0` with constant term `W(0)⁻¹`.  `leadBase_normalize`: if
`D`, `B`
satisfy `LeadBase` with the weights `λ_i = ζ^{-iw} W(s ζ^i)`, then `D M_{1/W}`, `B M_{1/W}` satisfy
it with the unit weights `ζ^{-iw}`.  `levelSupport_normalize`: the leading level of `D M_{1/W}` is
that
of `D` times the constant `W(0)⁻¹`, hence has the same support.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p : ℕ} {ζ : K'}

/-- **Right multiplication by `M_V` multiplies the columns of the transform by `V(s ζ^j)`.** -/
theorem tSeries_mul_phaseMat (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)
    (M : Matrix (Fin p) (Fin p) K⟦X⟧) (V : K⟦X⟧) (i j : Fin p) :
    tSeries p ζ (M * phaseMat p V) i j = tSeries p ζ M i j * evalAt K' ζ j V := by
  have hζL := isPrimitiveRoot_C (K' := K') hζ
  rw [← transformE_map_apply hp (ζ := ζ) (M * phaseMat p V), ← transformE_map_apply hp (ζ := ζ) M,
    Matrix.map_mul, transformE_mul hζL hp (natCast_laurent_ne_zero hpK) (sL_ne_zero (K' := K')),
    transformE_phaseMat hp hζ hpK, Matrix.mul_diagonal]

theorem coeff_zero_evalAt (ζ : K') (i : ℕ) (V : K⟦X⟧) :
    (evalAt K' ζ i V).coeff 0 = algebraMap K K' (constantCoeff V) := by
  rw [coeff_evalAt]
  simp [coeff_zero_eq_constantCoeff_apply]

/-- **The columns divided by units: `LeadBase` for `D M_{1/W}`, `B M_{1/W}` with weights
`ζ^{-iw}`.** -/
theorem leadBase_normalize (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)
    (w : ℕ) {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) {D B : Matrix (Fin p) (Fin p) K⟦X⟧}
    (hb : LeadBase ζ D B (fun i : Fin p => lam K' ζ w W i)) :
    LeadBase ζ (D * phaseMat p W⁻¹) (B * phaseMat p W⁻¹)
      (fun i : Fin p => (HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) : LaurentSeries K')) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  set u : Fin p → LaurentSeries K' := fun j => evalAt K' ζ j W⁻¹ with hu
  have hue : ∀ j : Fin p, u j * evalAt K' ζ j W = 1 := fun j => by
    rw [hu]; simp only
    rw [← map_mul, PowerSeries.inv_mul_cancel _ hW, map_one]
  have huo : ∀ j : Fin p, OrdGe 0 (u j) := fun j => ordGe_evalAt ζ j W⁻¹
  have tD : ∀ i j : Fin p, tSeries p ζ (D * phaseMat p W⁻¹) i j = tSeries p ζ D i j * u j :=
    fun i j => tSeries_mul_phaseMat hp hζ hpK D W⁻¹ i j
  have tB : ∀ i j : Fin p, tSeries p ζ (B * phaseMat p W⁻¹) i j = tSeries p ζ B i j * u j :=
    fun i j => tSeries_mul_phaseMat hp hζ hpK B W⁻¹ i j
  have hCo : ∀ c : K', OrdGe 0 (HahnSeries.C c : LaurentSeries K') := fun c => ordGe_C c
  refine
    { lam_ord := fun i => hCo _
      lam_ne := fun i => ?_
      skewD := fun i j => ?_
      skewB := fun i j => ?_
      diagD := fun j => ?_
      diagB := fun j => ?_
      disj := fun i j => ?_
      col := fun i j k => ?_ }
  · simp [HahnSeries.C_apply, pow_ne_zero _ hζ0]
  · rw [tD, tD]
    have h := hb.skewD i j
    have e : HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) * (tSeries p ζ D i j * u j) +
        HahnSeries.C ((ζ ^ ((j : ℕ) * w))⁻¹) * (tSeries p ζ D j i * u i) =
        (u i * u j) * (lam K' ζ w W i * tSeries p ζ D i j +
          lam K' ζ w W j * tSeries p ζ D j i) := by
      unfold lam
      linear_combination
        (-(HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) * tSeries p ζ D i j * u j)) * hue i -
        (HahnSeries.C ((ζ ^ ((j : ℕ) * w))⁻¹) * tSeries p ζ D j i * u i) * hue j
    rw [e]
    have := ((huo i).mul (huo j)).mul h
    exact this.mono (by omega)
  · rw [tB, tB]
    have h := hb.skewB i j
    have e : HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) * (tSeries p ζ B i j * u j) +
        HahnSeries.C ((ζ ^ ((j : ℕ) * w))⁻¹) * (tSeries p ζ B j i * u i) =
        (u i * u j) * (lam K' ζ w W i * tSeries p ζ B i j +
          lam K' ζ w W j * tSeries p ζ B j i) := by
      unfold lam
      linear_combination
        (-(HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) * tSeries p ζ B i j * u j)) * hue i -
        (HahnSeries.C ((ζ ^ ((j : ℕ) * w))⁻¹) * tSeries p ζ B j i * u i) * hue j
    rw [e]
    have := ((huo i).mul (huo j)).mul h
    exact this.mono (by omega)
  · rw [tD]
    have := (hb.diagD j).mul (huo j)
    exact this.mono (by omega)
  · rw [tB]
    have := (hb.diagB j).mul (huo j)
    exact this.mono (by omega)
  · rw [tD, tB]
    have e : tSeries p ζ D i j * u j * (tSeries p ζ B i j * u j) =
        (tSeries p ζ D i j * tSeries p ζ B i j) * (u j * u j) := by ring
    rw [e]
    have := (hb.disj i j).mul ((huo j).mul (huo j))
    exact this.mono (by omega)
  · simp only [tD, tB]
    have e : tSeries p ζ D i j * u j * (tSeries p ζ B i k * u k) +
        tSeries p ζ D i k * u k * (tSeries p ζ B i j * u j) -
        (tSeries p ζ D i j * u j * (tSeries p ζ B j k * u k) +
          tSeries p ζ D i k * u k * (tSeries p ζ B k j * u j) +
          tSeries p ζ B i j * u j * (tSeries p ζ D j k * u k) +
          tSeries p ζ B i k * u k * (tSeries p ζ D k j * u j)) =
        (u j * u k) * (tSeries p ζ D i j * tSeries p ζ B i k +
          tSeries p ζ D i k * tSeries p ζ B i j -
          (tSeries p ζ D i j * tSeries p ζ B j k + tSeries p ζ D i k * tSeries p ζ B k j +
            tSeries p ζ B i j * tSeries p ζ D j k + tSeries p ζ B i k * tSeries p ζ D k j)) := by
      ring
    rw [e]
    have := ((huo j).mul (huo k)).mul (hb.col i j k)
    exact this.mono (by omega)

/-- **`eq:mixed` for `Z`, `B₀`.**  Right multiplication by `M_V` substitutes `V x`, `V y` in the
mixed defect. -/
theorem mixErrA_normalize (hp : 0 < p) (D B : Matrix (Fin p) (Fin p) K⟦X⟧) (V x y : K⟦X⟧) :
    mixErrA (D * phaseMat p V) (B * phaseMat p V) x y = mixErrA D B (V * x) (V * y) := by
  unfold mixErrA
  simp only [cycApply_mulMat, cycApply_phaseMat hp]
  simp only [mul_add, ← mul_assoc]

section Levels

variable [NeZero p] (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)

include hζ hpK

/-- The levels above `h` of a matrix whose entries are `O(s^{-h})` vanish. -/
theorem levelPoly_eq_zero_of_ordGe (M : Matrix (Fin p) (Fin p) K⟦X⟧) {h : ℕ}
    (hM : ∀ i j : Fin p, OrdGe (-(h : ℤ)) (tSeries p ζ M i j)) {a : ℕ} (ha : h < a) (hap : a < p) :
    levelPoly (constMat M) p a = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := levelSupport_nonempty hζ M hap hne
  have h1 := (leadCoeff_ne_iff hζ hpK M a x 0).mpr (by simpa using hx)
  apply h1
  exact hM (toFin x) (toFin 0) _ (by omega)

/-- **The leading level of `D M_V` is that of `D` times the constant `V(0)`.** -/
theorem leadCoeff_normalize (hp : 0 < p) (M : Matrix (Fin p) (Fin p) K⟦X⟧) (V : K⟦X⟧) {h : ℕ}
    (hM : ∀ i j : Fin p, OrdGe (-(h : ℤ)) (tSeries p ζ M i j)) (x y : ZMod p) :
    leadCoeff ζ (M * phaseMat p V) h x y =
      algebraMap K K' (constantCoeff V) * leadCoeff ζ M h x y := by
  unfold leadCoeff
  have e := tSeries_mul_phaseMat hp hζ hpK M V (toFin x) (toFin y)
  have e2 := coeff_mul_lead (hM (toFin x) (toFin y)) (ordGe_evalAt ζ (toFin y).val V)
  rw [add_zero, coeff_zero_evalAt] at e2
  change (tSeries p ζ (M * phaseMat p V) (toFin x).val (toFin y).val).coeff (-(h : ℤ)) =
    algebraMap K K' (constantCoeff V) * (tSeries p ζ M (toFin x).val (toFin y).val).coeff (-(h : ℤ))
  rw [e, e2, mul_comm]

/-- **The colors do not change.** -/
theorem levelSupport_normalize (hp : 0 < p) (M : Matrix (Fin p) (Fin p) K⟦X⟧) {V : K⟦X⟧}
    (hV : constantCoeff V ≠ 0) {h : ℕ}
    (hM : ∀ i j : Fin p, OrdGe (-(h : ℤ)) (tSeries p ζ M i j)) :
    levelSupport ζ (constMat (M * phaseMat p V)) p h = levelSupport ζ (constMat M) p h := by
  ext x
  have hc : algebraMap K K' (constantCoeff V) ≠ 0 := (map_ne_zero _).mpr hV
  have hpL : (p : K') ≠ 0 := hpK
  have h1 := leadCoeff_ne_iff hζ hpL (M * phaseMat p V) h x 0
  have h2 := leadCoeff_ne_iff hζ hpL M h x 0
  rw [sub_zero] at h1 h2
  rw [← h1, ← h2, leadCoeff_normalize hζ hpK hp M V hM]
  simp [hc]

/-- The reach bound is preserved by the right multiplication. -/
theorem reach_normalize (hp : 0 < p) (M : Matrix (Fin p) (Fin p) K⟦X⟧) (V : K⟦X⟧) {h : ℕ}
    (hM : ∀ a, h < a → a < p → levelPoly (constMat M) p a = 0) {a : ℕ} (ha : h < a) (hap : a < p) :
    levelPoly (constMat (M * phaseMat p V)) p a = 0 := by
  refine levelPoly_eq_zero_of_ordGe hζ hpK (M * phaseMat p V) (h := h) (fun i j => ?_) ha hap
  rw [tSeries_mul_phaseMat hp hζ hpK]
  have := (ordGe_of_reach hζ M hM i j).mul (ordGe_evalAt ζ (j : ℕ) V)
  exact this.mono (by omega)

end Levels

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

universe u

/-- **`lem:leading` setting, normalized.**  The matrices `Z = (P₁ - P₃) M_{1/W}`,
`B₀ = (P₁ - P₄) M_{1/W}` of the paper satisfy `LeadBase` with the unit weights `ζ^{-iw}`. -/
theorem leadBase_domino_normalized {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur) :
    ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 → (2 : K') ≠ 0 →
        LeadBase ζ ((cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) *
            phaseMat p (jtSeries * (S₁.û * S₂.û))⁻¹)
          ((cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) *
            phaseMat p (jtSeries * (S₁.û * S₂.û))⁻¹)
          (fun i : Fin p => (HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) : LaurentSeries K')) := by
  obtain ⟨S₁, S₂, S₃, S₄, hbase⟩ := leadBase_domino hF hH hp hw hNF hNH hVF hVH hcF hcH hS
  refine ⟨S₁, S₂, S₃, S₄, fun K' _ _ ζ hζ hpK h2 => ?_⟩
  have hHc : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
  have hW1 : constantCoeff (jtSeries * (S₁.û * S₂.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hHc (mul_ne_zero (S₁.û_const_ne (by omega)) (S₂.û_const_ne (by omega)))
  exact leadBase_normalize (by omega) hζ hpK w hW1 (hbase K' ζ hζ hpK h2)

end SkewRestorationClock.Domino
