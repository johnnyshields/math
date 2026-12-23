/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderDataAssembly.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.CalibrationFinal
import SkewRestorationClock.Grid.StrictConcrete

/-!
# `BorderData` from the strip shapes of the concrete boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "The two source ends give `Γ_E` times a grid unit, the trial and
incident mate child `Γ_K` times a grid unit, by `lem:strip`.  Thus `eq:strict-product` gives a
gridded right side."

* `strip_mixed_agree`: a forward input and a turned input, each with the strip shape of the same row
  strip, multiply to `Γ_R` times a grid unit (`strip_G_agree` for two different boards);
* `gammaRatio_gridded`: `Γ_E / Γ_K` is gridded below `n` from the paired products of the maximum whole
  of the mate and its counterpart on the source (the inner step of `strict_product`);
* `borderData_of_strips`: `BorderData` from the strip shape of the trial, of the turned input of the
  incident child and of every pair of source ends, with `Γ_E / Γ_K` gridded.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Strip
  SkewRestorationClock.Compensation PowerSeries MvPolynomial

variable {p : ℕ}

/-- **A forward input and a turned input with the strip shape of one row strip.**  If `U_F` has the
shape `U_R l(z^p)` and `U_T` the shape `U_R^* l'(z^p)` below `n`, then `U_F U_T ≡ Γ_R (l' l)(z^p)`. -/
theorem strip_mixed_agree (hp : p ≠ 0) {R : Diagram} {UF UT l l' : LambdaField⟦X⟧} {n : ℕ}
    (hF : ∀ k, k < n → coeff k UF = coeff k (diagU R * gridExpand p l))
    (hT : ∀ k, k < n → coeff k UT =
      coeff k (unitU (Prof.span (cellProfile R).2) (antiT (bdL R)) jtSeries * gridExpand p l')) :
    AgreeBelow n (UF * UT) (gOf (Prof.span (cellProfile R).2) jtSeries (bdL R) *
      expand p hp (l' * l)) := by
  unfold gOf
  have h1 : AgreeBelow n UT (unitU (Prof.span (cellProfile R).2) (antiT (bdL R)) jtSeries *
      gridExpand p l') := hT
  have h2 : AgreeBelow n UF (diagU R * gridExpand p l) := hF
  have h3 := h2.mul h1
  rw [gridExpand_eq_expand hp, gridExpand_eq_expand hp] at h3
  have e : diagU R * expand p hp l *
      (unitU (Prof.span (cellProfile R).2) (antiT (bdL R)) jtSeries * expand p hp l') =
      unitU (Prof.span (cellProfile R).2) (antiT (bdL R)) jtSeries *
        unitU (Prof.span (cellProfile R).2) (bdL R) jtSeries * expand p hp (l' * l) := by
    rw [map_mul]
    unfold diagU
    ring
  rw [e] at h3
  exact h3

/-- **`Γ_E / Γ_K` is gridded below `n`.**  `BY` is the maximum whole of the mate over the row strip
`RK`, `BY'` its counterpart on the source over `RE`; their paired products agree below `n` and have
the strip shapes `Γ_K λ(z^p)`, `Γ_E λ'(z^p)`. -/
theorem gammaRatio_gridded (hp : p ≠ 0) {n : ℕ} {BY BY' RE RK : Diagram}
    {lY lY' lY2 lY2' : LambdaField⟦X⟧} (hRE : IsConnectedSkew RE) (hRK : IsConnectedSkew RK)
    (hlY : coeff 0 lY = 1) (hlY' : coeff 0 lY' = 1) (hlY2 : coeff 0 lY2 = 1)
    (hlY2' : coeff 0 lY2' = 1)
    (sY : ∀ k, k < n → coeff k (diagU BY) = coeff k (diagU RK * gridExpand p lY))
    (sY' : ∀ k, k < n → coeff k (unitU (Prof.span (cellProfile BY).2) (antiT (bdL BY)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile RK).2) (antiT (bdL RK)) jtSeries * gridExpand p lY'))
    (sZ : ∀ k, k < n → coeff k (diagU BY') = coeff k (diagU RE * gridExpand p lY2))
    (sZ' : ∀ k, k < n →
      coeff k (unitU (Prof.span (cellProfile BY').2) (antiT (bdL BY')) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile RE).2) (antiT (bdL RE)) jtSeries *
          gridExpand p lY2'))
    (hG : AgreeBelow n (pairedG BY) (pairedG BY')) :
    GriddedBelow p n (pairedG RE * (pairedG RK)⁻¹) := by
  have hY := strip_G_agree hp sY sY'
  have hZ := strip_G_agree hp sZ sZ'
  have hlam : constantCoeff (lY' * lY) ≠ 0 := by
    rw [constantCoeff_pair_coarse hlY hlY']; exact one_ne_zero
  have hΓE : constantCoeff (pairedG RE) ≠ 0 := by
    rw [constantCoeff_pairedG hRE]; exact one_ne_zero
  have hΓK : constantCoeff (pairedG RK) ≠ 0 := by
    rw [constantCoeff_pairedG hRK]; exact one_ne_zero
  have h1 := gridded_inner_ratio hp hlam hΓE hG hY hZ
  have hc : constantCoeff (pairedG RK * (pairedG RE)⁻¹) ≠ 0 := by
    rw [map_mul, PowerSeries.constantCoeff_inv]
    exact mul_ne_zero hΓK (inv_ne_zero hΓE)
  have h3 := h1.inv hp hc
  have hci : constantCoeff (pairedG RE)⁻¹ ≠ 0 := by
    rw [PowerSeries.constantCoeff_inv]
    exact inv_ne_zero hΓE
  have hii : (pairedG RE)⁻¹⁻¹ = pairedG RE := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one hci]
    exact PowerSeries.mul_inv_cancel _ hΓE
  rwa [PowerSeries.mul_inv_rev, hii] at h3

/-- **`BorderData` from the strip shapes of the concrete boards.**  `BT` is the trial over the row
strip `RK`; `RE` the row strip of the source.  The trial has the strip shape `U_{RK} l_T(z^p)`
below `n > m` with low coefficients through `m` (`trial_lowCoeffs_of_layout`); the turned input of
the incident mate child has the strip shape `U_{RK}^* l'(z^p)`; every pair of source ends has the
strip shapes `U_{RE} l_L(z^p)`, `U_{RE}^* l_R(z^p)` (the coarse inputs may depend on the pair);
`Γ_E / Γ_K` is gridded below `m + 1` (`gammaRatio_gridded`).  Then `Γ_K = Γ_{RK}` and
`Γ_E = Γ_{RE}`, `g₂ = (l' l_T)(z^p)` and `g₁ = (l_R l_L)(z^p)`. -/
theorem borderData_of_strips {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) {S : ℕ+} (hp : p ≠ 0) {m n : ℕ}
    (hmn : m + 1 ≤ n) {Rp : LambdaField⟦X⟧} {BT RK RE : Diagram} (hRK : IsConnectedSkew RK)
    (hRE : IsConnectedSkew RE)
    (hRp : Rp = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * (diagU BT)⁻¹)
    {lT lY' : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1) (hlY' : coeff 0 lY' = 1)
    (sT : ∀ k, k < n → coeff k (diagU BT) = coeff k (diagU RK * gridExpand p lT))
    (hlowT : LowCoeffs S m (diagU RK * gridExpand p lT))
    (hchild : ∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard O₂.mate 0 LY CY IY → ∀ k, k < n →
        coeff k (unitU s (antiT LY) jtSeries) =
          coeff k (unitU (Prof.span (cellProfile RK).2) (antiT (bdL RK)) jtSeries *
            gridExpand p lY'))
    (hends : ∀ UL UR : LambdaField⟦X⟧, EndForward O₁ UL → EndTurned O₁ UR →
      ∃ lL lR : LambdaField⟦X⟧, coeff 0 lL = 1 ∧ coeff 0 lR = 1 ∧
        (∀ k, k < n → coeff k UL = coeff k (diagU RE * gridExpand p lL)) ∧
        (∀ k, k < n → coeff k UR =
          coeff k (unitU (Prof.span (cellProfile RE).2) (antiT (bdL RE)) jtSeries *
            gridExpand p lR)))
    (hratio : GriddedBelow p (m + 1) (pairedG RE * (pairedG RK)⁻¹)) :
    BorderData O₁ O₂ S p m Rp := by
  have hΓK : constantCoeff (pairedG RK) ≠ 0 := by
    rw [constantCoeff_pairedG hRK]; exact one_ne_zero
  refine ⟨diagU BT, pairedG RE, pairedG RK, expand p hp (lY' * lT), hRp, constantCoeff_diagU BT,
    ?_, ?_, ?_, hΓK, ?_, griddedBelow_expand hp _ _, hratio⟩
  · intro j hj
    rw [sT j (by omega)]
    exact hlowT j hj
  · intro LY CY IY hY k hk
    exact strip_mixed_agree hp sT (hchild LY CY IY hY) k (by omega)
  · intro UL UR hUL hUR
    obtain ⟨lL, lR, hlL, hlR, hL, hR⟩ := hends UL UR hUL hUR
    exact ⟨expand p hp (lR * lL), fun k hk => strip_mixed_agree hp hL hR k (by omega),
      griddedBelow_expand hp _ _⟩
  · rw [constantCoeff_expand, constantCoeff_pair_coarse hlT hlY']
    exact one_ne_zero

/-- **`lem:calibration` from the strip shapes of the concrete boards.**  `lem_calibration_final` with
`BorderData` replaced by the strip shapes of one trial `BT` over the row strip `RK` and of the source
ends over `RE` (`borderData_of_strips`), all below `t p`.  The inputs not derived here are those of
`lem_calibration_final` (layout, profile data, `hbal`) and, for the boards: the strip shapes
(`Strip.strip_formula`, `Strip.strip_formula_turned` for the trial, the incident child and the source
ends), the identification of the child board `IsChildBoard O₂.mate 0 LY` with the strip board, the low
coefficients of the trial (`trial_lowCoeffs_of_layout`), and `Γ_E / Γ_K` gridded
(`gammaRatio_gridded`). -/
theorem lem_calibration_of_strips {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
    {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det) {w t : ℕ} (hp : p ≠ 0)
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a) {Rp Rm : PowerSeries LambdaField}
    (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hbounds : ∀ m, m < t * p → m < s ∧ m < O₂.a 1)
    (hbal : ∀ m, m < t * p → ∃ q, m < q ∧ 0 < q ∧ Bal (profRows P₂) (profCols P₂) q ∧
      q ≤ Prof.span P₂ + 1 ∧ q ≤ s)
    {BT RK RE : Diagram} (hRK : IsConnectedSkew RK) (hRE : IsConnectedSkew RE)
    (hRp : Rp = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * (diagU BT)⁻¹)
    {lT lY' : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1) (hlY' : coeff 0 lY' = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU BT) = coeff k (diagU RK * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → LowCoeffs s.toPNat' m (diagU RK * gridExpand p lT))
    (hchild : ∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard O₂.mate 0 LY CY IY → ∀ k, k < t * p →
        coeff k (unitU s (antiT LY) jtSeries) =
          coeff k (unitU (Prof.span (cellProfile RK).2) (antiT (bdL RK)) jtSeries *
            gridExpand p lY'))
    (hends : ∀ UL UR : LambdaField⟦X⟧, EndForward O₁ UL → EndTurned O₁ UR →
      ∃ lL lR : LambdaField⟦X⟧, coeff 0 lL = 1 ∧ coeff 0 lR = 1 ∧
        (∀ k, k < t * p → coeff k UL = coeff k (diagU RE * gridExpand p lL)) ∧
        (∀ k, k < t * p → coeff k UR =
          coeff k (unitU (Prof.span (cellProfile RE).2) (antiT (bdL RE)) jtSeries *
            gridExpand p lR)))
    (hratio : GriddedBelow p (t * p) (pairedG RE * (pairedG RK)⁻¹)) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm :=
  lem_calibration_final hf hfs hs hd O₁ O₂ hM hMne hP hp hposP hposM hp0 hm0 hprod hextp hextm
    hbounds hbal fun m hm =>
      borderData_of_strips O₁ O₂ hp (n := t * p) (by omega) hRK hRE hRp hlT hlY' sT (hlowT m hm)
        hchild hends (hratio.mono (by omega))

end SkewRestorationClock.Grid
