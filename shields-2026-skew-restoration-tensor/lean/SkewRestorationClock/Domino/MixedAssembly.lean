/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/MixedAssembly.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.MixedFinal

/-!
# `LemOrderTwoMixed` from the named steps

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`, `lem:order-two`).

`order_two_contrast_data`: if both colors occur, the largest order is in red and the blue subgroup
has order two, then `p` is even and larger than `2`, the strips `S₁`, `T₄` restore seats of
opposite kinds, and `P_{S₁}(0) - P_{T₄}(0)` is lower triangular with diagonal `κ (-1)^i`, `κ` the
difference of the restored-output indicators.  `lemOrderTwoMixed_of_steps` assembles
`LemOrderTwoMixed` from `SignalInversion`, `ExpParity` and `OddColumnExclusion`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

theorem projConst_zero_zero {p : ℕ} (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    projConst S ⟨0, hp⟩ ⟨0, hp⟩ = if S.isInp then 0 else 1 := by
  have h := cycProj_const_apply (cycProj S.L jtSeries S.û) ⟨0, hp⟩ ⟨0, hp⟩
  simp only [Fin.val_mk, pow_zero] at h
  rw [S.cycApply_one hp] at h
  unfold projConst constM
  rw [Matrix.map_apply, h]
  by_cases hi : S.isInp <;> simp [hi]

/-- **The data of `q = 2`.** -/
theorem order_two_contrast_data {p w : ℕ} [NeZero p] (hp : 2 ≤ p)
    {S₁ S₂ T₃ T₄ : AnyStrip LambdaField p jtSeries}
    {K' : Type} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (h2 : (2 : K') ≠ 0) (hsk : SkewLawData ζ w S₁ S₂ T₃ T₄)
    {Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hZ : Z = redMat S₁ S₂ T₃)
    (hB : B = blueMat S₁ S₂ T₄) (hboth : BothLevels Z B) (hmax : MaxInRed ζ Z B)
    (hq : blueQ ζ B = 2) :
    Even p ∧ 2 < p ∧ S₁.isInp ≠ T₄.isInp ∧ IsLower (projConst S₁ - projConst T₄) ∧
      ∀ i : Fin p, (projConst S₁ - projConst T₄) i i =
        ((if S₁.isInp then 0 else 1) - (if T₄.isInp then 0 else 1) : LambdaField) *
          (-1) ^ (i : ℕ) := by
  subst hZ hB
  obtain ⟨cd, h, b, hh, hb', hhne, hDr, hbne, hBr, hred, hblue, hlead⟩ :=
    leading_domino_of hp hζ hpK h2 hsk hboth.1 hboth.2
  have hgZ := greatestReach_eq hh hhne hDr
  have hgB := greatestReach_eq hb' hbne hBr
  have hq' : blueOrder cd = 2 := by
    rw [← hq]; unfold blueQ blueOrder; rw [hgB, hblue]
  obtain ⟨x, hx, hxmax⟩ := hmax
  rw [hgZ] at hx hxmax
  rw [hgB] at hxmax
  obtain ⟨h1', h3, h4', h5, -⟩ := hlead (addOrderOf x)
    ⟨x, hred ▸ hx, rfl, fun y hy => hxmax y (by rwa [hred, hblue] at hy)⟩
  have hqp : blueOrder cd < p := lt_of_lt_of_le h3 (Nat.le_of_dvd (by omega) h5)
  obtain ⟨hb0, hpe, hlow, c, hc, hdiag⟩ :=
    order_two_level hζ (blueMat S₁ S₂ T₄) cd hb' hbne hBr hblue hq'
  have hp0 : 0 < p := by omega
  have hHc : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    simp [constantCoeff_jtSeries]
  have hW : constantCoeff (jtSeries * (S₁.û * S₂.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hHc (mul_ne_zero (S₁.û_const_ne hp0) (S₂.û_const_ne hp0))
  have hB := projConst_sub_eq S₁ T₄ hW
  have hBlow : IsLower (constM (blueMat S₁ S₂ T₄)) := fun i j hij => by
    have := hlow i j (Fin.lt_def.mp hij) j.2
    simpa [SkewRestorationClock.Domino.constM, constMat, i.2, j.2] using this
  have hBdiag : ∀ i : Fin p, constM (blueMat S₁ S₂ T₄) i i = c * (-1) ^ (i : ℕ) := fun i => by
    have := hdiag i i.2
    simpa [SkewRestorationClock.Domino.constM, constMat, i.2] using this
  have hlow' : IsLower (projConst S₁ - projConst T₄) := by
    rw [hB]
    exact isLower_mul hBlow (isLower_constM_phaseMat _)
  have hdiag' : ∀ i : Fin p, (projConst S₁ - projConst T₄) i i =
      (projConst S₁ - projConst T₄) ⟨0, hp0⟩ ⟨0, hp0⟩ * (-1) ^ (i : ℕ) := fun i => by
    rw [hB]
    show (constM (blueMat S₁ S₂ T₄) * constM (phaseMat p (jtSeries * (S₁.û * S₂.û)))) i i = _
    show _ = (constM (blueMat S₁ S₂ T₄) * constM (phaseMat p (jtSeries * (S₁.û * S₂.û))))
      ⟨0, hp0⟩ ⟨0, hp0⟩ * _
    rw [mul_diag_lower hBlow (isLower_constM_phaseMat _), mul_diag_lower hBlow
      (isLower_constM_phaseMat _), constM_phaseMat_diag, constM_phaseMat_diag, hBdiag, hBdiag]
    simp only [pow_zero, mul_one]
    ring
  have hd0 : (projConst S₁ - projConst T₄) ⟨0, hp0⟩ ⟨0, hp0⟩ =
      ((if S₁.isInp then 0 else 1) - (if T₄.isInp then 0 else 1) : LambdaField) := by
    rw [Matrix.sub_apply, projConst_zero_zero hp0, projConst_zero_zero hp0]
  have hne : S₁.isInp ≠ T₄.isInp :=
    seatKinds_ne_of_order_two hp hζ hpK h2 hsk hboth hq
  refine ⟨hpe, by omega, hne, hlow', fun i => ?_⟩
  rw [hdiag' i, hd0]

/-- **`LemOrderTwoMixed` from the named steps.** -/
theorem lemOrderTwoMixed_of_steps (hThm : ThmPitch) (h4 : SignalInversion) (h5 : ExpParity)
    (h6 : OddColumnExclusion) : LemOrderTwoMixed := by
  intro p r PF PH χ χ' hb hmin hmix S₁ S₂ S₃ S₄ hA K' _ _ ζ hζ hpK h2 Z B hor hq
  obtain ⟨hχ, hχ', hs⟩ := hb.pair
  obtain ⟨w, hp2, hw, hNF, hNH, hwid, hwid'⟩ := domino_numerics hχ hχ' hs hb.dom hb.dom'
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hHc := hχ'.1.isConnectedSkew_parent_of hch'
  have hVF := varies_le_two hThm hχ
  have hVH := varies_le_two hThm hχ'
  have hsk := lem_skew_domino_of hFc hHc hp2 hw hNF hNH hVF hVH hb.hcF hb.hcH hb.hS hA.1 K' ζ hζ hpK
  have : NeZero p := ⟨by omega⟩
  obtain ⟨hcase, hboth, hmax⟩ := hor
  obtain ⟨⟨h1u, h2u, h3u, h4u⟩, hL1, hL2, hL3, hL4⟩ := hA.1
  obtain ⟨-, k1, k2, k3, k4, -⟩ := hA
  rcases hcase with ⟨hZ, hB⟩ | ⟨hZ, hB⟩
  · -- the blue contrast `P₁ - P₄`: the second chart is the turn of `χ'`
    obtain ⟨hpe, hp3, hne, hlow, hdiag⟩ :=
      order_two_contrast_data hp2 hζ hpK h2 hsk hZ hB hboth hmax hq
    have hpr := Chart.parent_rotate hχ'.1
    have hχr : IsProperLegalOfPitch χ'.rotate p := ⟨hχ'.1.rotate, hχ'.2⟩
    have hsr : cellSchur χ'.rotate.parent = cellSchur χ.parent := by
      rw [hpr, cellSchur_rotate]; exact hs
    have hdr : IsDominoOuter χ'.rotate.D :=
      ⟨isConnectedSkew_rotate hb.dom'.1, by
        show (SkewGluing.rotate χ'.D).card = 2
        rw [Chart.card_rotate]; exact hb.dom'.2⟩
    have hcr : cellProfile χ'.rotate.parent = ⟨r + 1, PH.rotate⟩ := by
      rw [hpr, cellProfile_rotate hHc, hb.hcH]
    have ctx : MixedContrast PF PH.rotate χ χ'.rotate S₁ S₄ :=
      { base := ⟨⟨hχ, hχr, hsr⟩, hb.dom, hdr, hb.hcF, hcr, by
          rw [Profile.schur_rotate]; exact hb.hS⟩
        hmin := hmin
        mixed := hmix
        p_gt := hp3
        p_even := hpe
        hS := hL1
        hT := by rw [hpr]; exact hL4
        uS := by rw [hb.hcF]; exact h1u
        uT := by
          rw [hpr, cellProfile_rotate hHc, hb.hcH]
          exact h4u.trans (unitU_rotate PH).symm
        kS := k1
        kT := by rw [hpr]; exact k4
        kinds_ne := hne
        lower := hlow
        diag := hdiag }
    have c4 := h4 p r PF PH.rotate χ χ'.rotate S₁ S₄ ctx
    have c5 := h5 p r PF PH.rotate χ χ'.rotate S₁ S₄ ctx c4
    exact mixedContrast_false hThm ctx (h6 p r PF PH.rotate χ χ'.rotate S₁ S₄ ctx c4 c5)
  · -- the red contrast `P₁ - P₃`: the second chart is `χ'` itself
    obtain ⟨hpe, hp3, hne, hlow, hdiag⟩ :=
      order_two_contrast_data hp2 hζ hpK h2 hsk.swap (T₃ := S₄) (T₄ := S₃)
        (Z := Z) (B := B) hZ hB hboth hmax hq
    have ctx : MixedContrast PF PH χ χ' S₁ S₃ :=
      { base := hb
        hmin := hmin
        mixed := hmix
        p_gt := hp3
        p_even := hpe
        hS := hL1
        hT := hL3
        uS := by rw [hb.hcF]; exact h1u
        uT := by rw [hb.hcH]; exact h3u
        kS := k1
        kT := k3
        kinds_ne := hne
        lower := hlow
        diag := hdiag }
    have c4 := h4 p r PF PH χ χ' S₁ S₃ ctx
    have c5 := h5 p r PF PH χ χ' S₁ S₃ ctx c4
    exact mixedContrast_false hThm ctx (h6 p r PF PH χ χ' S₁ S₃ ctx c4 c5)

/-- **Conditional collective generation** from `thm:pitch`, `lem:smaller` and the three steps of the mixed case of
`lem:order-two`. -/
theorem thmCollective_domino_steps (hThm : ThmPitch) (h4 : SignalInversion) (h5 : ExpParity)
    (h6 : OddColumnExclusion) (hSm : LemSmaller) :
    ThmCollective fun χ χ' => ∃ p, ReducesMin p DominoBasePass χ χ' ∧ ChartedPair p χ χ' :=
  thmCollective_domino_mixed hThm (lemOrderTwoMixed_of_steps hThm h4 h5 h6) hSm

end SkewRestorationClock.Domino
