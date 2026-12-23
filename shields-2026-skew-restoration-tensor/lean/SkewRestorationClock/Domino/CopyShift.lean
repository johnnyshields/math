/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyShift.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SubgroupDefs
import SkewRestorationClock.Domino.HorizonShift
import SkewRestorationClock.Domino.CopyComponent

/-!
# `lem:component-copy` over contexts without `eq:generate`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:component-copy`, `eq:copy`) for `ShiftContext` and `SubgroupContext`.

* `component_copyS`, `top_Lv_eqS`, `Z_Lv_zeroS`, `B_Lv_zeroS`, `turnTail_of_ctxS`: the
  `LiftContext` statements over `ShiftContext` (the proofs use only the strips, the spans and
  `p ≥ 2`, `w < p`, `h`, `b` of the setting).
* `row_ge_of_copyS`, `component_copy_boundS`: over `SubgroupContext`, with the head cut
  `h + x ≤ w ∨ w < x` as a hypothesis and `x` the least positive active row: a simultaneous
  top entry gives `U + 2x ≤ p + w`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- Levels of `Z` of reach beyond `h` vanish (the greatest upper reach of `Z` is `h`). -/
theorem Z_Lv_zeroS {r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) {t : ℤ} (ht : (h : ℤ) < t) (y : ℤ) :
    Lv p (redMat S₁ S₂ S₃) t y = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  unfold Lv sZ
  refine sLevel_eq_zero_of_reach hp _ (h := h) (fun a ha ha' => ?_) (by omega) _
  exact levelPoly_eq_zero_of_gt (by rw [← ctx.setting.hh]; exact ha) ha'

theorem B_Lv_zeroS {r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) {t : ℤ} (ht : (b : ℤ) < t) (y : ℤ) :
    Lv p (blueMat S₁ S₂ S₄) t y = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  unfold Lv sZ
  refine sLevel_eq_zero_of_reach hp _ (h := b) (fun a ha ha' => ?_) (by omega) _
  exact levelPoly_eq_zero_of_gt (by rw [← ctx.setting.hb]; exact ha) ha'

/-- **The four individual levels of reach `t > max {h, b}` agree.** -/
theorem top_Lv_eqS (hPS : HorizonPeriodSumS) {r w q h b : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) {t : ℤ} (hth : (h : ℤ) < t)
    (htb : (b : ℤ) < t) (y : ℤ) :
    Lv p (indOp S₃ S₁ S₂) t y = Lv p (indOp S₁ S₁ S₂) t y ∧
      Lv p (indOp S₄ S₁ S₂) t y = Lv p (indOp S₁ S₁ S₂) t y ∧
      Lv p (indOp S₂ S₁ S₂) t y = Lv p (indOp S₁ S₁ S₂) t y := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hZ := Z_Lv_zeroS ctx hth y
  have hB := B_Lv_zeroS ctx htb y
  have h1 := Lv_ct S₁ S₂ S₃ t y
  have h2 := Lv_ctp S₁ S₂ S₄ t y
  have h3 := Lv_cp hp w S₁ S₂ S₃ S₄ (hPS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx)
    (t := t) (by omega) y
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hZ, sub_zero]
  · rw [h2, hB, sub_zero]
  · rw [h3, hZ, hB, sub_zero, sub_zero]

/-- **The turn relation on the private part for the strips of a lift context**, given
`thm:pitch`. -/
theorem turnTail_of_ctxS (hThm : ThmPitch) {r w q h b : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p) :
    TurnTail w S₁ S₂ ∧ TurnTail w S₃ S₄ := by
  obtain ⟨hχ, hχ', hs⟩ := ctx.base.pair
  have hp2 : 2 ≤ p := ctx.setting.hp
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hHc := hχ'.1.isConnectedSkew_parent_of hch'
  have hVF := varies_le_two hThm hχ
  have hVH := varies_le_two hThm hχ'
  have hNF : span χ.parent = 2 * p + w := by
    have h1 := span_cellProfile hFc
    rw [ctx.base.hcF] at h1
    exact h1.symm.trans ctx.spanF
  have hNH : span χ'.parent = 2 * p + w := by
    have h1 := span_cellProfile hHc
    rw [ctx.base.hcH] at h1
    exact h1.symm.trans ctx.spanH
  obtain ⟨T₃, T₄, hcan, hor⟩ := ctx.strips
  obtain ⟨⟨-, hL1, hL2, hL3, hL4⟩, -⟩ := hcan
  have d12 := turnedStrip_L_eq_dag hFc hp2 hw hNF hVF hL1 hL2
    (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero
  have d34 := turnedStrip_L_eq_dag hHc hp2 hw hNH hVH hL3 hL4
    (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero
  refine ⟨turnTail_of_dag hw d12, ?_⟩
  rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4]; exact turnTail_of_dag hw d34
  · rw [e3, e4]; exact (turnTail_of_dag hw d34).symm

/-- **`eq:copy` of `lem:component-copy`** from `thm:pitch`: a nonzero individual entry `(a, a + U)`
of top reach `U > h, b` copies the contrast levels `Z_{-h}(h + a + n) = Z_{-h}(h + n)`,
`0 < n < U - h`. -/
theorem component_copyS (hThm : ThmPitch) {r w q h b : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄)
    (hhU : (h : ℤ) < indU S₁ S₂ S₃ S₄) (hbU : (b : ℤ) < indU S₁ S₂ S₃ S₄)
    {S : AnyStrip LambdaField p jtSeries} (hSm : S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄)
    {a c : Fin p} (hac : (a : ℕ) + indU S₁ S₂ S₃ S₄ = c) (hne : constM S.L a c ≠ 0)
    {n : ℕ} (hn0 : 0 < n) (hnU : n + h < indU S₁ S₂ S₃ S₄) :
    sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + a + n) =
      sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + n) := by
  have hs := ctx.setting
  have hp : 0 < p := by have := hs.hp; omega
  have hPS := horizonPeriodSum_of_pitchS hThm
  have heq := fun y => top_Lv_eqS hPS ctx (t := (indU S₁ S₂ S₃ S₄ : ℤ)) hhU hbU y
  have hSmem := mem_four_of hSm
  have hS1 := mem_four_of (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (S₄ := S₄) (Or.inl rfl)
  have hS3 := mem_four_of (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (S₄ := S₄) (Or.inr (Or.inr (Or.inl rfl)))
  have hlv : Lv p (indOp S S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) (c : ℤ) ≠ 0 :=
    (Lv_top_ne_iff S₁ S₂ S₃ S₄ S hp hSmem hac).mpr hne
  have hlvS : ∀ y, Lv p (indOp S S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) y =
      Lv p (indOp S₁ S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) y := by
    intro y
    rcases hSm with rfl | rfl | rfl | rfl
    · rfl
    · exact (heq y).2.2
    · exact (heq y).1
    · exact (heq y).2.1
  have hne1 : constM S₁.L a c ≠ 0 := by
    rw [← Lv_top_ne_iff S₁ S₂ S₃ S₄ S₁ hp hS1 hac, ← hlvS c]; exact hlv
  have hne3 : constM S₃.L a c ≠ 0 := by
    rw [← Lv_top_ne_iff S₁ S₂ S₃ S₄ S₃ hp hS3 hac, (heq c).1, ← hlvS c]; exact hlv
  have comp : ∀ T : AnyStrip LambdaField p jtSeries, indOp T S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ →
      constM T.L a c ≠ 0 → ∃ C I : Finset (Fin p),
        CompData (toep p jtSeries) (constM T.L) C I a c := by
    intro T hT hTne
    obtain ⟨C, I, hL⟩ := strip_padded_toep T
    obtain ⟨hcl, hcr⟩ := cornerCuts p (constM T.L) C I hL (indU S₁ S₂ S₃ S₄) a c
      (fun x k hxk => L0_reach_le hp S₁ S₂ S₃ S₄ T hT x k hxk) hac hTne
    refine ⟨C, I, ⟨fun i k hik => isLower_toep _ i k hik, hL, hcl, hcr, ?_, ?_, ?_, hTne⟩⟩
    · by_contra hC; exact hTne (hL.row_eq_zero a hC c)
    · by_contra hI; exact hTne (hL.col_eq_zero a c hI)
    · exact Fin.le_def.mpr (by omega)
  obtain ⟨C1, I1, h1⟩ := comp S₁ hS1 hne1
  obtain ⟨C3, I3, h3⟩ := comp S₃ hS3 hne3
  have hZ : ∀ x k : Fin p, (x : ℕ) + h < (k : ℕ) →
      constM (indOp S₁ S₁ S₂) x k = constM (indOp S₃ S₁ S₂) x k := by
    intro x k hxk
    have := Z_Lv_zeroS ctx (t := (((k : ℕ) - x : ℕ) : ℤ)) (by omega) (k : ℤ)
    rw [Lv_entry hp _ x k (by omega), redMat_eq] at this
    have h' : constM (indOp S₁ S₁ S₂ - indOp S₃ S₁ S₂) x k =
        constM (indOp S₁ S₁ S₂) x k - constM (indOp S₃ S₁ S₂) x k := rfl
    rw [h'] at this
    exact sub_eq_zero.mp this
  have hder := hder_jtSeries p
  have key := copy_identity hp h1 h3 hZ hder (hh := h) hn0 (by omega)
  have hxk : (c : ℕ) < p := c.2
  have hz1 : (h : ℕ) ≤ h + a + n := by omega
  have e1 : sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + a + n) =
      constM (redMat S₁ S₂ S₃) ⟨a + n, by omega⟩ ⟨a + (n + h), by omega⟩ := by
    rw [sLevel_neg _ hz1 (by omega)]
    have e : (⟨h + a + n - h, by omega⟩ : Fin p) = ⟨a + n, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have e' : (⟨h + a + n, by omega⟩ : Fin p) = ⟨a + (n + h), by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e, e']
    rfl
  have e2 : sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + n) =
      constM (redMat S₁ S₂ S₃) ⟨n, by omega⟩ ⟨n + h, by omega⟩ := by
    rw [sLevel_neg _ (by omega : (h : ℕ) ≤ h + n) (by omega)]
    have e : (⟨h + n - h, by omega⟩ : Fin p) = ⟨n, by omega⟩ := Fin.ext (by simp only; omega)
    have e' : (⟨h + n, by omega⟩ : Fin p) = ⟨n + h, by omega⟩ := Fin.ext (by simp only; omega)
    rw [e, e']
    rfl
  rw [e1, e2, redMat_eq]
  exact key

/-- **A top entry opens at row at least `x`**, `x` the least positive active row.  With
`U > h + x`, a nonzero individual entry `(a, a + U)` with `w < a` and `q ∣ a` has `x ≤ a`. -/
theorem row_ge_of_copyS (hThm : ThmPitch) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (hcut : h + x ≤ w ∨ w < x)
    (hℓ : ((h + x : ℕ) : ℤ) < indU S₁ S₂ S₃ S₄)
    {S : AnyStrip LambdaField p jtSeries} (hSm : S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄)
    {a c : Fin p} (hac : (a : ℕ) + indU S₁ S₂ S₃ S₄ = c) (hne : constM S.L a c ≠ 0)
    (hwa : w < (a : ℕ)) (hqa : q ∣ (a : ℕ)) : x ≤ (a : ℕ) := by
  have hs := ctx.setting
  have hsh := hs.shift
  obtain ⟨hxact, hxmin⟩ := hs.least
  obtain ⟨hqx, hxh⟩ := hsh.shiftMult x hxact.1 hxact.2.1 hxact.2.2
  have hx0 := hxact.1
  have hxp := hxact.2.1
  have hq := hsh.hq
  have hbq := hsh.hbq
  have hqx' : q ≤ x := Nat.le_of_dvd hx0 hqx
  rcases hcut with hl | hw'
  · omega
  · by_contra hlt
    push Not at hlt
    have hcp := component_copyS hThm ctx.toShift (by omega) (by omega) hSm hac hne
      (n := x - a) (by omega) (by omega)
    have hqn : q ∣ x - (a : ℕ) := Nat.dvd_sub hqx hqa
    have hθn : theta (redMat S₁ S₂ S₃) h q (x - a) = 0 := by
      by_contra hne'
      have hact : ActiveShift (redMat S₁ S₂ S₃) h q (x - a) := ⟨by omega, by omega, hne'⟩
      have := hxmin _ hact
      omega
    have hθn' : sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + (x - a)) = 0 := by
      have := hθn
      unfold theta at this
      rwa [if_pos hqn] at this
    rw [hθn'] at hcp
    have hxa : h + (a : ℕ) + (x - a) = h + x := by omega
    rw [hxa] at hcp
    have hθx := hxact.2.2
    unfold theta at hθx
    rw [if_pos hqx] at hθx
    exact hθx hcp

/-- **The second statement of `lem:component-copy`**: a simultaneous individual entry
`(a, c)`, `c = a + U`, `w < a`, with `U > h + x` has `U ≤ p + w - 2 x`. -/
theorem component_copy_boundS (hThm : ThmPitch) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (hcut : h + x ≤ w ∨ w < x)
    (hℓ : ((h + x : ℕ) : ℤ) < indU S₁ S₂ S₃ S₄)
    {S : AnyStrip LambdaField p jtSeries} (hSm : S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄)
    {a c : Fin p} (hac : (a : ℕ) + indU S₁ S₂ S₃ S₄ = c) (hne : constM S.L a c ≠ 0)
    (hwa : w < (a : ℕ)) (hsim1 : (c : ℤ) ≡ w [ZMOD q])
    (hsim2 : (c : ℤ) ≡ (indU S₁ S₂ S₃ S₄ : ℤ) [ZMOD q]) :
    indU S₁ S₂ S₃ S₄ + 2 * x ≤ p + w := by
  have hs := ctx.setting.shift
  obtain ⟨ht12, ht34⟩ := turnTail_of_ctxS hThm ctx.toShift hs.hw
  obtain ⟨S', hS'm, hturn⟩ := turn_partner ht12 ht34 hSm
  have hcp : (c : ℕ) < p := c.2
  have hqa : q ∣ (a : ℕ) := by
    have h1 : ((a : ℕ) : ℤ) = (c : ℕ) - (indU S₁ S₂ S₃ S₄ : ℕ) := by omega
    have haZ : ((a : ℕ) : ℤ) ≡ 0 [ZMOD q] := by
      rw [h1]
      simpa using hsim2.sub_right (indU S₁ S₂ S₃ S₄ : ℤ)
    exact_mod_cast Int.modEq_zero_iff_dvd.mp haZ
  have h1 := row_ge_of_copyS hThm ctx hcut hℓ hSm hac hne hwa hqa
  have hwc : w < (c : ℕ) := by omega
  have hr : w + p - (c : ℕ) < p := by omega
  have hc' : w + p - (a : ℕ) < p := by omega
  have hac' : (w + p - (c : ℕ)) + indU S₁ S₂ S₃ S₄ = w + p - (a : ℕ) := by omega
  have hne' : constM S'.L ⟨w + p - (c : ℕ), hr⟩ ⟨w + p - (a : ℕ), hc'⟩ ≠ 0 := by
    rw [hturn _ _ (by omega) hr (by omega) hc']
    have e1 : (⟨w + p - (w + p - (a : ℕ)), by omega⟩ : Fin p) = a := Fin.ext (by simp only; omega)
    have e2 : (⟨w + p - (w + p - (c : ℕ)), by omega⟩ : Fin p) = c := Fin.ext (by simp only; omega)
    rw [e1, e2]
    exact hne
  have hqr : q ∣ w + p - (c : ℕ) := by
    have hp0 : (p : ℤ) ≡ 0 [ZMOD q] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hs.hqd)
    have h2 : ((w + p - (c : ℕ) : ℕ) : ℤ) ≡ 0 [ZMOD q] := by
      have e : ((w + p - (c : ℕ) : ℕ) : ℤ) = (w : ℤ) + p - c := by omega
      rw [e]
      have := ((Int.ModEq.refl (w : ℤ)).add hp0).sub hsim1
      simpa using this
    have := Int.modEq_zero_iff_dvd.mp h2
    exact_mod_cast this
  have h2 := row_ge_of_copyS hThm ctx hcut hℓ hS'm (a := ⟨w + p - (c : ℕ), hr⟩) hac' hne'
    (by simp only; omega) hqr
  simp only at h2
  omega

end SkewRestorationClock.Domino
