/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HorizonShift.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SubgroupDefs
import SkewRestorationClock.Domino.LevelSkewHorizon
import SkewRestorationClock.Domino.HorizonTriple
import SkewRestorationClock.Domino.HorizonMotion
import SkewRestorationClock.Domino.HorizonChi
import SkewRestorationClock.Domino.LiftHorizon

/-!
# `lem:lift-horizon` over contexts without `eq:generate`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`lem:lift-horizon`): the statements `HorizonProducts`, `HorizonPeriodSum`, `HorizonMotion`,
`HorizonTriple`, `LevelSkewHorizon`, `LastHeadGeometry` and their proofs over `ShiftContext`
(the context of `LiftContext` without the test `eq:generate` and the chosen shift).  The proofs use
only `p ≥ 2`, `w < p`, `h`, `b` of the setting, the strips and the spans; each theorem has the
name of the `LiftContext` version with the suffix `S`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {p r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
  {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}

/-- **`lem:lift-horizon`, the products.**  The two strip products `W` agree through physical
degree `2p + w`. -/
def HorizonProductsS : Prop :=
  ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ n, n ≤ 2 * p + w →
        coeff n (jtSeries * (S₁.U * S₂.U)) = coeff n (jtSeries * (S₃.U * S₄.U))

/-- **`lem:lift-horizon`, the paired projection identity.**  `P + P' = Q + Q'` acts equally
through physical degree `2p + w`, on every input `z^k`. -/
def HorizonPeriodSumS : Prop :=
  ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ k n, n ≤ 2 * p + w →
        coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
          cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0

/-- **`lem:lift-horizon`, the mixed derivative.**  The motion sum of the four projections, the
derivative `∂_f` of `P + P' = Q + Q'` by `eq:period-motion`, acts as zero on every input through
physical degree `2p + w`. -/
def HorizonMotionS : Prop :=
  ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ (f y : LambdaField⟦X⟧) n, n ≤ 2 * p + w →
        coeff n (cycApply (motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
          (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) f) y) = 0

/-- **`lem:lift-horizon`, `eq:triple`.**  For input representatives `i, j, l` with
`i + j + l ≡ w - τ (mod p)`, one of them at most `p + w + 1 - τ`, and all contributing signed
levels at most `p`, the coefficient identity `Σ_{v+u=τ} 𝒴(Z_v, (B₀)_u) = 0` holds. -/
def HorizonTripleS : Prop :=
  ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ (τ : ℤ) (i j l : ℕ), (i : ℤ) + j + l ≡ (w : ℤ) - τ [ZMOD p] →
        τ + b ≤ p → τ + h ≤ p →
        ((i : ℤ) ≤ p + w + 1 - τ ∨ (j : ℤ) ≤ p + w + 1 - τ ∨ (l : ℤ) ≤ p + w + 1 - τ) →
        ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b),
          ysym (sLevel (redMat S₁ S₂ S₃) v) (sLevel (blueMat S₁ S₂ S₄) (τ - v)) i j l = 0

/-- **The unit signals of an oriented lift context**: those of the proper board of the source and
of its turn, and of the mate and its turn up to the exchange of the last two. -/
theorem ShiftContext.units (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) :
    ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      ((S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
          S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) ∨
        (S₃.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries ∧
          S₄.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)) := by
  obtain ⟨T₃, T₄, hcan, hor⟩ := ctx.strips
  obtain ⟨hm, -⟩ := hW_of_schur_eq PF PH ctx.base.hS
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hcan.1
  have h3' : T₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries := by
    rw [h3]; exact (unitU_cast hm jtSeries _).symm
  have h4' : T₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries := by
    rw [h4]; exact (unitU_antiT_cast hm jtSeries _).symm
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [← h1]
  · rw [← h2]
  · rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · left; rw [e3, e4]; exact ⟨h3', h4'⟩
    · right; rw [e3, e4]; exact ⟨h4', h3'⟩

/-- **`lem:lift-horizon`, the products.**  The two strip products agree through physical degree
`2p + w`. -/
theorem horizonProductsS : HorizonProductsS := by
  intro p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx n hn
  obtain ⟨hm, h1, h2, h34⟩ := ctx.units
  obtain ⟨hm', hW⟩ := hW_of_schur_eq PF PH ctx.base.hS
  have hn' : n ≤ Prof.span PF := by rw [ctx.spanF]; exact hn
  have key := hW n hn'
  rw [h1, h2]
  rcases h34 with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4]; exact key
  · rw [e3, e4]; exact Eq.trans key (congrArg (coeff n) (by ring))

/-- **The paired projection identity through degree `2p - 1`**, in the oriented form of a lift
context. -/
theorem horizonPeriodSum_ltS {p r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) (k n : ℕ) (hn : n < 2 * p) :
    coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
      cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hS : SignalsThrough (2 * p) S₁ S₂ S₃ S₄ := fun S _ m hm => S.U_eq hp m hm
  have key := period_sum_inputs_to hp (N := 2 * p) le_rfl (by omega) S₁ S₂ S₃ S₄ hS
    (fun n hn => horizonProductsS _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx n (by have := ctx.spanF; omega)) k
    (n := n) hn
  rw [cycApply_sub, cycApply_sub, cycApply_add]
  rw [← key]
  congr 1
  ring

/-- **The motion sum through degree `2p - 1`**, in the oriented form of a lift context. -/
theorem horizonMotion_ltS {p r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) (f y : LambdaField⟦X⟧) (n : ℕ)
    (hn : n < 2 * p) :
    coeff n (cycApply (motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
      (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) f) y) = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  obtain ⟨T₃, T₄, hcan, hor⟩ := ctx.strips
  obtain ⟨hm, -⟩ := hW_of_schur_eq PF PH ctx.base.hS
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hcan.1
  have hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      T₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      T₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries :=
    ⟨hm, by rw [← h1], by rw [← h2], by rw [h3]; exact (unitU_cast hm jtSeries _).symm,
      by rw [h4]; exact (unitU_antiT_cast hm jtSeries _).symm⟩
  have hspan : 2 * p ≤ Prof.span PF + 1 := by have := ctx.spanF; omega
  have key := strip_motSum_dvd2 PF PH ctx.base.hS hp hspan S₁ S₂ T₃ T₄ hU f
  have hd := coeff_cycApply_of_dvd2 hp key y hn
  rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4]; exact hd
  · rw [e3, e4]
    have : motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
        (cycProj T₄.L jtSeries T₄.û) (cycProj T₃.L jtSeries T₃.û) f =
      motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
        (cycProj T₃.L jtSeries T₃.û) (cycProj T₄.L jtSeries T₄.û) f := by
      unfold motSum; rw [add_comm (motMat (cycProj T₄.L jtSeries T₄.û) f)]
    rw [this]; exact hd

/-- **The cyclic products agree through degree `2p + w`.** -/
theorem cyc_products_headS {r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p)
    (hd : HorizonData w hw S₁ S₂ S₃ S₄) :
    ∀ n, n < 2 * p + w + 1 →
      coeff n (jtSeries * ((C S₁.a * S₁.û) * (C S₂.a * S₂.û))) =
        coeff n (jtSeries * ((C S₃.a * S₃.û) * (C S₄.a * S₄.û))) := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  intro n hn
  rw [cyc_product_expand hp S₁ S₂ (by omega), cyc_product_expand hp S₃ S₄ (by omega),
    horizonProductsS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx n (by omega)]
  by_cases hn2 : n < 2 * p
  · rw [coeff_sigDiff_mul_lt hp S₁ _ hn2, coeff_sigDiff_mul_lt hp S₂ _ hn2,
      coeff_sigDiff_mul_lt hp S₃ _ hn2, coeff_sigDiff_mul_lt hp S₄ _ hn2]
  · obtain ⟨c, rfl⟩ : ∃ c, n = 2 * p + c := ⟨n - 2 * p, by omega⟩
    have hc : c ≤ w := by omega
    rw [coeff_mul_sigDiff hp hw S₁ hd.head₁ _ hc, coeff_mul_sigDiff hp hw S₂ hd.head₂ _ hc,
      coeff_mul_sigDiff hp hw S₃ hd.head₃ _ hc, coeff_mul_sigDiff hp hw S₄ hd.head₄ _ hc]
    have p2 := proj_row0_eq hp hw hd.head₂ hd.turn₁₂ hc
    have p1 := proj_row0_eq hp hw hd.head₁ hd.turn₁₂.symm hc
    have p4 := proj_row0_eq hp hw hd.head₄ hd.turn₃₄ hc
    have p3 := proj_row0_eq hp hw hd.head₃ hd.turn₃₄.symm hc
    rw [← p2, ← p1, ← p4, ← p3, hd.chi₂, hd.chi₃, hd.chi₄]
    -- the period sum at output `0`, input `w - c`
    have hps := horizonPeriodSum_ltS ctx (w - c) 0 (by omega)
    have hk : (w - c) < p := by omega
    have h0 := cycProj_const_apply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
      cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) ⟨0, hp⟩ ⟨w - c, hk⟩
    simp only at h0
    rw [hps] at h0
    simp only [Matrix.sub_apply, Matrix.add_apply, map_sub, map_add] at h0
    have e : ∀ S : AnyStrip LambdaField p jtSeries,
        constantCoeff (cycProj S.L jtSeries S.û ⟨0, hp⟩ ⟨w - c, hk⟩) =
          projConst S ⟨0, hp⟩ ⟨w - c, hk⟩ := fun S => rfl
    rw [e, e, e, e] at h0
    linear_combination (-(coeff (2 * p + w) (jtSeries * S₁.U))) * h0

/-- **`HorizonPeriodSumS` from the last-head data.**  If the four strips of every lift context have
the head data of `HorizonData`, the paired projection identity holds through degree `2p + w`. -/
theorem horizonPeriodSum_of_dataS
    (hG : ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
      (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p),
        HorizonData w hw S₁ S₂ S₃ S₄) : HorizonPeriodSumS := by
  intro p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx k n hn
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hw := ctx.setting.hw
  have key := period_sum_inputs_cyc hp (N := 2 * p + w + 1) (by omega) (by omega) S₁ S₂ S₃ S₄
    (cyc_products_headS ctx hw (hG p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx hw)) k (n := n)
    (by omega)
  rw [cycApply_sub, cycApply_sub, cycApply_add]
  rw [← key]
  congr 1
  ring

/-- **The turn relation for the strips of a lift context**, given `thm:pitch`. -/
theorem turnHead_of_ctxS (hThm : ThmPitch) {r w q h b : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p) :
    TurnHead w hw S₁ S₂ ∧ TurnHead w hw S₃ S₄ := by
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
  refine ⟨turnHead_of_dag hw d12, ?_⟩
  rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4]; exact turnHead_of_dag hw d34
  · rw [e3, e4]; exact (turnHead_of_dag hw d34).symm

theorem chi_equal_of_ctxS {r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) :
    coeff (2 * p + w) (jtSeries * S₂.U) = coeff (2 * p + w) (jtSeries * S₁.U) ∧
    coeff (2 * p + w) (jtSeries * S₃.U) = coeff (2 * p + w) (jtSeries * S₁.U) ∧
    coeff (2 * p + w) (jtSeries * S₄.U) = coeff (2 * p + w) (jtSeries * S₁.U) := by
  obtain ⟨hm, h1, h2, h34⟩ := ctx.units
  have hspan : Prof.span PF = 2 * p + w := ctx.spanF
  have hp2 : 2 ≤ p := ctx.setting.hp
  have h0 : 0 < Prof.span PF := by omega
  have hS : PH.schur = PF.schur := ctx.base.hS.symm
  have hrotF : (PF.rotate).schur = PF.schur := (Profile.schur_rotate PF)
  have hrotH : (PH.rotate).schur = PF.schur := (Profile.schur_rotate PH).trans hS
  have idx : ∀ (a b : ℕ), a = b → ∀ F : LambdaField⟦X⟧, coeff a F = coeff b F :=
    fun a b hab F => by rw [hab]
  have v1 : coeff (2 * p + w) (jtSeries * S₁.U) =
      coeff (Prof.span PF)
        (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) := by
    rw [h1]; exact idx _ _ hspan.symm _
  have v2 : coeff (2 * p + w) (jtSeries * unitU (Prof.span PF)
      (antiT (Prof.properPaddedInverse PF)) jtSeries) =
      coeff (Prof.span PF)
        (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) := by
    rw [← unitU_rotate, idx _ _ hspan.symm]
    rw [← idx _ _ (span_rotate_eq PF)]
    exact chi_unitU_eq PF PF.rotate (span_rotate_eq PF) hrotF h0
  have v3 : coeff (2 * p + w) (jtSeries * unitU (Prof.span PF)
      (hm ▸ Prof.properPaddedInverse PH) jtSeries) =
      coeff (Prof.span PF)
        (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) := by
    rw [unitU_cast hm, idx _ _ hspan.symm, ← idx _ _ hm]
    exact chi_unitU_eq PF PH hm hS h0
  have v4 : coeff (2 * p + w) (jtSeries * unitU (Prof.span PF)
      (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) =
      coeff (Prof.span PF)
        (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) := by
    rw [unitU_antiT_cast hm, ← unitU_rotate, idx _ _ hspan.symm]
    have hsr : Prof.span PH.rotate = Prof.span PF := (span_rotate_eq PH).trans hm
    rw [← idx _ _ hsr]
    exact chi_unitU_eq PF PH.rotate hsr hrotH h0
  refine ⟨by rw [h2, v2, v1], ?_⟩
  rcases h34 with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4, v3, v4, v1]; exact ⟨rfl, rfl⟩
  · rw [e3, e4, v3, v4, v1]; exact ⟨rfl, rfl⟩

/-- **The last-head geometry**: in every lift context the four strips have the head data
(`HeadData`): the selected columns of the finite proper inverse at the positions `2p + c`,
`c ≤ w`, have phase in the neutral list, the finite rows `2p + i`, `i < w`, of the neutral rows are
present, and the neutral lists have a cut after `w`. -/
def LastHeadGeometryS : Prop :=
  ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
      HeadData w S₁ ∧ HeadData w S₂ ∧ HeadData w S₃ ∧ HeadData w S₄

/-- **The last-head geometry of the strips of every lift context**: the canonical strips carry the
head data of the word-built construction (`CanonicalStrips`). -/
theorem lastHeadGeometryS : LastHeadGeometryS := by
  intro p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  obtain ⟨T₃, T₄, hcan, hor⟩ := ctx.strips
  obtain ⟨-, -, -, -, -, g1, g2, g3, g4⟩ := hcan
  have eF : Prof.span PF - 2 * p = w := by have := ctx.spanF; omega
  have eH : Prof.span PH - 2 * p = w := by have := ctx.spanH; omega
  rw [eF] at g1 g2
  rw [eH] at g3 g4
  refine ⟨g1, g2, ?_⟩
  rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4]; exact ⟨g3, g4⟩
  · rw [e3, e4]; exact ⟨g4, g3⟩

/-- **`HorizonPeriodSumS` from `thm:pitch` and the last-head geometry.** -/
theorem horizonPeriodSum_of_geometryS (hThm : ThmPitch) (hGeo : LastHeadGeometryS) :
    HorizonPeriodSumS :=
  horizonPeriodSum_of_dataS fun p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx hw =>
    ⟨(hGeo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx).1,
      (hGeo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.1,
      (hGeo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.2.1,
      (hGeo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.2.2,
      (turnHead_of_ctxS hThm ctx hw).1, (turnHead_of_ctxS hThm ctx hw).2,
      (chi_equal_of_ctxS ctx).1, (chi_equal_of_ctxS ctx).2.1, (chi_equal_of_ctxS ctx).2.2⟩

/-- **`HorizonPeriodSumS` from `thm:pitch` alone.** -/
theorem horizonPeriodSum_of_pitchS (hThm : ThmPitch) : HorizonPeriodSumS :=
  horizonPeriodSum_of_geometryS hThm lastHeadGeometryS

/-- **`HorizonMotionS` from the paired projection identity through degree `2p + w`.** -/
theorem horizonMotion_ofS (hPS : HorizonPeriodSumS) : HorizonMotionS := by
  intro p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx f y n hn
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hw := ctx.setting.hw
  have hΔ : PatHead w ((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
      (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) := by
    intro j i a ha
    have hb : a * p + (j : ℕ) ≤ 2 * p + w := by
      have := j.2
      rcases ha with ha | ⟨rfl, hj⟩
      · have : a * p ≤ 1 * p := Nat.mul_le_mul_right p ha
        omega
      · omega
    have := hPS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx i (a * p + j) hb
    rw [show cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û =
      (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
        (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û) by abel] at this
    rwa [coeff_cycApply_X_pow] at this
  have hidem : ∀ S : AnyStrip LambdaField p jtSeries,
      cycProj S.L jtSeries S.û * cycProj S.L jtSeries S.û = cycProj S.L jtSeries S.û := by
    intro S
    obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
    exact cycProj_idem hL (S.û_const_ne hp)
  have hmot : ∀ (S : AnyStrip LambdaField p jtSeries)
      (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
      (l : ℕ), IsVariation D (3 * p) jtSeries ((X : LambdaField⟦X⟧) ^ l) →
      ∃ Err : Matrix (Fin p) (Fin p) LambdaField⟦X⟧, DvdJ 3 Err ∧
        matD (serDer D) (cycProj S.L jtSeries S.û) =
          motMat (cycProj S.L jtSeries S.û) (X ^ l) + Err := by
    intro S D l hD
    obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
    exact cycProj_matD_motionJ hp 3 D hL S.isCycSignal (S.û_const_ne hp) hD
  have hbase : ∀ l, l < p → PatHead w (motSum (cycProj S₁.L jtSeries S₁.û)
      (cycProj S₂.L jtSeries S₂.û) (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û)
      (X ^ l)) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [pow_zero]
      unfold motSum
      rw [motMat_one (hidem S₁) (by
          rw [S₁.cycApply_one hp]; by_cases h : S₁.isInp <;> simp [h]),
        motMat_one (hidem S₂) (by
          rw [S₂.cycApply_one hp]; by_cases h : S₂.isInp <;> simp [h]),
        motMat_one (hidem S₃) (by
          rw [S₃.cycApply_one hp]; by_cases h : S₃.isInp <;> simp [h]),
        motMat_one (hidem S₄) (by
          rw [S₄.cycApply_one hp]; by_cases h : S₄.isInp <;> simp [h])]
      simp only [add_zero, sub_zero]
      exact PatHead.zero
    · obtain ⟨D, hD⟩ := hder_jtSeries_to (3 * p) l hl0
      obtain ⟨E1, hE1, h1⟩ := hmot S₁ D l hD
      obtain ⟨E2, hE2, h2⟩ := hmot S₂ D l hD
      obtain ⟨E3, hE3, h3⟩ := hmot S₃ D l hD
      obtain ⟨E4, hE4, h4⟩ := hmot S₄ D l hD
      have hd := hΔ.matD D
      rw [matD_sub, matD_add, matD_add, h1, h2, h3, h4] at hd
      have e : motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
          (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) (X ^ l) =
          ((motMat (cycProj S₁.L jtSeries S₁.û) (X ^ l) + E1 +
            (motMat (cycProj S₂.L jtSeries S₂.û) (X ^ l) + E2)) -
          (motMat (cycProj S₃.L jtSeries S₃.û) (X ^ l) + E3 +
            (motMat (cycProj S₄.L jtSeries S₄.û) (X ^ l) + E4))) -
          ((E1 + E2) - (E3 + E4)) := by
        unfold motSum; abel
      rw [e]
      exact hd.sub (PatHead.of_dvd (((hE1.add hE2).sub (hE3.add hE4))))
  have hM := motSum_pat_of_basis hp w _ _ _ _ hbase f
  -- the coefficient of the output
  set M := motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
    (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) f with hMdef
  have hnp : n = (n / p) * p + ((⟨n % p, Nat.mod_lt _ hp⟩ : Fin p) : ℕ) := by
    simp only; rw [mul_comm]; exact (Nat.div_add_mod n p).symm
  have ha : n / p ≤ 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred hp]; omega
  rw [hnp, coeff_cycApply]
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hM ⟨n % p, Nat.mod_lt _ hp⟩ i x.1 (by
    rcases Nat.lt_or_ge x.1 2 with h2 | h2
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      have : n / p = 2 := by omega
      have h3 : n = 2 * p + n % p := by
        have := Nat.div_add_mod n p; rw [this] at *; nlinarith
      simp only; omega), zero_mul]

/-- **The mixed identity on the horizon, for `D = P₁ - P₃`, `B = P₁ - P₄`.** -/
theorem mixed_horizonS {r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p)
    (hPS : HorizonPeriodSumS) (hMo : HorizonMotionS)
    (h₁ : HeadData w S₁) (h₂ : HeadData w S₂) (h₃ : HeadData w S₃) (h₄ : HeadData w S₄)
    (X' Y' : LambdaField⟦X⟧) {n : ℕ} (hn : n ≤ 2 * p + w) :
    coeff n (mixErrA (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û)
      (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) X' Y') = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have p1 := strip_cycHom_preserves hp hw S₁ h₁
  have p2 := strip_cycHom_preserves hp hw S₂ h₂
  have p3 := strip_cycHom_preserves hp hw S₃ h₃
  have p4 := strip_cycHom_preserves hp hw S₄ h₄
  refine mixed_modM hp _ _ _ _ p1 p2 p3 p4 ?_ ?_ X' Y' (by omega : n < 2 * p + w + 1)
  · -- the common sum on every input
    intro z m hm
    set N := 2 * p + w + 1 with hN
    set Δ := (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
      (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û) with hΔ
    have hmono : ∀ k : ℕ, ∀ c : LambdaField, coeff m (cycApply Δ (C c * X ^ k)) = 0 := by
      intro k c
      have := hPS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx k m (by omega)
      rw [cycApply_C_mul, coeff_C_mul]
      have e : Δ = cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
          cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û := by rw [hΔ]; abel
      rw [e, this, mul_zero]
    have hpoly : coeff m (cycApply Δ (∑ k ∈ Finset.range N, C (coeff k z) * X ^ k)) = 0 := by
      have hh : cycApply Δ (∑ k ∈ Finset.range N, C (coeff k z) * X ^ k) =
          ∑ k ∈ Finset.range N, cycApply Δ (C (coeff k z) * X ^ k) :=
        map_sum (cycHom Δ) _ _
      rw [hh, map_sum]
      exact Finset.sum_eq_zero fun k _ => hmono k _
    have hdec : ∃ g : LambdaField⟦X⟧, z = (∑ k ∈ Finset.range N, C (coeff k z) * X ^ k) +
        X ^ N * g := by
      have : (X : LambdaField⟦X⟧) ^ N ∣ z - ∑ k ∈ Finset.range N, C (coeff k z) * X ^ k := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro n hn
        rw [map_sub, map_sum]
        simp only [coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hn'; exfalso; exact hn' (Finset.mem_range.mpr hn)
      obtain ⟨g, hg⟩ := this
      exact ⟨g, by rw [← hg]; ring⟩
    obtain ⟨g, hg⟩ := hdec
    have hmem : (X : LambdaField⟦X⟧) ^ N * g ∈ IM LambdaField N :=
      Ideal.mem_span_singleton.mpr ⟨g, rfl⟩
    have htail : cycApply Δ ((X : LambdaField⟦X⟧) ^ N * g) ∈ IM LambdaField N := by
      rw [hΔ, cycApply_sub, cycApply_add, cycApply_add]
      exact Ideal.sub_mem _ (Ideal.add_mem _ (p1 _ hmem) (p2 _ hmem))
        (Ideal.add_mem _ (p3 _ hmem) (p4 _ hmem))
    rw [hg, cycApply_arg_add, map_add, hpoly, zero_add]
    exact (mem_IM.mp htail) m hm
  · intro f y m hm
    exact hMo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx f y m (by omega)

/-- **The mixed identity on the horizon for `Z` and `B₀`.** -/
theorem mixed_horizon_redblueS {r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p)
    (hPS : HorizonPeriodSumS) (hMo : HorizonMotionS)
    (h₁ : HeadData w S₁) (h₂ : HeadData w S₂) (h₃ : HeadData w S₃) (h₄ : HeadData w S₄)
    (X' Y' : LambdaField⟦X⟧) {n : ℕ} (hn : n ≤ 2 * p + w) :
    coeff n (mixErrA (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄) X' Y') = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  unfold redMat blueMat
  rw [mixErrA_mul_phaseMat hp]
  exact mixed_horizonS ctx hw hPS hMo h₁ h₂ h₃ h₄ _ _ hn

/-- **The level skew of `Z` and `B₀`** on a lift context: the entries of each level at inputs
`c, c'` with `c + c' ≡ w - v (mod p)` are negatives of each other, for every level `v ≤ p`. -/
def LevelSkewHorizonS : Prop :=
  ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
      LevelSkew p w (redMat S₁ S₂ S₃) ∧ LevelSkew p w (blueMat S₁ S₂ S₄)

theorem horizonTriple_ofS (hPS : HorizonPeriodSumS) (hMo : HorizonMotionS)
    (hGeo : LastHeadGeometryS) (hSk : LevelSkewHorizonS) : HorizonTripleS := by
  intro p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx τ i j l hijl hτb hτh hsm
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hw := ctx.setting.hw
  obtain ⟨g1, g2, g3, g4⟩ := hGeo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  obtain ⟨hsZ, hsB⟩ := hSk p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hP : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel (redMat S₁ S₂ S₃) v c = 0 := by
    intro v hv c
    refine sLevel_eq_zero_of_reach hp _ (h := h) (fun a ha ha' => ?_) hv c
    exact levelPoly_eq_zero_of_gt (by rw [← ctx.setting.hh]; exact ha) ha'
  have hQ : ∀ v : ℤ, v < -(b : ℤ) → ∀ c, sLevel (blueMat S₁ S₂ S₄) v c = 0 := by
    intro v hv c
    refine sLevel_eq_zero_of_reach hp _ (h := b) (fun a ha ha' => ?_) hv c
    exact levelPoly_eq_zero_of_gt (by rw [← ctx.setting.hb]; exact ha) ha'
  -- the read at representatives `a ≡ x`, `b' ≡ y`
  have aux : ∀ (x y z : ℕ), (x : ℤ) + y + z ≡ (w : ℤ) - τ [ZMOD p] →
      ∀ (a b' n : ℕ), (a : ℤ) ≡ x [ZMOD p] → (b' : ℤ) ≡ y [ZMOD p] →
        (n : ℤ) = a + b' + τ → n ≤ 2 * p + w →
        ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b),
          ysym (sLevel (redMat S₁ S₂ S₃) v) (sLevel (blueMat S₁ S₂ S₄) (τ - v)) x y z = 0 := by
    intro x y z hxyz a b' n ha hb hn hn2
    have hl : (a : ℤ) + b' + z ≡ (w : ℤ) - τ [ZMOD p] :=
      (((ha.add hb).add_right (z : ℤ))).trans hxyz
    have hmix := mixed_horizon_redblueS ctx hw hPS hMo g1 g2 g3 g4 (X ^ a) (X ^ b') hn2
    have key := ysym_sum_of_mixErr hp hP hQ hsZ hsB τ a b' z n hn hl hτb hτh hmix
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
    unfold ysym
    rw [sLevel_congr (redMat S₁ S₂ S₃) v ha.symm, sLevel_congr (redMat S₁ S₂ S₃) v hb.symm,
      sLevel_congr (blueMat S₁ S₂ S₄) (τ - v) ha.symm,
      sLevel_congr (blueMat S₁ S₂ S₄) (τ - v) hb.symm]
  -- the representatives
  have core : ∀ (x y z : ℕ), (x : ℤ) + y + z ≡ (w : ℤ) - τ [ZMOD p] →
      (x : ℤ) ≤ p + w + 1 - τ →
        ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b),
          ysym (sLevel (redMat S₁ S₂ S₃) v) (sLevel (blueMat S₁ S₂ S₄) (τ - v)) x y z = 0 := by
    intro x y z hxyz hx
    have hx0 : x % p ≤ x := Nat.mod_le x p
    have hy0 := Nat.mod_lt y hp
    have hxm : ((x % p : ℕ) : ℤ) ≡ x [ZMOD p] := by
      rw [Int.natCast_mod]; exact Int.mod_modEq _ _
    have hym : ((y % p : ℕ) : ℤ) ≡ y [ZMOD p] := by
      rw [Int.natCast_mod]; exact Int.mod_modEq _ _
    generalize x % p = a0 at hx0 hxm
    generalize y % p = b0 at hy0 hym
    by_cases hs : 0 ≤ (a0 : ℤ) + b0 + τ
    · exact aux x y z hxyz a0 b0 ((a0 : ℤ) + b0 + τ).toNat hxm hym (by omega) (by omega)
    · have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      have hpp : (0 : ℤ) < p := by exact_mod_cast hp
      have hdiv := Int.mul_ediv_add_emod ((a0 : ℤ) + b0 + τ) p
      have hr0 := Int.emod_nonneg ((a0 : ℤ) + b0 + τ) hp'
      have hr1 := Int.emod_lt_of_pos ((a0 : ℤ) + b0 + τ) hpp
      generalize ((a0 : ℤ) + b0 + τ) / p = q' at hdiv
      generalize ((a0 : ℤ) + b0 + τ) % p = r' at hdiv hr0 hr1
      have hq : q' ≤ -1 := by
        by_contra hq
        push_neg at hq
        have : 0 ≤ (p : ℤ) * q' := mul_nonneg hpp.le (by omega)
        omega
      have hk : (((-q').toNat : ℕ) : ℤ) = -q' := Int.toNat_of_nonneg (by omega)
      have hmod : ((a0 + (-q').toNat * p : ℕ) : ℤ) ≡ a0 [ZMOD p] :=
        Int.modEq_iff_dvd.mpr ⟨(q' : ℤ) + 0, by push_cast; rw [hk]; ring⟩
      refine aux x y z hxyz (a0 + (-q').toNat * p) b0 r'.toNat (hmod.trans hxm) hym ?_ ?_
      · rw [Int.toNat_of_nonneg hr0]; push_cast; rw [hk]; linear_combination hdiv
      · omega
  rcases hsm with hi | hj | hl'
  · exact core i j l hijl hi
  · have := core j i l (by rw [show (j : ℤ) + i + l = i + j + l by ring]; exact hijl) hj
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) this
    exact (ysym_swap _ _ i j l).symm
  · have := core l i j (by rw [show (l : ℤ) + i + j = i + j + l by ring]; exact hijl) hl'
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) this
    exact (ysym_rot _ _ i j l).symm

/-- **`LevelSkewHorizonS` from `thm:pitch` and the last-head geometry.** -/
theorem levelSkewHorizon_ofS (hThm : ThmPitch) (hGeo : LastHeadGeometryS) : LevelSkewHorizonS := by
  intro p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hp2 : 2 ≤ p := ctx.setting.hp
  have hp : 0 < p := by omega
  have hw := ctx.setting.hw
  obtain ⟨hχ, hχ', hs⟩ := ctx.base.pair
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
  have d12 : dag (reflect p w hw) (gramU p w)
      (S₁.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        S₂.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) :=
    turnedStrip_L_eq_dag hFc hp2 hw hNF hVF hL1 hL2
      (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero
  have d34 : dag (reflect p w hw) (gramU p w)
      (T₃.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        T₄.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) :=
    turnedStrip_L_eq_dag hHc hp2 hw hNH hVH hL3 hL4
      (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero
  have d43 : dag (reflect p w hw) (gramU p w)
      (T₄.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        T₃.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) := by
    rw [← d34]; exact dag_dag_gram hw _
  have d34' : dag (reflect p w hw) (gramU p w)
      (S₃.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        S₄.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) ∧
      dag (reflect p w hw) (gramU p w)
        (S₄.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
          S₃.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) := by
    rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · rw [e3, e4]; exact ⟨d34, d43⟩
    · rw [e3, e4]; exact ⟨d43, d34⟩
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
  have hW : constantCoeff (jtSeries * (S₁.û * S₂.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  have hW₃ : constantCoeff (jtSeries * (S₃.û * S₄.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₃.û_const_ne hp) (S₄.û_const_ne hp))
  have a12 := adjoint_cycProj (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero hw hH
    (S₁.û_const_ne hp) (S₂.û_const_ne hp) d12
  have a34 := adjoint_cycProj (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero hw hH
    (S₃.û_const_ne hp) (S₄.û_const_ne hp) d34'.1
  have a43 := adjoint_cycProj (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero hw hH
    (S₄.û_const_ne hp) (S₃.û_const_ne hp) d34'.2
  rw [show jtSeries * (S₄.û * S₃.û) = jtSeries * (S₃.û * S₄.û) by ring] at a43
  have hPS := horizonPeriodSum_of_geometryS hThm hGeo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hd : HorizonData w hw S₁ S₂ S₃ S₄ :=
    ⟨(hGeo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx).1,
      (hGeo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.1,
      (hGeo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.2.1,
      (hGeo p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.2.2,
      (turnHead_of_ctxS hThm ctx hw).1, (turnHead_of_ctxS hThm ctx hw).2,
      (chi_equal_of_ctxS ctx).1, (chi_equal_of_ctxS ctx).2.1, (chi_equal_of_ctxS ctx).2.2⟩
  have hprod := cyc_products_headS ctx hw hd
  have ha₁ := S₁.a_ne hp
  have ha₂ := S₂.a_ne hp
  have ha₃ := S₃.a_ne hp
  have ha₄ := S₄.a_ne hp
  have hagree : ∀ n, n ≤ 2 * p + w →
      coeff n (jtSeries * (S₃.û * S₄.û)) =
        (S₁.a * S₂.a / (S₃.a * S₄.a)) * coeff n (jtSeries * (S₁.û * S₂.û)) := by
    intro n hn
    have h1 := hprod n (by omega)
    have e1 : jtSeries * ((C S₁.a * S₁.û) * (C S₂.a * S₂.û)) =
        C (S₁.a * S₂.a) * (jtSeries * (S₁.û * S₂.û)) := by rw [map_mul]; ring
    have e2 : jtSeries * ((C S₃.a * S₃.û) * (C S₄.a * S₄.û)) =
        C (S₃.a * S₄.a) * (jtSeries * (S₃.û * S₄.û)) := by rw [map_mul]; ring
    rw [e1, e2, coeff_C_mul, coeff_C_mul] at h1
    field_simp
    linear_combination (-1 : LambdaField) * h1
  have hE := E_const_of_agree hW hagree
  constructor
  · exact levelSkew_of_adjoint hp hw hW hW₃ hE (fun k n hn => hPS k n hn) a12 a34
  · refine levelSkew_of_adjoint hp hw hW hW₃ hE (fun k n hn => ?_) a12 a43
    have := hPS k n hn
    rw [show cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û - cycProj S₄.L jtSeries S₄.û -
        cycProj S₃.L jtSeries S₃.û = cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û by abel]
    exact this

/-- **`HorizonTripleS` from `thm:pitch` and the last-head geometry.** -/
theorem horizonTriple_of_geometryS (hThm : ThmPitch) (hGeo : LastHeadGeometryS) : HorizonTripleS :=
  horizonTriple_ofS (horizonPeriodSum_of_geometryS hThm hGeo)
    (horizonMotion_ofS (horizonPeriodSum_of_geometryS hThm hGeo)) hGeo
    (levelSkewHorizon_ofS hThm hGeo)

/-- **`HorizonTripleS` from `thm:pitch` alone.** -/
theorem horizonTriple_of_pitchS (hThm : ThmPitch) : HorizonTripleS :=
  horizonTriple_of_geometryS hThm lastHeadGeometryS

end SkewRestorationClock.Domino
