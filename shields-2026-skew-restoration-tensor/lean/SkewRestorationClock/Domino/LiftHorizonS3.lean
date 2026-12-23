/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LiftHorizonS3.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.HorizonShift
import SkewRestorationClock.Domino.LevelSkewWide
import SkewRestorationClock.Domino.HorizonAssemblyWide
import SkewRestorationClock.Domino.LiftHorizonS2

/-!
# The level skew and the triple identity through signed degree `p + w + 1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`, `eq:level-skew`, `eq:triple`) over `ShiftContext`: `Z` and `B₀`
satisfy `eq:level-skew` at every signed degree `v ≤ p + w + 1`, and `eq:triple` holds when one
representative is at most `p + w + 1 - τ` and the contributing levels `τ + b`, `τ + h` are at most
`p + w + 1`.

* `LevelSkewHorizonW`, `levelSkewHorizon_ofW`: the reflections of `Z` and `B₀`, from `thm:pitch`.
* `HorizonTripleW`, `horizonTriple_ofW`, `horizonTriple_of_pitchW`: the six-term identity in the
  `Z_v`, `(B₀)_u` form with `sLevel`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The reflections of `Z` and `B₀`** through signed degree `p + w + 1`. -/
def LevelSkewHorizonW : Prop :=
  ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
      LevelSkewTo ((p : ℤ) + w + 1) p w (redMat S₁ S₂ S₃) ∧
        LevelSkewTo ((p : ℤ) + w + 1) p w (blueMat S₁ S₂ S₄)

/-- **`eq:triple`** over `ShiftContext`, in the `Z_v`, `(B₀)_u` form. -/
def HorizonTripleW : Prop :=
  ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ (τ : ℤ) (i j l : ℕ), (i : ℤ) + j + l ≡ (w : ℤ) - τ [ZMOD p] →
        τ + b ≤ (p : ℤ) + w + 1 → τ + h ≤ (p : ℤ) + w + 1 →
        ((i : ℤ) ≤ p + w + 1 - τ ∨ (j : ℤ) ≤ p + w + 1 - τ ∨ (l : ℤ) ≤ p + w + 1 - τ) →
        ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b),
          ysym (sLevel (redMat S₁ S₂ S₃) v) (sLevel (blueMat S₁ S₂ S₄) (τ - v)) i j l = 0

theorem levelSkewHorizon_ofW (hThm : ThmPitch) (hGeo : LastHeadGeometryS) : LevelSkewHorizonW := by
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
  · exact levelSkew_of_adjointW hp hw hW hW₃ hE (fun k n hn => hPS k n hn) a12 a34
  · refine levelSkew_of_adjointW hp hw hW hW₃ hE (fun k n hn => ?_) a12 a43
    have := hPS k n hn
    rw [show cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û - cycProj S₄.L jtSeries S₄.û -
        cycProj S₃.L jtSeries S₃.û = cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û by abel]
    exact this

theorem horizonTriple_ofW (hPS : HorizonPeriodSumS) (hMo : HorizonMotionS)
    (hGeo : LastHeadGeometryS) (hSk : LevelSkewHorizonW) : HorizonTripleW := by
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
    have key := ysym_sum_of_mixErrW hp hP hQ hsZ hsB τ a b' z n hn hl hτb hτh hmix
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

/-- **`HorizonTripleW` from `thm:pitch`.** -/
theorem horizonTriple_of_pitchW (hThm : ThmPitch) : HorizonTripleW :=
  horizonTriple_ofW (horizonPeriodSum_of_geometryS hThm lastHeadGeometryS)
    (horizonMotion_ofS (horizonPeriodSum_of_geometryS hThm lastHeadGeometryS)) lastHeadGeometryS
    (levelSkewHorizon_ofW hThm lastHeadGeometryS)

end SkewRestorationClock.Domino
