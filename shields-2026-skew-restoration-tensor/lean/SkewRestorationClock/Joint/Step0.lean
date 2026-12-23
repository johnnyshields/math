/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/Step0.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointAssemble
import SkewRestorationClock.Domino.JointMidZero
import SkewRestorationClock.Domino.JointMidData
import SkewRestorationClock.Joint.IncMid0

/-!
# `lem:joint-transfer` from the two cores, with the pulse zero of the `S` test

`jointStep_of_cores0`: `JointStep` from `JointBlueCore`, `JointMidRead0` and `JointMid0Core`.  The proof
is that of `jointStep_of_cores` with the `S` data `JointMid0` (pulses `0 ≤ i ≤ L + T`).
`lemJointTransfer_of_cores0`: `LemJointTransfer` from `ThmPitch`, `JointBlueCore` and `JointMid0Core`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Joint

theorem jointStep_of_cores0 (hThm : ThmPitch) (hB : JointBlueCore) (hMr : JointMidRead0)
    (hM : JointMid0Core) : JointStep := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx g L hqg hgd hL hreg T hT hLT hhigh
  have hs := ctx.setting
  have hsh := hs.shift
  have hp : 0 < p := by have := hsh.hp; omega
  have hDp : dStar (redMat S₁ S₂ S₃) h q ∣ p := dStar_dvd_p
  have hgp : g ∣ p := hgd.trans hDp
  set D := dStar (redMat S₁ S₂ S₃) h q with hD
  -- the blue test
  have hBper := hB p q g D w h x T L (indU S₁ S₂ S₃ S₄) _ _
    (jointBlue_of_ctx hThm ctx hqg hgd hL hreg hT hLT hhigh)
  -- the midpoint test
  obtain ⟨Rhs, hMid⟩ := hMr p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx g L hqg hgd hL hreg T hT hLT
    hhigh
  have hSper := hM p q g D w h x T L (indU S₁ S₂ S₃ S₄) _ _ Rhs hMid
  -- the red level
  have hZper : ∀ y, ¬ SimEnd g w T y → Lv p (redMat S₁ S₂ S₃) T (y + D) = Lv p (redMat S₁ S₂ S₃) T y := by
    by_cases hTh : (h : ℤ) < T
    · intro y _
      rw [Z_Lv_zeroS ctx.toShift hTh, Z_Lv_zeroS ctx.toShift hTh]
    · push Not at hTh
      have hxact := hs.least.1
      have ha : ((h : ℤ) - T).toNat ≤ L := by omega
      have hreg' : RegularLevel g w (redMat S₁ S₂ S₃) (-T) := by
        have := hreg _ ha
        rwa [show ((((h : ℤ) - T).toNat : ℕ) : ℤ) - h = -T by omega] at this
      have hg1 : ∀ y, ¬ SimEnd g w T y → Lv p (redMat S₁ S₂ S₃) T (y + g) = Lv p (redMat S₁ S₂ S₃) T y :=
        fun y hy => Lv_reg hp hgp hreg' y hy
      obtain ⟨m, hm⟩ := hgd
      have := period_mul_of_period hg1 m
      rw [hm, mul_comm]
      exact this
  -- the four lists from `S`, `Z`, `B₀`
  have hcs := (liftHorizonS_of_pitch hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx.toShift).2.2.2.1
  have hrel : ∀ y : ℤ, Lv p (indOp S₂ S₁ S₂) T y =
      Lv p (indOp S₁ S₁ S₂) T y - Lv p (redMat S₁ S₂ S₃) T y - Lv p (blueMat S₁ S₂ S₄) T y := by
    intro y
    rw [Lv_mod hp (indOp S₂ S₁ S₂) T y, Lv_mod hp (indOp S₁ S₁ S₂) T y,
      Lv_mod hp (redMat S₁ S₂ S₃) T y, Lv_mod hp (blueMat S₁ S₂ S₄) T y]
    set n := (y % (p : ℤ)).toNat
    have := hcs (-T) n (by omega)
    unfold compSum at this
    rw [sLevel_sub, sLevel_sub, sLevel_add] at this
    have e3 := Lv_ct S₁ S₂ S₃ T (n : ℤ)
    have e4 := Lv_ctp S₁ S₂ S₄ T (n : ℤ)
    simp only [Lv, sZ_nat hp] at e3 e4 ⊢
    linear_combination this + e3 + e4
  have hLv : ∀ (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (n : ℕ),
      Lv p M T (n : ℤ) = sLevel M (-T) n := fun M n => by
    unfold Lv; rw [sZ_nat hp]
  -- `C = Lv S₁ T` has period `D`
  have hC : ∀ y, ¬ SimEnd g w T y →
      Lv p (indOp S₁ S₁ S₂) T (y + D) = Lv p (indOp S₁ S₁ S₂) T y := by
    intro y hy
    have eS := hSper y hy
    simp only [Nat.cast_zero, add_zero] at eS
    have eZ := hZper y hy
    have eB := hBper y hy
    simp only [Nat.cast_zero, add_zero] at eB
    have R1 := hrel (y + D)
    have R0 := hrel y
    linear_combination eS + (1 / 2 : LambdaField) * eZ + (1 / 2 : LambdaField) * eB
      - (1 / 2 : LambdaField) * R1 + (1 / 2 : LambdaField) * R0
  have hfour : ∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ y, ¬ SimEnd g w T y →
      Lv p M T (y + D) = Lv p M T y := by
    intro M hM y hy
    rw [mem_fourOps_iff] at hM
    rcases hM with rfl | rfl | rfl | rfl
    · exact hC y hy
    · rw [Lv_ct S₁ S₂ S₃ T (y + D), Lv_ct S₁ S₂ S₃ T y, hC y hy, hZper y hy]
    · rw [Lv_ctp S₁ S₂ S₄ T (y + D), Lv_ctp S₁ S₂ S₄ T y, hC y hy]
      have := hBper y hy
      simp only [Nat.cast_zero, add_zero] at this
      rw [this]
    · rw [hrel (y + D), hrel y, hC y hy, hZper y hy]
      have := hBper y hy
      simp only [Nat.cast_zero, add_zero] at this
      rw [this]
  intro M hM i hi
  have hi' : ¬ SimEnd g w T (i : ℤ) := by
    rintro ⟨h1, h2⟩
    apply hi
    refine ⟨h1, ?_⟩
    have := h2.sub_right T
    simpa [sub_eq_add_neg] using this
  have := hfour M hM (i : ℤ) hi'
  rw [← Nat.cast_add (R := ℤ)] at this
  rwa [hLv, hLv] at this


theorem lemJointTransfer_of_cores0 (hThm : ThmPitch) (hB : JointBlueCore) (hM : JointMid0Core) :
    LemJointTransfer :=
  lemJointTransfer_of_step (jointStep_of_cores0 hThm hB (jointMidRead0_of_ctx hThm) hM)

end SkewRestorationClock.Domino
