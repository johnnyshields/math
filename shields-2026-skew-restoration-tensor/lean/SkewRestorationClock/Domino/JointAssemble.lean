/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/JointAssemble.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointRead

/-!
# `lem:joint-transfer` from the two tests

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "At reach `T` the red difference vanishes above `h`, and otherwise
`h - T ≤ U - T ≤ L` gives its regularity.  The four individuals are `S + (±Z ± B₀)/2` with all four
choices of signs by the common sum.  This completes the descent."

* `JointMidRead`: the data of the `S` test (`JointMid`) for the lists of a `SubgroupContext`
  (the reading of `eq:midpoint`; a named input).
* `jointStep_of_cores`: `JointStep` from `JointBlueCore`, `JointMidRead`, `JointMidCore`.  `Z_{-T}`
  is regular at `g` (period `d_*` since `g ∣ d_*`) or zero; `C, C̃, C̃', C'` are
  `S ± (Z + B₀)/2`, `S ± (Z - B₀)/2` by the vanishing of the compensated sum.

Sorry-free; conditional on the named inputs.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The `S` test data of a `SubgroupContext`** (the midpoint reading): the lists `F a = Z_{a-h}`,
`A a = S_{-T-a}`, `S = (C + C')/2`, and a right side `Rhs`. -/
def JointMidRead : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ g L : ℕ, q ∣ g → g ∣ dStar (redMat S₁ S₂ S₃) h q →
        (L : ℤ) ≤ (p : ℤ) + w + 1 + h →
        (∀ a : ℕ, a ≤ L → RegularLevel g w (redMat S₁ S₂ S₃) ((a : ℤ) - h)) →
        ∀ T : ℤ, 1 - (dStar (redMat S₁ S₂ S₃) h q : ℤ) ≤ T →
          max (indU S₁ S₂ S₃ S₄ : ℤ) (max ((h + x : ℕ) : ℤ) (2 * g - 1)) ≤ L + T →
          (∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ T' : ℤ, T < T' →
            PeriodOutsideSim g (dStar (redMat S₁ S₂ S₃) h q) w M (-T')) →
          ∃ Rhs : ℤ → ℤ → LambdaField,
            JointMid p q g (dStar (redMat S₁ S₂ S₃) h q) w h x T L (indU S₁ S₂ S₃ S₄)
              (fun a y => Lv p (redMat S₁ S₂ S₃) ((h : ℤ) - a) y)
              (fun a y => (Lv p (indOp S₁ S₁ S₂) (T + a) y + Lv p (indOp S₂ S₁ S₂) (T + a) y) / 2)
              Rhs

/-- A list with period `g` outside the simultaneous `g`-ends has period `D = m g` there. -/
theorem period_mul_of_period {g w : ℕ} {f : ℤ → LambdaField} {t : ℤ}
    (h : ∀ y, ¬ SimEnd g w t y → f (y + g) = f y) (m : ℕ) :
    ∀ y, ¬ SimEnd g w t y → f (y + (m * g : ℕ)) = f y := by
  induction m with
  | zero => intro y _; simp
  | succ m ih =>
    intro y hy
    have e : y + ((m + 1) * g : ℕ) = (y + (m * g : ℕ)) + g := by push_cast; ring
    have hy' : ¬ SimEnd g w t (y + (m * g : ℕ)) := by
      rintro ⟨h1, h2⟩
      apply hy
      have hg : (y : ℤ) + ((m * g : ℕ) : ℤ) ≡ y [ZMOD g] := by
        have : ((m * g : ℕ) : ℤ) ≡ 0 [ZMOD g] := by
          rw [Int.modEq_zero_iff_dvd]; exact ⟨m, by push_cast; ring⟩
        simpa using (Int.ModEq.refl y).add this
      exact ⟨hg.symm.trans h1, hg.symm.trans h2⟩
    rw [e, h _ hy', ih y hy]

/-- **`lem:joint-transfer`'s per-reach step from the two tests.** -/
theorem jointStep_of_cores (hThm : ThmPitch) (hB : JointBlueCore) (hMr : JointMidRead)
    (hM : JointMidCore) : JointStep := by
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

end SkewRestorationClock.Domino
