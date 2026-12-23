/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CeilSym.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CeilMain
import SkewRestorationClock.Domino.CeilFeas
import SkewRestorationClock.Domino.CeilTurn
import SkewRestorationClock.Domino.OrderedLead2

/-!
# The long component equals its reflection

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`): "It is common to the four readings since both differences have smaller reach and
the paired sum agrees. ... There is only one component this long.  It is private, coincides with its
reflection".

* `top_Lv_eq`: for `t > max {h, b}` the four individual levels of reach `t` agree (`Z` and `B₀` have
  no level of reach beyond `h`, `b`; the paired sum `C' = C - Z - B₀`).
* `Lv_top_ne_iff`: a level of reach `U` of `indOp S` is nonzero at the entry `(a, c)` iff
  `(L₀)_{a c} ≠ 0`.
* `sym_of_turn`: if `S'` is the turn of `S` on the private part and the reach-`U` levels agree, a
  greatest corner `(a, c)` of `S` with `w < a` and `p < 2 U + 2` has `a + c = p + w`: the reflected
  corner `(w + p - c, w + p - a)` is another greatest corner (`TurnTail`), hence equal
  (`corner_unique`).
* `ceilSymmetric_of`: `CeilSymmetric` from `thm:pitch`.
* `ceiling_of_pitch`: `Ceiling` from `thm:pitch`, `OrderedStep` and `CeilCopy`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem mem_four_of {S₁ S₂ S₃ S₄ S : AnyStrip LambdaField p jtSeries}
    (hSm : S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄) : indOp S S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by
  rcases hSm with rfl | rfl | rfl | rfl <;> simp [fourOps]

/-- A strip's `t = 0` inverse is a padded inverse of the Toeplitz block. -/
theorem strip_padded_toep (S : AnyStrip LambdaField p jtSeries) :
    ∃ C I : Finset (Fin p), IsPaddedInverse (toep p jtSeries) (constM S.L) C I := by
  cases S with
  | inp S => exact ⟨S.C, S.I, SkewRestorationClock.Domino.IsPaddedInverse.constM S.hL⟩
  | out S => exact ⟨S.C, S.I, SkewRestorationClock.Domino.IsPaddedInverse.constM S.hL⟩

/-- Levels of `Z` of reach beyond `h` vanish (the greatest upper reach of `Z` is `h`). -/
theorem Z_Lv_zero {r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) {t : ℤ} (ht : (h : ℤ) < t) (y : ℤ) :
    Lv p (redMat S₁ S₂ S₃) t y = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  unfold Lv sZ
  refine sLevel_eq_zero_of_reach hp _ (h := h) (fun a ha ha' => ?_) (by omega) _
  exact levelPoly_eq_zero_of_gt (by rw [← ctx.setting.hh]; exact ha) ha'

theorem B_Lv_zero {r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) {t : ℤ} (ht : (b : ℤ) < t) (y : ℤ) :
    Lv p (blueMat S₁ S₂ S₄) t y = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  unfold Lv sZ
  refine sLevel_eq_zero_of_reach hp _ (h := b) (fun a ha ha' => ?_) (by omega) _
  exact levelPoly_eq_zero_of_gt (by rw [← ctx.setting.hb]; exact ha) ha'

/-- **The four individual levels of reach `t > max {h, b}` agree.** -/
theorem top_Lv_eq (hPS : HorizonPeriodSum) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) {t : ℤ} (hth : (h : ℤ) < t)
    (htb : (b : ℤ) < t) (y : ℤ) :
    Lv p (indOp S₃ S₁ S₂) t y = Lv p (indOp S₁ S₁ S₂) t y ∧
      Lv p (indOp S₄ S₁ S₂) t y = Lv p (indOp S₁ S₁ S₂) t y ∧
      Lv p (indOp S₂ S₁ S₂) t y = Lv p (indOp S₁ S₁ S₂) t y := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hZ := Z_Lv_zero ctx hth y
  have hB := B_Lv_zero ctx htb y
  have h1 := Lv_ct S₁ S₂ S₃ t y
  have h2 := Lv_ctp S₁ S₂ S₄ t y
  have h3 := Lv_cp hp w S₁ S₂ S₃ S₄ (hPS p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx)
    (t := t) (by omega) y
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hZ, sub_zero]
  · rw [h2, hB, sub_zero]
  · rw [h3, hZ, hB, sub_zero, sub_zero]

/-- A level of reach `U` of `indOp S` is nonzero at `(a, c)` iff the `t = 0` inverse is. -/
theorem Lv_top_ne_iff (S₁ S₂ S₃ S₄ S : AnyStrip LambdaField p jtSeries) (hp : 0 < p)
    (hS : indOp S S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄) {a c : Fin p}
    (hac : (a : ℕ) + indU S₁ S₂ S₃ S₄ = c) :
    Lv p (indOp S S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) (c : ℤ) ≠ 0 ↔ constM S.L a c ≠ 0 := by
  have hRL := L0_reach_le hp S₁ S₂ S₃ S₄ S hS
  have hext := gauge_extreme _ _ _ (isLower_toep (S.û)⁻¹)
    (isLower_mul (isLower_toep (jtSeries * S.û)) (isLower_toep (normW S₁ S₂)⁻¹)) hRL a c hac
  have hlev : Lv p (indOp S S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) (c : ℤ) =
      constM (indOp S S₁ S₂) a c := by
    have h1 : Lv p (indOp S S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) (c : ℤ) =
        sLevel (indOp S S₁ S₂) (-((indU S₁ S₂ S₃ S₄ : ℕ) : ℤ)) (c : ℕ) := by
      unfold Lv
      exact sZ_nat hp _ _ _
    have h2 := sLevel_neg (indOp S S₁ S₂) (a := indU S₁ S₂ S₃ S₄) (i := (c : ℕ)) (by omega) c.2
    have h3 : (⟨(c : ℕ) - indU S₁ S₂ S₃ S₄, by omega⟩ : Fin p) = a := Fin.ext (by simp; omega)
    rw [h1, h2, h3]
    rfl
  rw [hlev, constM_indOp, hext]
  have hd1 : toep p (S.û)⁻¹ a a ≠ 0 := by
    rw [toep_diag, PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (S.û_const_ne hp)
  have hd2 : (toep p (jtSeries * S.û) * toep p (normW S₁ S₂)⁻¹) c c ≠ 0 :=
    right_ne_zero_of_mul (gauge_diag_ne hp S S₁ S₂ a c)
  constructor
  · intro h0 h1
    exact h0 (by rw [h1]; ring)
  · intro h0
    exact mul_ne_zero (mul_ne_zero hd1 h0) hd2

/-- **The corner of a strip equals its reflection** when the turned strip has the same top
levels. -/
theorem sym_of_turn {w : ℕ} (S₁ S₂ S₃ S₄ S S' : AnyStrip LambdaField p jtSeries) (hp : 0 < p)
    (hS : indOp S S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄) (hS' : indOp S' S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄)
    (heq : ∀ y : ℤ, Lv p (indOp S' S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) y =
      Lv p (indOp S S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) y)
    (hturn : TurnTail w S S') {a c : Fin p} (hac : (a : ℕ) + indU S₁ S₂ S₃ S₄ = c)
    (hne : constM S.L a c ≠ 0) (hwa : w < (a : ℕ))
    (hU2 : p < 2 * indU S₁ S₂ S₃ S₄ + 2) : (a : ℕ) + c = p + w := by
  have hne' : constM S'.L a c ≠ 0 := by
    rw [← Lv_top_ne_iff S₁ S₂ S₃ S₄ S' hp hS' hac, heq]
    exact (Lv_top_ne_iff S₁ S₂ S₃ S₄ S hp hS hac).mpr hne
  have hcw : w < (c : ℕ) := by omega
  have hturn' := hturn a c hwa a.2 hcw c.2
  rw [hturn'] at hne'
  obtain ⟨C, I, hL⟩ := strip_padded_toep S
  have hq : ((⟨w + p - c, by omega⟩ : Fin p) : ℕ) + indU S₁ S₂ S₃ S₄ =
      ((⟨w + p - a, by omega⟩ : Fin p) : ℕ) := by
    show w + p - (c : ℕ) + indU S₁ S₂ S₃ S₄ = w + p - (a : ℕ)
    omega
  have := corner_unique hL (R := indU S₁ S₂ S₃ S₄) (L0_reach_le hp S₁ S₂ S₃ S₄ S hS) hq hac hne'
    hne hU2
  have h2 := congrArg Fin.val this
  simp only at h2
  omega

/-- **`CeilSymmetric` from `thm:pitch`.** -/
theorem ceilSymmetric_of (hThm : ThmPitch) : CeilSymmetric := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hgt S hSm a c hac hne hUq hwa hU2
  have hs := ctx.setting
  have hp : 0 < p := by have := hs.hp; omega
  have hhU : (h : ℤ) < indU S₁ S₂ S₃ S₄ := by
    have := hs.depthL1_nonneg
    omega
  have hbU : (b : ℤ) < indU S₁ S₂ S₃ S₄ := by
    have := hs.hbq
    omega
  have hPS := horizonPeriodSum_of_pitch hThm
  have heq := fun y => top_Lv_eq hPS ctx (t := (indU S₁ S₂ S₃ S₄ : ℤ)) hhU hbU y
  obtain ⟨ht12, ht34⟩ := turnTail_of_ctx hThm ctx hs.hw
  have hU2' : p < 2 * indU S₁ S₂ S₃ S₄ + 2 := by omega
  rcases hSm with rfl | rfl | rfl | rfl
  · exact sym_of_turn S S₂ S₃ S₄ S S₂ hp (mem_four_of (Or.inl rfl)) (mem_four_of (Or.inr (Or.inl rfl)))
      (fun y => (heq y).2.2) ht12 hac hne hwa hU2'
  · exact sym_of_turn S₁ S S₃ S₄ S S₁ hp (mem_four_of (Or.inr (Or.inl rfl))) (mem_four_of (Or.inl rfl))
      (fun y => ((heq y).2.2).symm) ht12.symm hac hne hwa hU2'
  · exact sym_of_turn S₁ S₂ S S₄ S S₄ hp (mem_four_of (Or.inr (Or.inr (Or.inl rfl))))
      (mem_four_of (Or.inr (Or.inr (Or.inr rfl))))
      (fun y => by rw [(heq y).2.1, (heq y).1]) ht34 hac hne hwa hU2'
  · exact sym_of_turn S₁ S₂ S₃ S S S₃ hp (mem_four_of (Or.inr (Or.inr (Or.inr rfl))))
      (mem_four_of (Or.inr (Or.inr (Or.inl rfl))))
      (fun y => by rw [(heq y).1, (heq y).2.1]) ht34.symm hac hne hwa hU2'

/-- **`lem:ceiling` from `thm:pitch`, `OrderedStep` and the copy identity.** -/
theorem ceiling_of_pitch (hThm : ThmPitch) (hO : OrderedStep) (hCopy : CeilCopy) : Ceiling :=
  ceiling_of (levelSkewHorizon_of hThm lastHeadGeometry) hO (ceilSymmetric_of hThm) hCopy

end SkewRestorationClock.Domino
