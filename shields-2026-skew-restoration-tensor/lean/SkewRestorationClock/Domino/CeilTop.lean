/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CeilTop.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedBridge1

/-!
# The greatest individual reach: `lem:ordered-step` at `T = U`

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`): "At `T = U` the hypothesis of `lem:ordered-step` holds without any upper bound on
the other entries.  Thus a greatest corner has simultaneous ends by the missing-end zeros."

* `depthL1_nonneg`: in a lift context `L₁ ≥ 0`, so `U ≤ U + h + L₁` and the second hypothesis of
  `OrderedStep` holds at `T = U` (`indU_le_indU_add`).
* `top_regular`: given `OrderedStep`, all four individual levels of reach `U` are regular.
* `exists_top_entry`: if `U > 0` some one of the four matrices has a nonzero level `-U`.
* `top_entry_simultaneous`: if `U ≥ q`, every nonzero entry of a level of reach `U` of the four
  individual matrices has input `≡ w` and output `≡ 0 (mod q)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- `q ∣ p` and `q < p` give `2 q ≤ p`. -/
theorem two_mul_le_of_dvd_lt {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hqd : q ∣ p) : 2 * q ≤ p := by
  obtain ⟨m, rfl⟩ := hqd
  have hm : 2 ≤ m := by
    by_contra h
    have : m ≤ 1 := by omega
    interval_cases m <;> omega
  nlinarith

/-- In a lift context the active shift `x` satisfies `x + h < p` and `0 < x`. -/
theorem LiftSetting.chosen_lt {p w q h b x : ℕ} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (hs : LiftSetting p w q h b x S₁ S₂ S₃ S₄) : 0 < x ∧ x < p ∧ q ∣ x ∧ x + h < p := by
  obtain ⟨hx0, hxp, hne⟩ := hs.chosen.1
  obtain ⟨hqx, hxh⟩ := hs.shiftMult x hx0 hxp hne
  exact ⟨hx0, hxp, hqx, hxh⟩

/-- **`L₁ ≥ 0`**. -/
theorem LiftSetting.depthL1_nonneg {p w q h b x : ℕ}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (hs : LiftSetting p w q h b x S₁ S₂ S₃ S₄) : 0 ≤ depthL1 p w q h b x := by
  obtain ⟨hx0, hxp, hqx, hxh⟩ := hs.chosen_lt
  have h2 := two_mul_le_of_dvd_lt (by have := hs.hq; omega) hs.hqp hs.hqd
  have := hs.hq
  unfold depthL1
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> omega

/-- **`U ≤ U + h + L₁`**: the second hypothesis of `OrderedStep` at `T = U`. -/
theorem indU_le_indU_add {p w q h b x : ℕ} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (hs : LiftSetting p w q h b x S₁ S₂ S₃ S₄) :
    (indU S₁ S₂ S₃ S₄ : ℤ) ≤ ((indU S₁ S₂ S₃ S₄ : ℕ) : ℤ) + h + depthL1 p w q h b x := by
  have := hs.depthL1_nonneg
  omega

/-- A level of reach above `U` is regular for the four individual matrices (it is zero). -/
theorem regular_above_indU (hp : 0 < p) (q w : ℕ) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : M ∈ fourOps S₁ S₂ S₃ S₄) {a : ℕ}
    (ha : indU S₁ S₂ S₃ S₄ < a) : RegularLevel q w M (-(a : ℤ)) := by
  intro i _
  have h0 : ∀ n : ℕ, sLevel M (-(a : ℤ)) n = 0 := fun n => by
    rw [sLevel_eq_sZ hp]
    exact Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hM (t := a) (by exact_mod_cast ha) n
  rw [h0, h0]

/-- **`lem:ordered-step` at `T = U`**: given `OrderedStep`, every individual level of reach `U`
is regular. -/
theorem top_regular (hO : OrderedStep) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) :
    ∀ M ∈ fourOps S₁ S₂ S₃ S₄, RegularLevel q w M (-(indU S₁ S₂ S₃ S₄ : ℤ)) := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  exact hO p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx (indU S₁ S₂ S₃ S₄)
    (fun M hM a ha _ => regular_above_indU hp q w S₁ S₂ S₃ S₄ hM ha)
    (indU_le_indU_add ctx.setting)

/-- Some individual matrix attains the greatest reach `U` when `U > 0`. -/
theorem exists_top_matrix (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : 0 < indU S₁ S₂ S₃ S₄) :
    ∃ M ∈ fourOps S₁ S₂ S₃ S₄, indReach M = indU S₁ S₂ S₃ S₄ := by
  unfold indU at hU ⊢
  generalize fourOps S₁ S₂ S₃ S₄ = l at hU ⊢
  induction l with
  | nil => simp at hU
  | cons a l ih =>
    simp only [List.foldr_cons] at hU ⊢
    by_cases h : indReach a ≥ List.foldr (fun M m => max (indReach M) m) 0 l
    · exact ⟨a, List.mem_cons_self, by rw [max_eq_left h]⟩
    · have h' : List.foldr (fun M m => max (indReach M) m) 0 l > indReach a := by omega
      rw [max_eq_right h'.le] at hU ⊢
      obtain ⟨M, hM, hMe⟩ := ih hU
      exact ⟨M, List.mem_cons_of_mem _ hM, hMe⟩

/-- **A nonzero entry of reach `U`**: when `U > 0`, some individual matrix has a nonzero signed
level `-U`. -/
theorem exists_top_entry (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : 0 < indU S₁ S₂ S₃ S₄) :
    ∃ M ∈ fourOps S₁ S₂ S₃ S₄, ∃ n : ℕ, sLevel M (-(indU S₁ S₂ S₃ S₄ : ℤ)) n ≠ 0 := by
  classical
  obtain ⟨M, hM, hMe⟩ := exists_top_matrix S₁ S₂ S₃ S₄ hU
  refine ⟨M, hM, ?_⟩
  have hne : Nat.findGreatest (fun a => ∃ j, sLevel M (-(a : ℤ)) j ≠ 0) (p - 1) ≠ 0 := by
    unfold indReach at hMe
    rw [hMe]; exact hU.ne'
  have := Nat.findGreatest_of_ne_zero (P := fun a => ∃ j, sLevel M (-(a : ℤ)) j ≠ 0) rfl hne
  unfold indReach at hMe
  rw [hMe] at this
  exact this

/-- **A greatest corner has simultaneous ends** (missing-end zeros): if `U ≥ q`, every nonzero
entry of reach `U` of the four individual matrices has input `≡ w` and output `≡ 0 (mod q)`. -/
theorem top_entry_simultaneous (hO : OrderedStep) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    (hUq : q ≤ indU S₁ S₂ S₃ S₄) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hM : M ∈ fourOps S₁ S₂ S₃ S₄) (n : ℕ)
    (hn : sLevel M (-(indU S₁ S₂ S₃ S₄ : ℤ)) n ≠ 0) :
    (n : ℤ) ≡ w [ZMOD q] ∧ (n : ℤ) ≡ (indU S₁ S₂ S₃ S₄ : ℤ) [ZMOD q] := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  by_contra hcon
  apply hn
  rw [sLevel_eq_sZ hp]
  exact Lv_vanish hp ctx.setting.hqd (by have := ctx.setting.hq; omega)
    (t := (indU S₁ S₂ S₃ S₄ : ℤ)) (by exact_mod_cast hUq) (top_regular hO ctx M hM) (n : ℤ) hcon

end SkewRestorationClock.Domino
