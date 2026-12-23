/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyReach.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.CopyShift
import SkewRestorationClock.Domino.FixedCost

/-!
# `lem:component-copy` at the greatest reach: `LemCopyReach`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Changing the grid» (`lem:fixed-cost`,
last case): "A nonzero greatest entry is therefore simultaneous, and lies in the private interval
since \(U>w\) ... `lem:component-copy` gives \(U\le p+w-2x\)."

`lemCopyReach_of`: `LemCopyReach` from `thm:pitch`, by `component_copy_boundS`.  A nonzero
entry of reach `U` exists (`exists_top_entry`); the vanishing of the nonsimultaneous entries makes
it simultaneous; its row `a` exceeds `w` by the cut of the head data (`L0_cut_zero`).

Sorry-free; `LemHeadCut` is not needed (`w < x` is a hypothesis of `LemCopyReach`).
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The four strips of a `ShiftContext` carry the head data with the cut after `w`. -/
theorem strip_headDataS {r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) :
    HeadData w S₁ ∧ HeadData w S₂ ∧ HeadData w S₃ ∧ HeadData w S₄ := by
  obtain ⟨T₃, T₄, hcan, hor⟩ := ctx.strips
  unfold CanonicalStrips at hcan
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4⟩ := hcan
  have eF : Prof.span PF - 2 * p = w := by rw [ctx.spanF]; omega
  have eH : Prof.span PH - 2 * p = w := by rw [ctx.spanH]; omega
  rw [eF] at h1 h2
  rw [eH] at h3 h4
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h1, h2, h4, h3⟩

/-- **`LemCopyReach` from `thm:pitch`.** -/
theorem lemCopyReach_of (hThm : ThmPitch) : LemCopyReach := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hwx hℓU hvan
  have hs := ctx.setting
  have hsh := hs.shift
  have hp : 0 < p := by have := hsh.hp; omega
  have hxpos := hs.least.1.1
  have hU : 0 < indU S₁ S₂ S₃ S₄ := by omega
  obtain ⟨M, hM, n, hn⟩ := exists_top_entry S₁ S₂ S₃ S₄ hU
  obtain ⟨i, hai, hip, hent, hlev⟩ := sLevel_ne_zero_entry hp hn
  have hM' := hM
  rw [mem_fourOps_iff] at hM'
  have hsim : Simultaneous q w (-(indU S₁ S₂ S₃ S₄ : ℤ)) i := by
    by_contra hs'
    exact hlev (hvan M hM i hs')
  obtain ⟨hbw, hbU⟩ := hsim
  have hHD := strip_headDataS ctx.toShift
  have key : ∀ S : AnyStrip LambdaField p jtSeries, (S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄) →
      M = indOp S S₁ S₂ → indU S₁ S₂ S₃ S₄ + 2 * x ≤ p + w := by
    intro S hSm hMS
    subst hMS
    have hRL := L0_reach_le hp S₁ S₂ S₃ S₄ S hM
    have hext := gauge_extreme _ _ _ (isLower_toep (S.û)⁻¹)
      (isLower_mul (isLower_toep (jtSeries * S.û)) (isLower_toep (normW S₁ S₂)⁻¹)) hRL
      ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩ ⟨i, hip⟩ (by simp; omega)
    have hne : constM S.L ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩ ⟨i, hip⟩ ≠ 0 := by
      have h1 : constM (indOp S S₁ S₂) ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩ ⟨i, hip⟩ ≠ 0 := hent
      rw [constM_indOp, hext] at h1
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    have hHDS : HeadData w S := by
      rcases hSm with rfl | rfl | rfl | rfl
      · exact hHD.1
      · exact hHD.2.1
      · exact hHD.2.2.1
      · exact hHD.2.2.2
    have hwa : w < i - indU S₁ S₂ S₃ S₄ := by
      by_contra hcon
      push Not at hcon
      have hcw : i ≤ w := by
        by_contra h'
        push Not at h'
        exact hne (L0_cut_zero hHDS (x := ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩) (y := ⟨i, hip⟩)
          hcon h')
      omega
    have hsim2 : (i : ℤ) ≡ (indU S₁ S₂ S₃ S₄ : ℤ) [ZMOD q] := by
      have := hbU.add_right (indU S₁ S₂ S₃ S₄ : ℤ)
      simpa using this
    exact component_copy_boundS hThm ctx (Or.inr hwx) (by exact_mod_cast hℓU) hSm
      (a := ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩) (c := ⟨i, hip⟩) (by simp; omega) hne hwa hbw hsim2
  rcases hM' with h | h | h | h
  · exact key S₁ (Or.inl rfl) h
  · exact key S₃ (Or.inr (Or.inr (Or.inl rfl))) h
  · exact key S₄ (Or.inr (Or.inr (Or.inr rfl))) h
  · exact key S₂ (Or.inr (Or.inl rfl)) h

/-- **The greatest reach beyond the head** (`lem:fixed-cost`, second case): a nonzero entry of
reach `U > w` at row `a`, column `c = a + U < p` has `a > w` by the cut of the head data, so
`U ≤ p - w - 2`. -/
theorem lemReachPrivate_of : LemReachPrivate := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hℓw hwU
  have hs := ctx.setting
  have hsh := hs.shift
  have hp : 0 < p := by have := hsh.hp; omega
  have hU : 0 < indU S₁ S₂ S₃ S₄ := by omega
  obtain ⟨M, hM, n, hn⟩ := exists_top_entry S₁ S₂ S₃ S₄ hU
  obtain ⟨i, hai, hip, hent, hlev⟩ := sLevel_ne_zero_entry hp hn
  have hM' := hM
  rw [mem_fourOps_iff] at hM'
  have hHD := strip_headDataS ctx.toShift
  have key : ∀ S : AnyStrip LambdaField p jtSeries, (S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄) →
      M = indOp S S₁ S₂ → indU S₁ S₂ S₃ S₄ + w + 2 ≤ p := by
    intro S hSm hMS
    subst hMS
    have hRL := L0_reach_le hp S₁ S₂ S₃ S₄ S hM
    have hext := gauge_extreme _ _ _ (isLower_toep (S.û)⁻¹)
      (isLower_mul (isLower_toep (jtSeries * S.û)) (isLower_toep (normW S₁ S₂)⁻¹)) hRL
      ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩ ⟨i, hip⟩ (by simp; omega)
    have hne : constM S.L ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩ ⟨i, hip⟩ ≠ 0 := by
      have h1 : constM (indOp S S₁ S₂) ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩ ⟨i, hip⟩ ≠ 0 := hent
      rw [constM_indOp, hext] at h1
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    have hHDS : HeadData w S := by
      rcases hSm with rfl | rfl | rfl | rfl
      · exact hHD.1
      · exact hHD.2.1
      · exact hHD.2.2.1
      · exact hHD.2.2.2
    have hwa : w < i - indU S₁ S₂ S₃ S₄ := by
      by_contra hcon
      push Not at hcon
      exact hne (L0_cut_zero hHDS (x := ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩) (y := ⟨i, hip⟩)
        hcon (by simp only; omega))
    omega
  rcases hM' with h | h | h | h
  · exact key S₁ (Or.inl rfl) h
  · exact key S₃ (Or.inr (Or.inr (Or.inl rfl))) h
  · exact key S₄ (Or.inr (Or.inr (Or.inr rfl))) h
  · exact key S₂ (Or.inr (Or.inl rfl)) h

end SkewRestorationClock.Domino
