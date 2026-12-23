/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/OriginTau.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonCoarsenings.RibbonExpansion
import SkewRibbonCoarsenings.Normalization
import SkewRibbonAYB.PrivatePeriodDefs

/-!
# The two contrasts of an equal pair of ribbons

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings` (the paragraph
before `prop:private-period`).

For cut sets `S, S'` of weight `N` with equal ribbon Schur functions, the two-block counts agree
(`twoBlockEq_of_ribbon_eq`: the coefficient of `h_p h_{N-p}` is read off `eq:inventory`), so
`c_i + c_{N-i} = d_i + d_{N-i}` on `ℤ/N` (`tau_eq_of_ribbon_eq`).  Hence the contrasts
`a = c - d` and `b = c - d(-·)` are odd with disjoint supports (`contrA_odd`, `contrB_odd`,
`contr_disj`), and `a ≠ 0` when `S' ≠ S`, respectively `b ≠ 0` when `S' ≠ S^*`
(`contrA_ne`, `contrB_ne`).  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings

variable {N : ℕ} {S S' : Finset ℕ}

/-- Equal ribbon Schur functions give equal two-block counts: the coefficient of `h_p h_q`,
`p + q = N`, in `G_S` is `mult N S {p, q}`. -/
theorem twoBlockEq_of_ribbon_eq (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') : TwoBlockEq N S S' := by
  intro p q hp hq hpq
  have hG : G N S = G N S' := (ribbon_eq_iff hn hS hS').mp h
  have := (G_eq_iff_mult hn hS hS').mp hG ⟨{p, q}, by
    intro i hi
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    omega, by simp [hpq]⟩
  exact this

/-- `τ_c = τ_d`: `c_i + c_{N-i} = d_i + d_{N-i}` for the cut words of an equal pair
(`sec:two-readings`, the count for `{i, N-i}`). -/
theorem tau_eq_of_ribbon_eq (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') (x : ZMod N) :
    cutInd N S x + cutInd N S (-x) = cutInd N S' x + cutInd N S' (-x) :=
  tau_eq_of_twoBlockEq hn hS hS' (twoBlockEq_of_ribbon_eq hn hS hS' h) x

/-- The contrast `a = c - d` is odd (the two-block count `c_i + c_{N-i} = d_i + d_{N-i}`). -/
theorem contrA_odd (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') : IsOdd (contrA (cutInd N S) (cutInd N S')) := by
  intro x
  have := tau_eq_of_ribbon_eq hn hS hS' h x
  unfold contrA
  linarith

/-- The contrast `b = c - d(-·)` is odd. -/
theorem contrB_odd (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') : IsOdd (contrB (cutInd N S) (cutInd N S')) := by
  intro x
  have := tau_eq_of_ribbon_eq hn hS hS' h x
  unfold contrB
  rw [neg_neg]
  linarith

/-- `a ≠ 0` when `S' ≠ S`. -/
theorem contrA_ne (hS : IsCutSet N S) (hS' : IsCutSet N S') (hne : S' ≠ S) :
    contrA (cutInd N S) (cutInd N S') ≠ 0 := by
  intro h0
  apply hne
  refine (cutInd_ext hS hS' fun x => ?_).symm
  have := congrFun h0 x
  simp only [contrA, Pi.zero_apply] at this
  linarith

/-- `b ≠ 0` when `S' ≠ S^*`. -/
theorem contrB_ne (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (hne : S' ≠ revCuts N S) : contrB (cutInd N S) (cutInd N S') ≠ 0 := by
  intro h0
  apply hne
  refine cutInd_ext hS' (fun x hx => ?_) fun x => ?_
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Ioo.mp (hS hy)
    exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  · rw [cutInd_revCuts hn hS]
    have := congrFun h0 (-x)
    simp only [contrB, Pi.zero_apply, neg_neg] at this
    linarith

/-- `a` and `b` have disjoint supports. -/
theorem contr_disj (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') (x : ZMod N) :
    contrA (cutInd N S) (cutInd N S') x = 0 ∨ contrB (cutInd N S) (cutInd N S') x = 0 := by
  have := uFun_mul_vFun (tau_eq_of_ribbon_eq hn hS hS' h) x
  change contrB (cutInd N S) (cutInd N S') x * contrA (cutInd N S) (cutInd N S') x = 0 at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inr h1
  · exact Or.inl h1

end SkewRibbonAYB
