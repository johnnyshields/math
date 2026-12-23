-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionGoodSupport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionGoodSupport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionGoodSupport.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTopGood

/-!
# Positive budget forces positive degree

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, equation
`rt:principal-pivot-budget`): a polynomial of positive weight `K` has no constant term, so every
monomial has `|ν| ≥ 1` and its coefficient lies in `A · C^{-K} · O_A`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp

variable {F : Type*} [Field F] {O : Subring F} {A C : F} {K : ℕ} {p : MvPolynomial ℕ F}

theorem GoodAt.one_le_degree (h : GoodAt O A C K p) (hK : 0 < K) :
    ∀ ν ∈ p.support, 1 ≤ ν.degree := by
  intro ν hν
  have hw := h.1 ν (MvPolynomial.mem_support_iff.mp hν)
  by_contra hlt
  have h0 : ν.degree = 0 := by omega
  have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).mp h0
  subst this
  simp at hw
  omega

theorem GoodAt.coeff_mem (h : GoodAt O A C K p) (hK : 0 < K) (hA : A ∈ O) (ν : ℕ →₀ ℕ) :
    ∃ y ∈ O, p.coeff ν = A * (C ^ K)⁻¹ * y := by
  by_cases hc : p.coeff ν = 0
  · exact ⟨0, O.zero_mem, by simp [hc]⟩
  obtain ⟨y, hy, he⟩ := h.2 ν
  have h1 := h.one_le_degree hK ν (MvPolynomial.mem_support_iff.mpr hc)
  refine ⟨A ^ (ν.degree - 1) * y, O.mul_mem (O.pow_mem hA _) hy, ?_⟩
  rw [he]
  obtain ⟨m, hm⟩ : ∃ m, ν.degree = m + 1 := ⟨ν.degree - 1, by omega⟩
  rw [hm]; simp [pow_succ]; ring

end SkewRibbonRecognition
