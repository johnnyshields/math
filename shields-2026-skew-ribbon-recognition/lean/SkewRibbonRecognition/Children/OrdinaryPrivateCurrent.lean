/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.FiniteResponseClosures
import SkewRibbonRecognition.Children.OrdinaryWrappedTargets

/-!
# The ordinary negative-shift private gate

Formalizes the private indices of `ph:first-response` in
`shields-2026-skew-ribbon-recognition.tex`, including the empty finer.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- Negative shift makes both outside inputs and both opposite inputs private, with the two
shifted targets still strictly inside the period. The empty finer has negative shift. -/
theorem ordinary_negative_active_private_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .a) (hp : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hδ : L.δ < 0)
    (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    let r := L.μ.period
    let v : ℤ := L.μ.width
    let ε := v - s - t
    p.val < r ∧ g.val < r ∧
      (v < p.val + ε ∧ p.val + ε < r) ∧ (v < g.val + ε ∧ g.val + ε < r) ∧
      (v < p.val - L.δ ∧ p.val - L.δ < r) ∧ (v < g.val - L.δ ∧ g.val - L.δ < r) := by
  dsimp only
  have hpv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
  have hgv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
  have hrz := L.legal.period_toNat_cast
  have hpz : (p.val.toNat : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : (g.val.toNat : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hline := active_line_branchH hb hcur hc hp σ p g hne
  rw [hpz, hgz, hrz] at hline
  have htarget : p.val - L.δ < L.μ.period ∧ g.val - L.δ < L.μ.period := by
    rcases hp with ⟨hW, hs, ht⟩ | ⟨hW, hph⟩
    · simp only [hs, ht] at hline
      have hw : L.μ.width = 0 := emptyWidth hW
      omega
    · exact ordinary_active_targets_lt hb hcur hW hc hph σ
        ((ordinary_response_closure_of_current hb hcur hc (Or.inr ⟨hW, hph⟩)).1 σ) p g hne
  omega

end SkewRibbonRecognition
