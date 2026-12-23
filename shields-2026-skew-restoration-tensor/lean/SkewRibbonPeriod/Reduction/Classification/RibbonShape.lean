-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/RibbonShape.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/RibbonShape.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/RibbonShape.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Classification.RibbonCuts

/-!
# A ribbon is determined by its weight and its cut set

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal ...").

`RibbonShape X M C`: `X` has exactly one cell on each content `0, …, M - 1`, and the cell of
content `k + 1` lies one row above the cell of content `k` exactly when `M - 1 - k ∈ C`.
`RibbonShape.exists_translate`: two diagrams with one shape are translates of each other.
`ribbonShape_ribbonCells`: the ribbon of a composition `α` has shape `(M, properCuts α)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

/-- One cell on each content `0, …, M - 1`, with the row step at content `k` determined by
whether `M - 1 - k` is a cut. -/
def RibbonShape (X : Diagram) (M : ℕ) (C : Finset ℕ) : Prop :=
  (∀ x ∈ X, 0 ≤ content x ∧ content x < M) ∧
  (∀ k : ℕ, k < M → ∃ a : ℤ, (a, a + k) ∈ X) ∧
  (∀ (a a' : ℤ) (k : ℕ), (a, a + k) ∈ X → (a', a' + k) ∈ X → a = a') ∧
  (∀ (a : ℤ) (k : ℕ), (a, a + k) ∈ X → k + 1 < M →
    (a - (if M - 1 - k ∈ C then 1 else 0),
      a - (if M - 1 - k ∈ C then 1 else 0) + ((k + 1 : ℕ) : ℤ)) ∈ X)

theorem RibbonShape.exists_translate {X Y : Diagram} {M : ℕ} {C : Finset ℕ} (hM : 0 < M)
    (hX : RibbonShape X M C) (hY : RibbonShape Y M C) : ∃ t : ℤ, Y = translate (t, t) X := by
  obtain ⟨hXa, hXb, hXc, hXd⟩ := hX
  obtain ⟨hYa, hYb, hYc, hYd⟩ := hY
  obtain ⟨x0, hx0⟩ := hXb 0 hM
  obtain ⟨y0, hy0⟩ := hYb 0 hM
  refine ⟨y0 - x0, ?_⟩
  have key : ∀ k : ℕ, k < M → ∀ a : ℤ, (a, a + k) ∈ X → (a + (y0 - x0), a + (y0 - x0) + k) ∈ Y := by
    intro k
    induction k with
    | zero =>
      intro _ a ha
      have : a = x0 := hXc a x0 0 (by simpa using ha) (by simpa using hx0)
      subst this
      simpa using hy0
    | succ k ih =>
      intro hk a ha
      obtain ⟨a0, ha0⟩ := hXb k (by omega)
      have h1 := hXd a0 k ha0 hk
      have h2 : a = a0 - (if M - 1 - k ∈ C then 1 else 0) := by
        refine hXc _ _ (k + 1) ?_ h1
        simpa using ha
      have h3 := hYd _ k (ih (by omega) a0 ha0) hk
      rw [h2]
      convert h3 using 2 <;> push_cast <;> ring
  ext y
  rw [mem_translate]
  obtain ⟨i, j⟩ := y
  simp only [Prod.mk_sub_mk]
  constructor
  · intro hy
    obtain ⟨hc0, hc1⟩ := hYa _ hy
    simp only [content] at hc0 hc1
    obtain ⟨a, ha⟩ := hXb (j - i).toNat (by omega)
    have hk := key (j - i).toNat (by omega) a ha
    have hj : j = i + ((j - i).toNat : ℤ) := by omega
    have := hYc i (a + (y0 - x0)) (j - i).toNat (by rw [← hj]; exact hy) hk
    have hia : i - (y0 - x0) = a := by omega
    rw [hia]
    convert ha using 1
    ext <;> simp <;> omega
  · intro hy
    obtain ⟨hc0, hc1⟩ := hXa _ hy
    simp only [content] at hc0 hc1
    have hj : j - (y0 - x0) = (i - (y0 - x0)) + ((j - i).toNat : ℤ) := by omega
    rw [hj] at hy
    have := key (j - i).toNat (by omega) _ hy
    convert this using 2 <;> omega

end SkewRibbonPeriod
