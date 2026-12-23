-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/FactorReach.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/FactorReach.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/FactorReach.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Classification.RibbonEdges

/-!
# Factor reversals are paths in the rotation-augmented graph

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal, together with source-minimal domination ...").

`Reach X Y`: two diagrams are joined in `Γ⁺` of their common Schur function.
`factorReversal_reach`: if `β` is obtained from `α` by a finite sequence of ordinary-composition
factor reversals, the ribbons of `α` and `β` are joined in `Γ⁺`.  The proof is by induction on the
construction, in the strengthened form where the reversal acts on the inner factor of a product
with an arbitrary outer; each inner change is a chain of single outer changes at a shifted
nesting, glued by the associativity of the composition product.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

/-- Two diagrams are joined in `Γ⁺` of some Schur function. -/
def Reach (X Y : Diagram) : Prop := ∃ P, AugReach P X Y

theorem Reach.refl {X : Diagram} (h : IsConnectedSkew X) : Reach X X :=
  ⟨cellSchur X, AugReach.refl ⟨h, rfl⟩⟩

theorem Reach.symm {X Y : Diagram} (h : Reach X Y) : Reach Y X :=
  h.elim fun P hP => ⟨P, hP.symm⟩

theorem Reach.trans {X Y Z : Diagram} (h : Reach X Y) (h' : Reach Y Z) : Reach X Z := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  have e : P = P' := hP.right.2.symm.trans hP'.left.2
  subst e
  exact ⟨P, hP.trans hP'⟩

theorem Reach.of_translate {X Y : Diagram} (h : IsConnectedSkew X) (t : ℤ × ℤ)
    (e : Y = translate t X) : Reach X Y :=
  ⟨cellSchur X, AugReach.of_translate ⟨h, rfl⟩ t e⟩

theorem reach_reverse {M : ℕ} (α : Composition M) (hM : 0 < M) :
    Reach (ribbonCells α hM) (ribbonCells α.reverse hM) :=
  ⟨_, reverse_reach α hM⟩

theorem connected_ribbonCells {M : ℕ} (α : Composition M) (hM : 0 < M) :
    IsConnectedSkew (ribbonCells α hM) := profileCells_connected _

theorem reach_of_cuts {M M' : ℕ} (α : Composition M) (α' : Composition M') (hM : 0 < M)
    (hM' : 0 < M') (h : M = M') (hc : properCuts α = properCuts α') :
    Reach (ribbonCells α hM) (ribbonCells α' hM') := by
  obtain ⟨t, ht⟩ := ribbonCells_translate_of_cuts α α' hM hM' h hc
  exact Reach.of_translate (connected_ribbonCells α hM) (t, t) ht

/-- The reversal of the inner factor of a product, reached through the reversals of the outer
factor and of the whole product. -/
theorem reach_inner_reverse {M n : ℕ} (X : Composition M) (α : Composition n) (hM : 0 < M)
    (hn : 0 < n) :
    Reach (ribbonCells (compositionProduct X α) (Nat.mul_pos hM hn))
      (ribbonCells (compositionProduct X α.reverse) (Nat.mul_pos hM hn)) := by
  have hMn := Nat.mul_pos hM hn
  by_cases h1 : n = 1
  · subst h1
    apply reach_of_cuts _ _ hMn hMn rfl
    rw [properCuts_compositionProduct, properCuts_compositionProduct]
    simp only [Nat.mod_one, if_true]
  · have hn2 : 2 ≤ n := by omega
    have hXr : ribbonWord X.blocks = ribbonWord X.reverse.blocks := (ribbonWord_reverse X hM).symm
    have s1 : Reach (ribbonCells (compositionProduct X α) hMn)
        (ribbonCells (compositionProduct X.reverse α) hMn) :=
      ⟨_, outer_reach X X.reverse α hM hn2 hXr hMn⟩
    have s2 := reach_reverse (compositionProduct X.reverse α) hMn
    have hc := properCuts_product_reverse X.reverse α hM hn
    rw [Composition.reverse_reverse] at hc
    have s3 := reach_of_cuts _ _ (by simpa using hMn) hMn rfl hc
    exact (s1.trans s2).trans s3

/-- The reversal relation changes only the inner factor of a product with an arbitrary outer by
paths in `Γ⁺`. -/
theorem inner_reach_of_reversal {n : ℕ} {β β' : Composition n} (h : RibbonFactorReversal β β') :
    ∀ (hn : 0 < n) {M : ℕ} (X : Composition M) (hM : 0 < M),
      Reach (ribbonCells (compositionProduct X β) (Nat.mul_pos hM hn))
        (ribbonCells (compositionProduct X β') (Nat.mul_pos hM hn)) := by
  induction h with
  | refl α =>
    intro hn M X hM
    exact Reach.refl (connected_ribbonCells _ _)
  | reverse α =>
    intro hn M X hM
    exact reach_inner_reverse X α hM hn
  | symm _ ih =>
    intro hn M X hM
    exact (ih hn X hM).symm
  | trans _ _ ih₁ ih₂ =>
    intro hn M X hM
    exact (ih₁ hn X hM).trans (ih₂ hn X hM)
  | @compose m N α α' β β' hm hN d₁ d₂ ih₁ ih₂ =>
    intro hn M X hM
    have hMm : 0 < M * m := Nat.mul_pos hM hm
    have hMmN : 0 < M * m * N := Nat.mul_pos hMm hN
    have hMn : 0 < M * (m * N) := Nat.mul_pos hM hn
    have e : M * (m * N) = M * m * N := (Nat.mul_assoc _ _ _).symm
    have assoc₁ := properCuts_product_assoc X α β hm hN
    have assoc₂ := properCuts_product_assoc X α' β' hm hN
    have l₁ := reach_of_cuts (compositionProduct X (compositionProduct α β))
      (compositionProduct (compositionProduct X α) β) hMn hMmN e assoc₁.symm
    have l₂ := reach_of_cuts (compositionProduct (compositionProduct X α') β')
      (compositionProduct X (compositionProduct α' β')) hMmN hMn e.symm assoc₂
    have hXα : ribbonWord (compositionProduct X α).blocks =
        ribbonWord (compositionProduct X α').blocks :=
      factor_reversal_ribbon_eq (RibbonFactorReversal.compose X X α α' hM hm
        (RibbonFactorReversal.refl X) d₁)
    by_cases hN1 : N = 1
    · subst hN1
      have u₁ := reach_of_cuts (compositionProduct (compositionProduct X α) β)
        (compositionProduct X α) hMmN hMm (Nat.mul_one _)
        (properCuts_product_one_right _ β)
      have u₂ := reach_of_cuts (compositionProduct X α')
        (compositionProduct (compositionProduct X α') β') hMm hMmN (Nat.mul_one _).symm
        (properCuts_product_one_right _ β').symm
      have mid := ih₁ hm X hM
      have hmn : Nat.mul_pos hM hm = hMm := rfl
      exact ((l₁.trans u₁).trans mid).trans (u₂.trans l₂)
    · have hN2 : 2 ≤ N := by omega
      have mid₁ := ih₂ hN (compositionProduct X α) hMm
      have mid₂ : Reach (ribbonCells (compositionProduct (compositionProduct X α) β') hMmN)
          (ribbonCells (compositionProduct (compositionProduct X α') β') hMmN) :=
        ⟨_, outer_reach (compositionProduct X α) (compositionProduct X α') β' hMm hN2 hXα hMmN⟩
      exact (((l₁.trans mid₁).trans mid₂).trans l₂)

end SkewRibbonPeriod
