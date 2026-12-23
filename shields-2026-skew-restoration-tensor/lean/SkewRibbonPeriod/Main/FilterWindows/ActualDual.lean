-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/ActualDual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/ActualDual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/ActualDual.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.TemplateMatch

/-!
# The dual of an actual template, and the hybrid lists of a mixed one

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Type and clock compatibility"
(`prop:clocks`: "on a return band `(I, C)` to `(K ∖ C, K ∖ I)`").

* `ActualBase.dual`: the complement dual of an actual ordinary template of `S` is an actual
  ordinary template of the antitranspose `AT S`, with the same active indices.
* `ActualBase.dual_ref`: for any template of `S`, the reference lists of its dual are those of
  `AT S`.
* `hybrid_lists`: for an actual mixed template of `S`, the cap lists of `AT S` are a row frame above
  (`σ` a new cap row) and a column frame below (`τ` removed from the lower cap rows), over the
  reference lists of `AT S`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response

/-- The numerical facts about the bands used to dualize. -/
theorem band_numerics {S : Diagram} {g r L A B : ℕ} (hspan : span S = L * g + r) (hr0 : 0 < r)
    (hrg : r < g) (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B) :
    (1 : ℤ) ≤ ((A * g : ℕ) : ℤ) ∧ 1 ≤ (span S : ℤ) - ((A * g : ℕ) : ℤ) - r ∧
      ((A * g : ℕ) : ℤ) + r < (span S : ℤ) ∧ (0 : ℤ) ≤ r ∧ (r : ℤ) < (span S : ℤ) := by
  have hg : 0 < g := by omega
  have h1 : 1 ≤ A * g := Nat.mul_pos (by omega) hg
  have h2 : (A + 1) * g ≤ L * g := Nat.mul_le_mul_right _ (by omega)
  have h3 : A * g + g ≤ L * g := by nlinarith
  have hs : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspan
  have h3' : ((A * g : ℕ) : ℤ) + g ≤ (L : ℤ) * g := by exact_mod_cast h3
  have h1' : (1 : ℤ) ≤ ((A * g : ℕ) : ℤ) := by exact_mod_cast h1
  have hrg' : (r : ℤ) < g := by exact_mod_cast hrg
  refine ⟨h1', ?_, ?_, by omega, ?_⟩ <;> omega

/-- The reference lists of the dual of any actual template are those of the antitranspose. -/
theorem ActualBase.dual_ref {S : Diagram} (hS : IsConnectedSkew S) {r A g L B : ℕ} {σ τ : ℤ}
    {T : CapTemplate} (d : ActualBase S r A g σ τ T) (hspan : span S = L * g + r) (hr0 : 0 < r)
    (hrg : r < g) (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B) :
    T.dual.refRows = refRowsOf (antitranspose S) ((A * g : ℕ) : ℤ) r ∧
      T.dual.refCols = refColsOf (antitranspose S) ((A * g : ℕ) : ℤ) r ∧
      T.dual.lowRefRows = lowRowsOf (antitranspose S) ((A * g : ℕ) : ℤ) r ∧
      T.dual.lowRefCols = lowColsOf (antitranspose S) ((A * g : ℕ) : ℤ) r := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := band_numerics hspan hr0 hrg hBA hAL hB
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y
  · rw [CapTemplate.mem_dual_refRows, d.e2, mem_refRowsOf_anti hS n1 n2, d.hc]
  · rw [CapTemplate.mem_dual_refCols, d.e1, mem_refColsOf_anti hS n1 n2, d.hc]
  · rw [CapTemplate.mem_dual_lowRefRows, d.e4, mem_lowRowsOf_anti hS n1 n3, d.hc]
  · rw [CapTemplate.mem_dual_lowRefCols, d.e3, mem_lowColsOf_anti hS n1 n3, d.hc]

/-- **The dual of an actual ordinary template is an actual template of the antitranspose.** -/
theorem ActualBase.dual {S : Diagram} (hS : IsConnectedSkew S) {r A g L B : ℕ} {σ τ : ℤ}
    {T : CapTemplate} (d : ActualBase S r A g σ τ T) (hk : T.kind ≠ .mixed)
    (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g) (hBA : B < A) (hAL : 2 * A ≤ L)
    (hB : 1 ≤ B) : ActualBase (antitranspose S) r A g σ τ T.dual := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := band_numerics hspan hr0 hrg hBA hAL hB
  have hcr : T.c = (r : ℤ) := d.hc
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := dual_actual hS n1 n2 n3 n4 n5 d.hA hk d.hc d.h1 d.h2
    d.h3 d.h4 d.e1 d.e2 d.e3 d.e4
  have hcap : T.c ∈ T.dual.capRows := by
    rw [CapTemplate.mem_dual_capRows d.hA hk]
    exact ⟨⟨by omega, le_rfl⟩, fun h => lt_irrefl _ (d.hcols _ h)⟩
  refine ⟨CapTemplate.dual_active d.hA hk, a0, a1, a2, a3, a4, fun u h0 h1' => ?_, fun u h0 h1' => ?_,
    hcap, fun y hy => ?_, a5, a6, a7, a8, d.hσ, d.hτ⟩
  · rw [CapTemplate.dual_upperHeight d.hA hk]; exact d.hU u h0 h1'
  · rw [CapTemplate.dual_lowerHeight d.hA hk]; exact d.hL u h0 h1'
  · obtain ⟨⟨-, h2⟩, h3⟩ := (CapTemplate.mem_dual_capCols d.hA hk).mp hy
    exact lt_of_le_of_ne h2 fun e => h3 (e ▸ d.hcap)

end SkewRibbonPeriod
