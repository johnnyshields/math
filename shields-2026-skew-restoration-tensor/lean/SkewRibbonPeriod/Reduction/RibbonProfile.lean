-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RibbonProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RibbonProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RibbonProfile.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.LineEntryI

/-!
# The profile of a ribbon

Formalizes the row-layer reading used in `shields-2026-skew-ribbon-period.tex`, section
"Reduction of the original comparison" (`sec:reduction`, `prop:line-entry`(iii)): a ribbon has
adjacent overlaps of exactly one cell, i.e. all gaps (overlaps minus one) are zero.

`ribbon_profile`: a connected diagram with empty interior has profile `(r_i; 0, …, 0)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem profile_xi_zero_eq {n : ℕ} (P : Profile n) :
    P.xi 0 = (∑ i, (P.r i : ℤ)) - ∑ j, (P.g j : ℤ) := by
  unfold Profile.xi Profile.zeta
  rw [Fin.sum_univ_succ]
  have : ∀ k : Fin n, (if (0 : Fin (n + 1)).val ≤ k.val then ((P.r k.succ : ℤ) - P.g k) else 0) =
      (P.r k.succ : ℤ) - P.g k := by intro k; simp
  simp only [this, Finset.sum_sub_distrib]
  ring

theorem ribbon_profile {D : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅) :
    ∃ (n : ℕ) (P : Profile n), cellProfile D = ⟨n, P⟩ ∧ (∀ j, P.g j = 0) := by
  obtain ⟨n, P, v, hv⟩ := hD.exists_profile
  have hPc : cellProfile D = ⟨n, P⟩ := cellProfile_of_eq_translate hv
  refine ⟨n, P, hPc, ?_⟩
  have h1 := (interior_eq_empty_iff_card_eq_span hD.1).1 hI
  have hcard : D.card = P.cells.card := by
    rw [hv, SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)]
  have hspan : span D = span P.cells := by rw [hv]; exact span_translate v
  rw [hcard, hspan] at h1
  have h2 : ((P.cells.card : ℕ) : ℤ) = ((span P.cells : ℕ) : ℤ) := by exact_mod_cast h1
  rw [Profile.card_cells, Profile.span_cells, profile_xi_zero_eq] at h2
  push_cast at h2
  have hsum : ∑ j, (P.g j : ℤ) = 0 := by linarith
  intro j
  have : ∀ k ∈ Finset.univ, (0 : ℤ) ≤ (P.g k : ℤ) := fun k _ => by positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg this).1 hsum j (Finset.mem_univ j)
  exact_mod_cast this

end SkewRibbonPeriod
