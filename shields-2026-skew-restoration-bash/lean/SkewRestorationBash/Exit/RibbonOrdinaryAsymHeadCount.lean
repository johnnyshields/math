/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Equal counts make a one-way implication two-way

At a pin the mate's two readings have nonzero residues exactly as many times as the source has live
bits, and every nonzero residue has a nonzero corner.  The counts of nonzero corners and of
nonzero residues are equal, so every nonzero corner has a nonzero residue.
-/

namespace SkewRestorationBash

/-- Two predicates on `Bool` with `a ⇒ b` and equally many solutions agree. -/
theorem bool_pred_eq_of_count (a b : Bool → Prop) [DecidablePred a] [DecidablePred b]
    (hsub : ∀ σ, a σ → b σ)
    (hcard : (Finset.univ.filter b).card ≤ (Finset.univ.filter a).card) :
    ∀ σ, b σ → a σ := by
  have hss : Finset.univ.filter a ⊆ Finset.univ.filter b := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hsub σ hσ
  have heq := Finset.eq_of_subset_of_card_le hss hcard
  intro σ hσ
  have : σ ∈ Finset.univ.filter b := by simpa using hσ
  rw [← heq] at this
  simpa using this

open Classical in
/-- The matrix form: `V σ ≠ 0` implies the corner is nonzero, and the counts agree. -/
theorem corner_ne_zero_iff_residue_ne_zero {K M : Type*} [Zero K] [Zero M]
    (corner : Bool → K) (V : Bool → M) (hsub : ∀ σ, V σ ≠ 0 → corner σ ≠ 0)
    (hcard : (Finset.univ.filter (fun σ => corner σ ≠ 0)).card ≤
      (Finset.univ.filter (fun σ => V σ ≠ 0)).card) (σ : Bool) :
    corner σ ≠ 0 → V σ ≠ 0 := by
  classical
  exact bool_pred_eq_of_count (fun σ => V σ ≠ 0) (fun σ => corner σ ≠ 0) hsub hcard σ

end SkewRestorationBash
