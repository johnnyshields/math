/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMateCapInclusions
import SkewRestorationBash.Exit.StraightHeadCentralDet

/-!
# Feasibility heights of a board

A board of the physical raw matrix has a nonsingular square submatrix of a lower triangular matrix,
so its sorted matching is feasible (`OrdinaryGapBoard.feasible`): the \(i\)-th column flag is at
most the \(i\)-th row flag.  Hence at every content \(k\) at most as many row flags as column flags
lie at or below \(k\), which is the nonnegativity of the diagonal height of its flag lists
(`hZ`, `hL`, `hR` of `mixed_mark_flags_of_cap_moves`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewRibbonPeriod (height)

/-- Row flags at or below a threshold are matched by at least as many column flags. -/
theorem board_prefix_card_le {w : ℕ} (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (k : ℤ) :
    (B.rows.filter fun i => (i.val : ℤ) ≤ k).card ≤ (B.cols.filter fun i => (i.val : ℤ) ≤ k).card := by
  classical
  have hr : (B.rows.filter fun i => (i.val : ℤ) ≤ k).card =
      (Finset.univ.filter fun a : Fin B.rank => ((B.rowEmb a).val : ℤ) ≤ k).card := by
    symm
    apply Finset.card_bij (fun a _ => B.rowEmb a)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨(B.rowIso a).property, ha⟩
    · intro a _ b _ h
      exact B.rowEmb.injective h
    · intro x hx
      simp only [Finset.mem_filter] at hx
      refine ⟨B.rowIso.symm ⟨x, hx.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : B.rowEmb (B.rowIso.symm ⟨x, hx.1⟩) = x := by
          simp [OrdinaryGapBoard.rowEmb]
        rw [this]; exact hx.2
      · simp [OrdinaryGapBoard.rowEmb]
  have hc : (B.cols.filter fun i => (i.val : ℤ) ≤ k).card =
      (Finset.univ.filter fun a : Fin B.rank => ((B.colEmb a).val : ℤ) ≤ k).card := by
    symm
    apply Finset.card_bij (fun a _ => B.colEmb a)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨(B.colIso a).property, ha⟩
    · intro a _ b _ h
      exact B.colEmb.injective h
    · intro x hx
      simp only [Finset.mem_filter] at hx
      refine ⟨B.colIso.symm ⟨x, hx.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : B.colEmb (B.colIso.symm ⟨x, hx.1⟩) = x := by
          simp [OrdinaryGapBoard.colEmb]
        rw [this]; exact hx.2
      · simp [OrdinaryGapBoard.colEmb]
  rw [hr, hc]
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  have := B.feasible a
  exact le_trans (by exact_mod_cast this) ha

/-- **Feasibility of a board's flag lists:** the diagonal height of its flags is nonnegative at
every content. -/
theorem board_height_nonneg {w : ℕ} (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (k : ℤ) :
    0 ≤ height (B.rows.image fun i => (i.val : ℤ)) (B.cols.image fun i => (i.val : ℤ)) k := by
  classical
  have hinj : Function.Injective (fun i : Fin (w + 1) => (i.val : ℤ)) :=
    fun a b h => Fin.ext (by exact_mod_cast (show (a.val : ℤ) = b.val from h))
  have e : ∀ S : Finset (Fin (w + 1)),
      ((S.image fun i => (i.val : ℤ)).filter (· ≤ k)).card =
        (S.filter fun i => (i.val : ℤ) ≤ k).card := by
    intro S
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  unfold height
  rw [e, e]
  have := board_prefix_card_le B k
  omega

end SkewRestorationBash
