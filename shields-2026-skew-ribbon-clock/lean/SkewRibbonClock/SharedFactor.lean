/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.CommonInner
import SkewRibbonAYB.CanonicalDefs

/-!
# Shared factors in a fixed orientation

For `prop:generic-orders` in `sec:generic-orders`, recover the actual common inner from
its weight and cancel its substitution. Unlike `thm:common-inner`, the orientation here
is fixed and the unit is allowed. There is no hypothesis about canonical lists.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings SkewRibbonAYB

variable {N e : ℕ} {F H : Finset ℕ}

/-- The factors are read from the interior of the first block and the joins respectively. -/
theorem SharedInner.cuts (h : SharedInner N F H e) (hN : 0 < N) :
    IsCutSet e (innerCuts e F) ∧ innerCuts e F = innerCuts e H ∧
    IsCutSet (N / e) (outerCuts N e F) ∧ IsCutSet (N / e) (outerCuts N e H) ∧
    F = compCuts (N / e) (outerCuts N e F) e (innerCuts e F) ∧
    H = compCuts (N / e) (outerCuts N e H) e (innerCuts e F) := by
  obtain ⟨he, hen, A, B, E, hA, hB, hE, hf, hg⟩ := h
  have hm := Nat.div_pos (Nat.le_of_dvd hN hen) he
  obtain ⟨eF, aF⟩ := literal_factor_unique he hm hA hE hf
  obtain ⟨eH, bH⟩ := literal_factor_unique he hm hB hE hg
  rw [Nat.div_mul_cancel hen] at aF bH
  rw [← eF, ← eH, ← aF, ← bH]
  exact ⟨hE, rfl, hA, hB, hf, hg⟩

/-- Cancellation of an actual common inner, also for weight one. -/
theorem SharedInner.outer_eq (h : SharedInner N F H e) (hN : 0 < N)
    (hF : IsCutSet N F) (hH : IsCutSet N H) (heq : ribbon N F = ribbon N H) :
    ribbon (N / e) (outerCuts N e F) = ribbon (N / e) (outerCuts N e H) := by
  obtain ⟨hE, _, hA, hB, hf, hg⟩ := h.cuts hN
  have hm := Nat.div_pos (Nat.le_of_dvd hN h.2.1) h.1
  apply (schur_eq_iff_G_eq hm hA hB).mpr
  apply Psi_injective h.1 hE
  rw [← G_compCuts h.1 hA hE, ← G_compCuts h.1 hB hE, ← hf, ← hg, Nat.div_mul_cancel h.2.1]
  exact (schur_eq_iff_G_eq hN hF hH).mp heq

/-- The cut-set definition of a shared weight agrees with a pair of literal products. -/
theorem sharedInner_of_comp {a b t : Rib} (ha : a.Valid) (hb : b.Valid) (ht : t.Valid)
    (hf : (⟨N, F⟩ : Rib) = a.comp t) (hg : (⟨N, H⟩ : Rib) = b.comp t) :
    SharedInner N F H t.w := by
  have h1 : N = a.w * t.w := congrArg Rib.w hf
  have h2 : N = b.w * t.w := congrArg Rib.w hg
  have h3 : N / t.w = a.w := h1 ▸ Nat.mul_div_cancel _ ht.1
  have h4 : N / t.w = b.w := h2 ▸ Nat.mul_div_cancel _ ht.1
  refine ⟨ht.1, ⟨a.w, h1.trans (Nat.mul_comm _ _)⟩, a.c, b.c, t.c, ?_, ?_, ht.2, ?_, ?_⟩
  · rw [h3]; exact ha.2
  · rw [h4]; exact hb.2
  · rw [h3]; exact congrArg Rib.c hf
  · rw [h4]; exact congrArg Rib.c hg

/-- The inner ribbon is unique at a fixed weight, with Schur-equal outers. -/
theorem SharedInner.unique_factor (h : SharedInner N F H e) (hN : 0 < N)
    (hF : IsCutSet N F) (hH : IsCutSet N H) (heq : ribbon N F = ribbon N H) :
    ∃! t : Rib, t.Valid ∧ t.w = e ∧ ∃ a b : Rib, a.Valid ∧ b.Valid ∧
      (⟨N, F⟩ : Rib) = a.comp t ∧ (⟨N, H⟩ : Rib) = b.comp t ∧
        ribbon a.w a.c = ribbon b.w b.c := by
  obtain ⟨hE, _, hA, hB, hf, hg⟩ := h.cuts hN
  have hm := Nat.div_pos (Nat.le_of_dvd hN h.2.1) h.1
  have hmul := (Nat.div_mul_cancel h.2.1).symm
  refine ⟨⟨e, innerCuts e F⟩, ⟨⟨h.1, hE⟩, rfl, ⟨N / e, outerCuts N e F⟩,
    ⟨N / e, outerCuts N e H⟩, ⟨hm, hA⟩, ⟨hm, hB⟩, Rib.ext hmul hf, Rib.ext hmul hg,
    h.outer_eq hN hF hH heq⟩, ?_⟩
  rintro t ⟨ht, hw, a, b, ha, _, hft, _, _⟩
  refine Rib.ext hw ?_
  have hft' : F = compCuts a.w a.c t.w t.c := congrArg Rib.c hft
  have hu := (literal_factor_unique ht.1 ha.1 ha.2 ht.2 hft').1
  rw [hw] at hu
  exact hu

end SkewRibbonClock
