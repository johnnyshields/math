-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/PrivateNormalized.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/PrivateNormalized.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/PrivateNormalized.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.ClockNormalized
import SkewRibbonPeriod.Coincident.Clock.SpliceUnits
import SkewRibbonPeriod.Empty.ExitOne

/-!
# The clock equation on the normalized function of a given profile

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The full gradient gives `δ_{Bg} Q_S / κ(S) = K_c`".

`ClockEquation.normalized_profile` is `ClockEquation.normalized` for a prescribed profile of the
source, with the sorted label sets of the parent in the form `units_eq` reads.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response Finset Contacts

variable {S : Diagram} {B g r : ℕ}

theorem ClockEquation.normalized_profile {n : ℕ} (P : Profile n) (v : ℤ × ℤ)
    (hSv : S = translate v P.cells) (hB : 0 < B * g) (h : ClockEquation S B g r) :
    (fracDer (clockDer (B * g) ((r * g : ℕ) : ℚ))
          (srcF (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)) = 0 ∨
        fracDer (clockDer (B * g) (-((r * g : ℕ) : ℚ)))
          (srcF (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)) = 0 ∨
        fracDer (Response.hallDer (B * g))
          (srcF (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)) = 0) := by
  subst hSv
  have hs : cellSchur (translate v P.cells) = (jtMatrix P.xi P.zeta).det := by
    rw [cellSchur_translate, cellSchur_cells, ← boardDet_profile P]
    unfold boardDet boardMat jtMatrix
    simp only [hh_eq_complete]
  have hne : ∀ k, P.zeta k < P.xi k := fun k => by
    have := P.xi_sub_zeta k; have := P.r_pos k; omega
  have hκ := kappa_ne_zero_profile P
  unfold ClockEquation at h
  rw [hs] at h
  rcases h with h | h | h
  · exact Or.inl (clock_srcF_eq_zero P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti P.zeta_last
      hne (s := B * g) hB ((r * g : ℕ) : ℚ) (P.xi_pos 0) h hκ)
  · exact Or.inr (Or.inl (clock_srcF_eq_zero P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti
      P.zeta_last hne (s := B * g) hB (-((r * g : ℕ) : ℚ)) (P.xi_pos 0) h hκ))
  · exact Or.inr (Or.inr (hall_srcF_eq_zero P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti
      P.zeta_last hne (s := B * g) hB (P.xi_pos 0) h hκ))

theorem cnt_image_eq {n : ℕ} (f : Fin n → ℤ) (hf : Function.Injective f) (x : ℤ) :
    cnt (univ.image f) x = (univ.filter fun i => x ≤ f i).card := by
  unfold cnt
  rw [Finset.filter_image, card_image_of_injective _ hf]

end SkewRibbonPeriod
