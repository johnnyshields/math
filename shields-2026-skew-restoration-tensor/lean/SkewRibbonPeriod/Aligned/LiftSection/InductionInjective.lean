-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/InductionInjective.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/InductionInjective.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/InductionInjective.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.WindowCompose

/-!
# A connected skew diagram is determined by its beta lists

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`), at the level of the beta lists.

Two connected skew diagrams with the same upper and lower beta lists are translates of each other
(`exists_translate_of_lists_eq`).  The lists are read in the normalized frame, so translation is
the only freedom.  This upgrades a list identity to a literal diagram identity up to translation.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- Two strictly decreasing functions with the same image are equal. -/
theorem strictAnti_eq_of_image_eq {m : ℕ} {f g : Fin m → ℤ} (hf : StrictAnti f)
    (hg : StrictAnti g) (h : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hc : (Finset.univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ hf.injective]; simp
  have hf' : ∀ i, f i = (Finset.univ.image f).orderEmbOfFin hc (Fin.rev i) := by
    intro i
    have := Finset.orderEmbOfFin_unique hc (f := fun j => f (Fin.rev j))
      (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun a b hab => hf (Fin.rev_lt_rev.2 hab))
    have h2 := congrFun this (Fin.rev i)
    simpa using h2
  have hg' : ∀ i, g i = (Finset.univ.image f).orderEmbOfFin hc (Fin.rev i) := by
    intro i
    have := Finset.orderEmbOfFin_unique hc (f := fun j => g (Fin.rev j))
      (fun j => by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun a b hab => hg (Fin.rev_lt_rev.2 hab))
    have h2 := congrFun this (Fin.rev i)
    simpa using h2
  funext i
  rw [hf', hg']

/-- Profiles with the same beta-list images are equal. -/
theorem anyProfile_eq_of_image_eq (A B : AnyProfile)
    (hX : Finset.univ.image A.2.xi = Finset.univ.image B.2.xi)
    (hY : Finset.univ.image A.2.zeta = Finset.univ.image B.2.zeta) : A = B := by
  obtain ⟨n, P⟩ := A
  obtain ⟨n', P'⟩ := B
  have hc : ∀ {m} (Q : Profile m), (Finset.univ.image Q.xi).card = m + 1 := by
    intro m Q
    rw [Finset.card_image_of_injective _ Q.xi_strictAnti.injective]; simp
  have hn : n = n' := by
    have := (hc P).symm.trans ((congrArg Finset.card hX).trans (hc P'))
    omega
  subst hn
  rw [Profile.eq_of_beta_eq
    (strictAnti_eq_of_image_eq P.xi_strictAnti P'.xi_strictAnti hX)
    (strictAnti_eq_of_image_eq P.zeta_strictAnti P'.zeta_strictAnti hY)]

/-- **Beta lists determine a connected skew diagram up to translation.** -/
theorem exists_translate_of_lists_eq {D D' : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (hX : betaX D = betaX D') (hY : betaY D = betaY D') :
    ∃ v, D' = translate v D :=
  exists_translate_of_cellProfile_eq hD hD' (anyProfile_eq_of_image_eq _ _ hX hY)

end SkewRibbonPeriod
