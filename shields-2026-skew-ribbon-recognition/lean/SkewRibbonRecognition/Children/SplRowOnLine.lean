/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.SplLinePrivateCtx
import SkewRibbonRecognition.Cofaces.ToepMixedUnique
import SkewRibbonRecognition.Cofaces.ToepMixedConv

/-!
# The row on the weight line, from privacy of its active partners

`MixedRowOnLine L s t σ (inr a)` says every nonzero entry `∂_j F₁(a)` of the row of `a` has
`a + j = s + r + δ + t`.  `activeOnLine_private_ctx` gives the line at a private active pair; so if
every nonzero partner `j = inr b` of the row is private, the row is on the line
(`mixedRowOnLine_of_private_partners`).  The hypothesis is about every partner of the row, not
only the one active pair of `MixedRowsOnLine`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

theorem mixedRowOnLine_of_private_partners {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData}
    (hAc : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → ActivationStatement L)
    (hb : BranchCtx n F H χ ψ L) (hc : L.μ.case = .d) (hw : 0 < L.w) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a : OutsideG L.μ.E L.μ.width)
    (hpartners : ∀ j : OutIn L, partialField (inFine L j)
        (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr a)) ≠ 0 →
      ∃ b : OutsideG L.μ.E L.μ.width, j = Sum.inr b ∧ PrivateMixed L.μ L.δ a.val b.val) :
    MixedRowOnLine L s t σ (Sum.inr a) := by
  intro j hj
  obtain ⟨b, rfl, hpr⟩ := hpartners j hj
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ) := by
    rcases hph with ⟨h0, -, -⟩ | ⟨-, h⟩
    · exact absurd h0 (Finset.nonempty_iff_ne_empty.mp hW)
    · exact h
  have hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0 := by
    intro h0
    apply hj
    have := firstMatrix_mixed_fine hc hph σ hσ (Sum.inr a) (Sum.inr b)
    rw [this] at h0
    exact (map_eq_zero_iff _ (fineMap L).injective).mp h0
  have hAct : ActiveGGAt L s t a.val b.val := by
    refine ⟨σ, ?_, a, b, rfl, rfl, ?_⟩
    · simpa using hσ
    · simpa using hne
  have hl := activeOnLine_private_ctx (fun n F H χ ψ L hb => (hAc n F H χ ψ L hb).2.1)
    (fun n F H χ ψ L hb => (hAc n F H χ ψ L hb).1) n F H χ ψ L s t a.val b.val hb hc hw hph0 hAct hpr
  have hwl : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hper : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have ha0 : ((a.val.toNat : ℕ) : ℤ) = a.val :=
    Int.toNat_of_nonneg (by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1; omega)
  have hb0 : ((b.val.toNat : ℕ) : ℤ) = b.val :=
    Int.toNat_of_nonneg (by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1; omega)
  simp only [inPos, Sum.elim_inr]
  rw [ha0, hb0, hper]
  omega

end SkewRibbonRecognition
