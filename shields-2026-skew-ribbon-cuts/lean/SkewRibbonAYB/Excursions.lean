/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/Excursions.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.Descent
import SkewRibbonAYB.ExcursionsInner

/-!
# Recovering a common inner factor

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`lem:excursion-coefficient`, `lem:complementary-lengths`, `thm:common-inner`).

Ribbons are carried by cut sets `F, H` of weight `N` (`SkewRibbonCoarsenings.IsCutSet`) and the
cut words are `cutInd N F`, `cutInd N H`.  `PrivateData` unpacks the conclusion of
`prop:private-period` (`PrivatePeriodConclusion`, with `H` the aligned mate).  `PrimitiveMod T M`
is primitivity modulo `T`, `shiftCount S w M` is `D_M(w)` computed in the cut set `S`: all proper
partial sums of a primitive multiset are off `TℤN`, where the common word of `F` and `H`
coincides, so counting in `F` is counting in the common word.  `ComplementaryLengths` is the
assertion `𝒟(T,P)`.  The input `prop:private-period` enters `common_inner` as the hypothesis
`PrivatePeriodHyp`.  The three items of the section are proved in `ExcursionsCoefficient`
(`excursion_coefficient`), `ExcursionsLengths` (`complementary_lengths_base`,
`complementary_lengths_step`) and, with the iteration `ExcursionsInner.exists_stop`, here
(`common_inner`).  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-! ### The common inner factor -/

/-- The conclusion of `prop:private-period` for equal ribbons: for connected ribbons `F, H` of
weight `N` with equal unsigned inventories, neither a translate nor a rotation of the other,
the private-period description holds for `F` and `H` or for `F` and `H*` (the aligned mate). -/
def PrivatePeriodHyp : Prop :=
  ∀ (N : ℕ) (F H : Finset ℕ), 0 < N → IsCutSet N F → IsCutSet N H → G N F = G N H →
    H ≠ F → H ≠ revCuts N F →
    PrivatePeriodConclusion N F H ∨ PrivatePeriodConclusion N F (revCuts N H)

/-- `thm:common-inner`, taking `prop:private-period` as the hypothesis `hpp`.  The aligned mate `H'`
is `H` or its reversal according to `hpp`; the iteration `T = ℓ → P → ⋯ → p`
(`exists_stop`, with `excursion_coefficient` and `complementary_lengths_*`) ends at a divisor `T`
of `p` off whose grid the common word is `T`-periodic, and `inner_of_private` reads off the
literal factors and the equality `G δ = G ζ` through the projection `π_T`. -/
theorem common_inner (hpp : PrivatePeriodHyp) : CommonInnerStatement := by
  intro N F H hF hH hG hHF hHrev
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      subst h0
      have h1 : F = ∅ := Finset.subset_empty.mp (fun x hx => by
        have := Finset.mem_Ioo.mp (hF hx); omega)
      have h2 : H = ∅ := Finset.subset_empty.mp (fun x hx => by
        have := Finset.mem_Ioo.mp (hH hx); omega)
      exact hHF (h2.trans h1.symm)
    · exact h0
  rcases hpp N F H hN hF hH hG hHF hHrev with h | h
  · obtain ⟨p, ℓ, hp, B, hd⟩ := privatePeriodWords_iff.mp h
    obtain ⟨m, q, A, Z, E, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      inner_of_private hN hF hH hG hd
    exact ⟨H, Or.inl rfl, m, q, A, Z, E, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · obtain ⟨p, ℓ, hp, B, hd⟩ := privatePeriodWords_iff.mp h
    have hH' : IsCutSet N (revCuts N H) := revCuts_isCutSet hH
    have hG' : G N F = G N (revCuts N H) := hG.trans (G_rev N hH).symm
    obtain ⟨m, q, A, Z, E, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      inner_of_private hN hF hH' hG' hd
    exact ⟨revCuts N H, Or.inr rfl, m, q, A, Z, E, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end SkewRibbonAYB
