/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedBalanced
import SkewRestorationBash.MixedCalibratedPositiveBirth
import SkewRestorationBash.MixedUnitSelectedStarts

/-!
# The three steps of the balanced branch that the text does not establish

`MixedBirthWindowGate` states the identification of the positive-prime start lists of a
mixed source with its cap, private, head and later segments.  `mixed_coherent_cap_ranks`
proves the rank arithmetic behind the rank difference of a coherent pair.
`MixedUnitFirstProductOrder` states the first-birth order of the scalar units in the intact
coframe product, which is the scalar counterpart of `selected_native_first_product_order`.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction
open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe

/-- Birth-window identification.  For a mixed source on a ribbon outer and a selected positive
prime of span \(B > 0\), the start lists of the two directed readings of the source are the
cap, private, reflected head and later segments of a `MixedSourceBirthWindows`.

The span \(B\) is restricted to \(0 < B \le w\).  `rs:coframe-birth` states only \(B > 0\)
("a fixed connected irreducible prime \(\pi\) of span \(B>0\)"), and `rs:mixed-private`
applies the birth to "the largest span of its active cap factors".  A cap is a board on the
marked window of width \(w\), so an active cap prime has span at most \(w\).  The case
\(B > w\) of the unrestricted claim is dropped: no cap contains such a prime, no sentence of
`rs:mixed-private` uses it, and the seat bounds of the structure would force empty head lists
there. -/
def MixedBirthWindowGate : Prop :=
  ∀ (F : SkewGluing.Diagram) (χ : SkewGluing.Chart), χ.IsSourceMinimal F →
    SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    ∀ {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
      (_ : SelectedCoordinate D hD), 0 < CornerGluing.span D → CornerGluing.span D ≤ χ.ω.width →
      ∃ W : MixedSourceBirthWindows (χ.ω.period : ℤ) (χ.ω.width : ℤ) (CornerGluing.span D : ℤ),
        selectedNativeBirthStarts (hD := hD)
            (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate F)).2) = W.minus ∧
          selectedNativeBirthStarts (hD := hD)
            (SkewRibbonPeriod.toCornerProfile (cellProfile F).2) = W.plus

/-- Rank arithmetic of a coherent pair of caps.  In the reading of case (c) the initial cap
deletes the row \(s\) and the column \(0\) of the head \((R, C)\); in case (d) it replaces the
column \(0\) of its head by \(s\).  With equal head ranks the two caps are square and their
ranks differ by exactly one. -/
theorem mixed_coherent_cap_ranks {R C : Finset ℤ} {s : ℤ} (hsq : R.card = C.card)
    (hs : s ∈ R) (hsC : s ∉ C) (h0 : 0 ∈ C) :
    (R.erase s).card = (C.erase 0).card ∧
      R.card = ((insert s C).erase 0).card ∧ (R.erase s).card + 1 = R.card := by
  have h1 : 0 < R.card := Finset.card_pos.mpr ⟨s, hs⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hs, Finset.card_erase_of_mem h0, hsq]
  · rw [Finset.card_erase_of_mem (Finset.mem_insert.mpr (Or.inr h0)),
      Finset.card_insert_of_notMem hsC, hsq]
    simp
  · rw [Finset.card_erase_of_mem hs]
    omega

attribute [local instance] Classical.propDecidable

/-- The beta diagram of a profile, as read by the coherent coframe. -/
private noncomputable def unitGapBeta {n : ℕ} (P : CornerGluing.Profile n) :=
  profileBetaDiagram (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)

/-- First-birth order of the scalar units in the intact coherent coframe product: for the unit
start lists of two profiles and a minimizing split of total multiplicity \(k\) at degree \(T\),
no earlier coefficient has pole order \(k\) and the coefficient at \(T\) has pole order exactly
\(k\).  The positive-prime version is `selected_native_first_product_order`; for units only the
normal-order transport `birth_parity_product_normal_order` is available. -/
def MixedUnitFirstProductOrder : Prop :=
  ∀ {n m : ℕ} (P : CornerGluing.Profile n) (Q : CornerGluing.Profile m) {k T : ℕ}
    (_ : MixedBirthMinimum
      (coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).sort
      (coframeBirthStartSet (actualBirthPlacement Q) (coherentUnitBirthBlock Q)).sort k T),
    (∀ d < T, coframePoleOrder coherentUnitValuation
        ((coframeOf cohLetters (unitGapBeta P) *
          coframeOf cohLetters (unitGapBeta Q)).coeff d) ≤ k - 1) ∧
      coframePoleOrder coherentUnitValuation
        ((coframeOf cohLetters (unitGapBeta P) *
          coframeOf cohLetters (unitGapBeta Q)).coeff T) = k

end SkewRestorationBash
