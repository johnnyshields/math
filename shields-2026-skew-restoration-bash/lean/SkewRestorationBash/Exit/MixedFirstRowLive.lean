/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceFirstRow
import SkewRestorationBash.Exit.MixedSourceTurnedLive
import SkewRestorationBash.Exit.MixedLiveBase

/-!
# The first row of the live mixed source increment ends at the first cut

Live counterparts of `mixed_c_source_first_row_support` and
`mixed_c_source_turned_first_row_support`: at a live pin the interior window minus the first window
is a first-row tensor whose row vanishes from the first square cut of the pin board on.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The first row of the live mixed source increment ends at the first cut.** -/
theorem mixed_c_source_first_row_support_live {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F) (hFTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = true) {L : ℕ} (hL : 0 < L)
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    ∃ r : Fin (χ.ω.width + 1) → CohField,
      oneTailBand ⟨F, hFTop⟩ χ.ω.period.toNat χ.ω.width j -
          oneTailBand ⟨F, hFTop⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r ∧
      ∀ b : Fin (χ.ω.width + 1), L ≤ b.val → r b = 0 := by
  classical
  obtain ⟨B, g, hB, heq⟩ := mixed_c_source_interior_surgery_any_wrap hχ hW hc hI hph hF hFTop hN hwp hM
    cF hj hjM hbit
  refine ⟨_, heq, fun b hb => ?_⟩
  have hp := board_prefix_counts_of_flags B (fun x => Xw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)
    (fun x => Yw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) hB hsplit
  exact board_first_row_gauge_vanish B g hL hp ⟨b.val, b.isLt⟩ hb


/-- **The first row of the live turned mixed source increment ends at the first cut.** -/
theorem mixed_c_source_turned_first_row_support_live {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F)
    (hGr : (cellProfile (rotate F)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width)
    {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) = true) {L : ℕ} (hL : 0 < L)
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      oneTailBand ⟨rotate F, hGr⟩ χ.ω.period.toNat χ.ω.width k -
          oneTailBand ⟨rotate F, hGr⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y ∧
      ∀ b : Fin (χ.ω.width + 1), L ≤ b.val → y b = 0 := by
  obtain ⟨B, g, hB, heq⟩ := mixed_c_source_turned_surgery_live hχ hW hc hI hph hF hGr hN hwp hM cFr
    hk hkM hbit
  refine ⟨_, heq, fun b hb => ?_⟩
  have hp := board_prefix_counts_of_flags B
    (fun x => Xw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)
    (fun x => Yw (rotate F) ((k * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) hB hsplit
  exact board_first_row_gauge_vanish B g hL hp ⟨b.val, b.isLt⟩ hb

end SkewRestorationBash
