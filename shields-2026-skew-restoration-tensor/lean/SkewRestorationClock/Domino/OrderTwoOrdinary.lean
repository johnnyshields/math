/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderTwoOrdinary.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.ChartKind
import SkewRestorationClock.Domino.OrderTwoSeat
import SkewRestorationClock.Domino.CollectiveBase

/-!
# `lem:order-two` for ordinary charts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "In the ordinary case the read domino function distinguishes row
from column after the involution in VV.  A row in HH or column in VV restores the input, the other
two choices the output, by `eq:signals`.  Thus the same label must be restored, impossible."

* `SamePitchReadout`: the readout of `lem:probes` for a domino pair: the two charts are both
  ordinary or both mixed, and in the ordinary case the two source parents have the same seat kind
  (the read domino function is common).  It is proved in `ReadoutDerivation` from the copied
  `SkewMarkedFactor`.
* `LemOrderTwoMixed`: `lem:order-two` for charts of a mixed type.
* `lemOrderTwo_of`: `LemOrderTwo` from `ThmPitch`, `SamePitchReadout` and `LemOrderTwoMixed`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The same-pitch readout of `lem:probes` for a domino pair.**  The charts are both ordinary or
both mixed (`δ_p P ≠ 0` or `= 0`), and in the ordinary case the read domino function is common, so
the two parents restore the same kind of seat (`YDrop`). -/
def SamePitchReadout : Prop :=
  ∀ (p r : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart), DominoBase p r PF PH χ χ' →
    χ.IsSourceMinimal χ.parent →
    (χ.ω.case.IsMixed ↔ χ'.ω.case.IsMixed) ∧
      (¬ χ.ω.case.IsMixed → (YDrop χ.parent p ↔ YDrop χ'.parent p))

/-- **`lem:order-two` for charts of a mixed type.** -/
def LemOrderTwoMixed : Prop :=
  ∀ (p r : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart), DominoBase p r PF PH χ χ' →
    χ.IsSourceMinimal χ.parent → χ.ω.case.IsMixed →
    ∀ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ S₃ S₄ →
      ∀ (K' : Type) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 → (2 : K') ≠ 0 →
        ∀ Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
          OrientedLeading ζ S₁ S₂ S₃ S₄ Z B → blueQ ζ B ≠ 2

/-- **`lem:order-two`** from `thm:pitch`, the readout, and the mixed case. -/
theorem lemOrderTwo_of (hThm : ThmPitch) (hR : SamePitchReadout) (hM : LemOrderTwoMixed) :
    LemOrderTwo := by
  intro p r PF PH χ χ' hb hmin S₁ S₂ S₃ S₄ hA K' _ _ ζ hζ hpK h2 Z B hor hq
  by_cases hmix : χ.ω.case.IsMixed
  · exact hM p r PF PH χ χ' hb hmin hmix S₁ S₂ S₃ S₄ hA K' ζ hζ hpK h2 Z B hor hq
  obtain ⟨hχ, hχ', hs⟩ := hb.pair
  obtain ⟨w, hp2, hw, hNF, hNH, hwid, hwid'⟩ := domino_numerics hχ hχ' hs hb.dom hb.dom'
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hHc := hχ'.1.isConnectedSkew_parent_of hch'
  have hVF := varies_le_two hThm hχ
  have hVH := varies_le_two hThm hχ'
  obtain ⟨hiff, hkind⟩ := hR p r PF PH χ χ' hb hmin
  have hmix' : ¬ χ'.ω.case.IsMixed := fun h => hmix (hiff.mpr h)
  have hsk := lem_skew_domino_of hFc hHc hp2 hw hNF hNH hVF hVH hb.hcF hb.hcH hb.hS hA.1 K' ζ hζ
    hpK
  have hord' : χ'.ω.case = .a ∨ χ'.ω.case = .b := by
    revert hmix'
    cases χ'.ω.case <;> simp [AttachCase.IsMixed]
  have hrot := (yDrop_rotate_iff hHc hχ'.1 hch' hχ'.2 hwid' hp2 hw hNH hVH
    (span_eq_two_of_card_two hb.dom'.1 hb.dom'.2)).1 hord'
  obtain ⟨-, k1, -, k3, k4, -⟩ := hA
  have hk := hkind hmix
  have : NeZero p := ⟨by omega⟩
  obtain ⟨hcase, hboth, -⟩ := hor
  rcases hcase with ⟨hZ, hB⟩ | ⟨hZ, hB⟩
  · subst hZ hB
    have hne := seatKinds_ne_of_order_two hp2 hζ hpK h2 hsk hboth hq
    apply hne
    have : S₁.isInp = true ↔ S₄.isInp = true := k1.trans (hk.trans (hrot.symm.trans k4.symm))
    cases h1 : S₁.isInp <;> cases h4 : S₄.isInp <;> simp_all
  · subst hZ hB
    have e1 : blueMat S₁ S₂ S₄ = redMat S₁ S₂ S₄ := rfl
    have e2 : redMat S₁ S₂ S₃ = blueMat S₁ S₂ S₃ := rfl
    rw [e2] at hq hboth
    rw [e1] at hboth
    have hne := seatKinds_ne_of_order_two hp2 hζ hpK h2 hsk.swap hboth hq
    apply hne
    have : S₁.isInp = true ↔ S₃.isInp = true := k1.trans (hk.trans k3.symm)
    cases h1 : S₁.isInp <;> cases h3 : S₃.isInp <;> simp_all

end SkewRestorationClock.Domino
