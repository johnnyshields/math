/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Reduction.CounterpartCorner
import SkewRibbonPeriod.Reduction.CoincidentCoreChain
import SkewRibbonPeriod.Reduction.CounterpartCharge

/-!
# The width lemma at a coincident comparison

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`, `eq:coincident-charge`).

At a nondividing original comparison with a distinguished positive coincident mark, the coincident
source `S` of the frame of the reader satisfies the clauses of the lemma:

* the width of the distinguished mark lies in `2 ≤ u < g`;
* `S` has the height property `𝒫(g, u)` (zero-offset descent to a terminal line, the heights
  recursion) and a low corner below `g`;
* an ordinary original counterpart of period `B g` has width `w` and read-outer offset `θ` with
  `|θ| + u = w`, so `w ≥ u` and `|θ| = w - u` (`eq:coincident-charge`), and both its parent and
  the antitransposed parent have every corner component of span below `g`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- The clauses of `lem:coincident-width` for the original counterpart `ρ` of the source `S`. -/
theorem coincident_counterpart_clauses {n : ℕ} (hJ : JointBelow n) {S P Q : Diagram}
    {χS ρ : Chart} {A B g u m j k L r : ℕ} (hH : HasPHeights S g u)
    (hfr : ReaderFrame S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hPn : P.card = n) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ)) :
    (LowCorner ρ.parent g ∧ LowCorner (antitranspose ρ.parent) g) ∧
      (ρ.ω.IsOrdinary → |readoutOffset ρ.ω| + (u : ℤ) = ρ.ω.width) :=
  ⟨counterpart_lowCorners hH hfr.width_lt hSP hPc hρ hρQ hs,
    fun ho => counterpart_unsigned_charge hJ hfr hSP hPc hPn hρ hρQ hs hper ho⟩

/-- **`lem:coincident-width`** on the coincident source of a nondividing comparison with a
positive coincident mark. -/
theorem coincident_width {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ} (hnd : ¬ c.q ∣ c.p)
    (hcase : CoincidentCase c) (hS : CoincidentSource c S χS A B g u m j k L r) :
    (2 ≤ u ∧ u < g) ∧ (HasPHeights S g u ∧ LowCorner S g) ∧
      (markKind χ.ω = .coincident → IsTransportOf S F → χ'.period = ((B * g : ℕ) : ℤ) →
        (LowCorner χ'.parent g ∧ LowCorner (antitranspose χ'.parent) g) ∧
          (χ'.ω.IsOrdinary → |readoutOffset χ'.ω| + (u : ℤ) = χ'.ω.width)) ∧
      (markKind χ'.ω = .coincident → IsTransportOf S H → χ.period = ((B * g : ℕ) : ℤ) →
        (LowCorner χ.parent g ∧ LowCorner (antitranspose χ.parent) g) ∧
          (χ.ω.IsOrdinary → |readoutOffset χ.ω| + (u : ℤ) = χ.ω.width)) := by
  have hfr := hS.frame
  have hH := coincident_heights coincidentCoreChain c hnd hcase hS
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  refine ⟨⟨hfr.width_two, hfr.width_lt⟩, ⟨hH, lowCorner_of_hasPHeights hH hfr.width_lt⟩,
    fun _ hT hq => ?_, fun _ hT hp => ?_⟩
  · exact coincident_counterpart_clauses c.joint hH hfr hT hFc c.area c.minH.1 c.minH.2.1 c.schur hq
  · exact coincident_counterpart_clauses c.joint hH hfr hT hHc hHn c.minF.1 c.minF.2.1
      c.schur.symm hp

end SkewRibbonPeriod
