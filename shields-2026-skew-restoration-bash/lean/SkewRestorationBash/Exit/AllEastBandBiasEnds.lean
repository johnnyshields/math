/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastBandBias
import SkewRestorationBash.Exit.SpanBalancedOfOccupancy

/-!
# The bias at the terminal span, from stationarity of the forward occupancy

`all_east_band_bias` is conditional on `hSpanDBalanced`, equal cap multiplicities at every selected
prime of top raw at least `d` other than the terminal prime.  By `cap_mult_eq_of_occupancy_ends`
that premise follows from `hStationary`: the forward reading of the mate carries the same number of
placed copies of each such prime, at the offset equal to its span, at the last grid site as at the
first.

**Conditional on `hStationary`, and not a delivered closer.**  Nothing in the tree proves it for a
prime other than the terminal one.  The proof for the terminal prime is the monotonicity of its
occupancy along the grid, from the interior, first-edge and last-edge equations at the offset `d`;
the premise asks for the same stationarity at the other primes.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 6400000 in
/-- **The bias at the terminal span, conditional on `hStationary`.**
Superseded for the exit: `all_east_private_input`. -/
theorem all_east_band_bias_of_stationary {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ)
    (hStationary : ∀ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU →
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP), χ.ω.width - c.val ≤ cS.top.val →
        CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
        occCount (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (CornerGluing.span P)
          (CornerGluing.cellSchur P hP.1) χ.ω.width (span χ.D) =
        occCount (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (CornerGluing.span P)
          (CornerGluing.cellSchur P hP.1) χ.ω.width 0) :
    ∃ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU ∧
      ∀ (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
        (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
            noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
              (χ.ω.width + 1)) 0 ⟨χ.ω.width - c.val, by omega⟩ =
          capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
            (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard
            ⟨χ.ω.width - c.val, by omega⟩ := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  refine all_east_band_bias hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE ?_
  intro c U hU hspec hd₀ hd₁ P hP cS hge hne rK rL K' L' hK hK' hL hL'
  exact cap_mult_eq_of_occupancy_ends hH hNH hd₀ hd₁ hN hM hwp (P := P) (hP := hP)
    (hStationary c U hU hspec P hP cS hge hne) hK hK' hL hL'

end SkewRestorationBash
