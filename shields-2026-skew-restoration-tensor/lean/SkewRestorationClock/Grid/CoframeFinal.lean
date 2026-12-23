/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoframeFinal.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.CoframeBelow
import SkewRestorationClock.Grid.SigmaPort

/-!
# The coframe input for outers shorter than the strip, from the legal mark alone

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
`c_j`, `j > 0`, are independent by the coframe coordinates on a sufficiently long strip".

`coframeOf_of_below` takes `σ_s ≠ 0` as a hypothesis in each read; `sigma_port_ne_zero` proves it
for every legal mark.  `coframeOf_of_long_row` is the coframe input of an outer `A` over a row strip
of length `N` with `span A < N` in both reads, with only the paper's hypotheses on the mark and the
row.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Probes PowerSeries

/-- **The coframe input of an outer shorter than the row strip.**  `c` and `c'` are the coarse
series of the two reads. -/
theorem coframeOf_of_long_row {ω : MarkedInner} {s t s' t' p N N' : ℕ} {R A : Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hA : Prof.span (cellProfile A).2 ≤ N - 1)
    (hph' : ω.rotate.HasPhases s' t')
    (hspR' : span (rotate R) = N') (hRrow' : ∀ i, 1 ≤ i → i ≤ N' → wordY (rotate R) i = 0)
    (hA' : Prof.span (cellProfile (rotate A)).2 ≤ N' - 1) :
    CoframeOf ω R A p := by
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have hRr := isConnectedSkew_rotate hR
  exact coframeOf_of_below (c := PowerSeries.mk fun i =>
      coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (c' := PowerSeries.mk fun i =>
      coeff (i * p + s') (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
        coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    hω hp hf hph hR hspR hRrow (sigma_port_ne_zero hω hp hph hR)
    (fun i => coeff_mk _ _) hA hωr hpr hph' hRr hspR' hRrow'
    (sigma_port_ne_zero hωr hpr hph' hRr) (fun i => coeff_mk _ _) hA'

end SkewRestorationClock.Grid
