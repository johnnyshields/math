/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoframeBelow.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.CoarseDet
import SkewRestorationClock.Grid.CoarseIndependence
import SkewRestorationClock.Probes.CoframeRow

/-!
# The coframe input for outers of span below the strip length

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
`c_j`, `j > 0`, are independent by the coframe coordinates on a sufficiently long strip".

For a legal mark `ω` with phases `(s, t)`, `σ_s ≠ 0` and a row strip `R` of length `N`,
`coframe_read` gives the padded inverse of the coarse square of every profile of span `≤ N - 1` at
the coarse letters of the row strip `ω ∘ R` (`Strip.coarse_aeval_injective` and
`exists_paddedInverse_of_aeval`).  `coframeOf_of_below` assembles the coframe input `CoframeOf` of
an outer `A` from the two reads.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Probes PowerSeries

/-- **One read: the coarse padded inverse of every profile of span `≤ N - 1`.** -/
theorem coframe_read {ω : MarkedInner} {s t p N : ℕ} {R : Diagram} {c : LambdaField⟦X⟧}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    {n : ℕ} (P : Profile n) (hP : Prof.span P ≤ N - 1) :
    ∃ L : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span P) c) L
        (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P)) := by
  have h0 : coeff 0 c = 1 := by
    rw [hHc 0]; simp [div_self hσ]
  exact exists_paddedInverse_of_aeval P h0 hP
    (coarse_aeval_injective hω hp hf hph hR hspR hRrow hσ hHc)

/-- **The coframe input for an outer `A` of span below the strip length, both reads.** -/
theorem coframeOf_of_below {ω : MarkedInner} {s t s' t' p N N' : ℕ} {R A : Diagram}
    {c c' : LambdaField⟦X⟧}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hA : Prof.span (cellProfile A).2 ≤ N - 1)
    (hω' : ω.rotate.IsLegal) (hp' : ω.rotate.period = p) (hph' : ω.rotate.HasPhases s' t')
    (hR' : IsConnectedSkew (rotate R)) (hspR' : span (rotate R) = N')
    (hRrow' : ∀ i, 1 ≤ i → i ≤ N' → wordY (rotate R) i = 0)
    (hσ' : coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i c' = coeff (i * p + s')
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    (hA' : Prof.span (cellProfile (rotate A)).2 ≤ N' - 1) :
    CoframeOf ω R A p :=
  ⟨s, t, s', t', c, c', hph, hph', hσ, hσ', hHc, hHc',
    coframe_read hω hp hf hph hR hspR hRrow hσ hHc _ hA,
    coframe_read hω' hp' hf hph' hR' hspR' hRrow' hσ' hHc' _ hA'⟩

end SkewRestorationClock.Grid
