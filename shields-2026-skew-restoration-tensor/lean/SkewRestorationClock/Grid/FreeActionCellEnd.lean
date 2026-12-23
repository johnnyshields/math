/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCellEnd.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionCellChild
import SkewRestorationClock.Grid.FreeActionStripEndChart

/-!
# A terminal end or child of any span as a `StripEnd`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`).

`StripEnd.ofTerminal`: the `StripEnd` of a terminal outer `A` (`a = span A`, any `a ≥ 1`, in
particular `a = 1` where no `TermData` exists) over a row strip `ω ∘ R` of span `N > a`, from the
nesting of the selections of the two boards below the span of `ω ∘ A` and the regularity facts of
`cellChild`.  The only derivative input of the earlier `ofCell` (the rank-one congruence of head
blocks) is replaced by hypotheses on the boards.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- **A terminal outer as a `StripEnd`.** -/
noncomputable def StripEnd.ofTerminal {p a N s t : ℕ} {fpr : Lambda} (hf : Prime fpr)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) (hph : ω.HasPhases s t)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMN : span A < N) (ha1 : 1 ≤ span A)
    (hspa : span A = a)
    (hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose A)).2 + 1))
    {cs r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)}
    (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
    (hrS : r.val = Prof.span (cellProfile (ω.compose A)).2)
    (hcs : cs ∉ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
      (castE hSm))
    (hr : r ∉ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
      (castE hSm))
    (hC : (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert cs ((Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
        (castE hSm)))
    (hI : (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert r ((Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
        (castE hSm)))
    (hentc : ∀ x y, FLoc fpr (bdL (ω.compose A) x y))
    (hlocs : LocSeries fpr (Prof.span (cellProfile (ω.compose A)).2) (diagU (ω.compose R)))
    (hα : ∀ k : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1),
      k.val ≤ Prof.span (cellProfile (ω.compose A)).2 → FLoc fpr (bdL (ω.compose R) k r))
    (hφ : FSmall fpr (coeff (Prof.span (cellProfile (ω.compose A)).2)
      (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries))) :
    StripEnd fpr p a := by
  subst hspa
  exact
  { ω := ω, A := A, R := R
    C := cellChild fpr hf hω hp hA hR hspR hMN hcut hSm hrS hcs hr hC hI hentc hlocs hα hφ
    s := s, t := t, N := N
    hω := hω, hp := hp, hf2 := hf2, hph := hph, hA := hA, hR := hR, hspR := hspR, hRrow := hRrow
    ha1 := ha1, haN := hMN, hn := rfl, hU := rfl
    hBm := by unfold cellChild; exact castMat_self _ _ }

end SkewRestorationClock.Grid
