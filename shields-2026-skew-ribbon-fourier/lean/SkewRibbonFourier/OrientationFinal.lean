/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Conductor
import SkewRibbonFourier.Counting
import SkewRibbonFourier.Orientation

/-!
# The orientation of two Schur-equal ribbons

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:frequencies`
(`prop:orientation`, `eq:orientation`).

`orientation` is `prop:orientation` for the cut differences `a`, `b` of `SpectralData`: the
descent of `orientation_of_conductor` with `lem:conductor` (`conductor`) supplied.
`orientation_of_eqThroughThree` is the statement for two ribbons agreeing through three parts,
neither equal to nor a reversal of the other: after at most one turn of the second ribbon the cut
differences `a = c - f` and `b = c - f*` satisfy `eq:orientation`; `orientation_of_G_eq` is the
case of equal inventories.  Sorry-free.
-/

namespace SkewRibbonFourier

open SkewRibbonCoarsenings

/-- `prop:orientation` for the cut differences of `SpectralData`. -/
theorem orientation : OrientationStatement :=
  orientation_of_conductor conductor

/-- `prop:orientation` for ribbons: agreement through three parts, `H ≠ F` and `H ≠ F*` give, in the
orientation `(a, b) = (c - f, c - f*)` or the turned one `(c - f*, c - f)`, an integer `d`, `m ≥ 3`
with `N = d m`, `a` supported on `dℤ`, and `b` agreeing off `dℤ` with a nonzero odd function of
least period `d`. -/
theorem orientation_of_eqThroughThree {N : ℕ} [NeZero N] {F H : Finset ℕ} (hF : IsCutSet N F)
    (hH : IsCutSet N H) (h3 : EqThroughThree N F H) (hne : H ≠ F) (hrev : H ≠ revCuts N F) :
    OrientedBy N (vFun N F H) (uFun N F H) ∨ OrientedBy N (uFun N F H) (vFun N F H) :=
  orientation N _ _ (spectralData_of_eqThroughThree hF hH h3)
    ((vFun_ne_zero_iff hF hH).mpr hne) ((uFun_ne_zero_iff hF hH).mpr hrev)

/-- `prop:orientation` for ribbons of equal unsigned inventory. -/
theorem orientation_of_G_eq {N : ℕ} [NeZero N] {F H : Finset ℕ} (hF : IsCutSet N F)
    (hH : IsCutSet N H) (hG : G N F = G N H) (hne : H ≠ F) (hrev : H ≠ revCuts N F) :
    OrientedBy N (vFun N F H) (uFun N F H) ∨ OrientedBy N (uFun N F H) (vFun N F H) :=
  orientation_of_eqThroughThree hF hH (eqThroughThree_of_G_eq hF hH hG) hne hrev

end SkewRibbonFourier
