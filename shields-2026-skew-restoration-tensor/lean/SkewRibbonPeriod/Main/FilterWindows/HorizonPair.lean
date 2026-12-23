-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonPair.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonPair.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonPair.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HorizonSum

/-!
# The difference of the cap-high equations at two horizons

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:sum-horizon`, `prop:clocks`: "Subtract its high equation from the
`q` equation, whose low data are equal").

Let the return setups `Ru`, `Rl` carry the lists of the source at the horizons `k g` and
`k' g`, `k < k' < L`, and let `yR`, `yLR` be their projections of the readings of the heads of the
first-window coframes.  Then the constant coefficients `X^u`, `Y^u` of the unweighted return
polynomials are the same at both horizons, and so are the weighted ones at `λ = 0`, so the two
constant-coefficient cap-high equations (`horizon_top_identity`) subtract to
`(k' - k) g + (γ - λ)(1 - X^u - Y^u) = 0` for the clocked zeros `𝔇_{k g}(λ) s_S = 0` and
`𝔇_{k' g}(γ) s_S = 0` (`horizon_pair_identity`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset HahnSeries SkewRibbonPeriod

/-- **The difference of the constant coefficients of the cap-high equations at the horizons `k g`
and `k' g`.** -/
theorem horizon_pair_identity {S : Diagram} {g L r k k' : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hk1 : 1 ≤ k) (hkk : k < k') (hkL : k' < L) (lam gam : ℚ)
    (hW : clockDer (k * g) lam (cellProfile S).2.schur = 0)
    (hW' : clockDer (k' * g) gam (cellProfile S).2.schur = 0)
    (Ru Rl : ProjSetup) (hdu : Ru.A.det ≠ 0) (hdl : Rl.A.det ≠ 0) (astar : ℤ)
    (hast : (r : ℤ) < astar)
    (hur : Ru.I₀ ∪ Ru.Z = window (flagI S) (((L * g : ℕ) : ℤ) - (k * g : ℕ))
      ((span S : ℤ) - ((k * g : ℕ) : ℤ)) (((L * g : ℕ) : ℤ) - (k * g : ℕ)))
    (huc : Ru.C₀ ∪ Ru.Z = window (flagC S) (((L * g : ℕ) : ℤ) - (k * g : ℕ))
      ((span S : ℤ) - ((k * g : ℕ) : ℤ)) (((L * g : ℕ) : ℤ) - (k * g : ℕ)))
    (hlr : Rl.I₀ ∪ Rl.Z = (window (flagC S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r)
      ((k * g : ℕ) : ℤ)).map (ProjSetup.refl r))
    (hlc : Rl.C₀ ∪ Rl.Z = (window (flagI S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r)
      ((k * g : ℕ) : ℤ)).map (ProjSetup.refl r))
    (hur' : Ru.I₀ ∪ Ru.Z = window (flagI S) (((L * g : ℕ) : ℤ) - (k' * g : ℕ))
      ((span S : ℤ) - ((k' * g : ℕ) : ℤ)) (((L * g : ℕ) : ℤ) - (k' * g : ℕ)))
    (huc' : Ru.C₀ ∪ Ru.Z = window (flagC S) (((L * g : ℕ) : ℤ) - (k' * g : ℕ))
      ((span S : ℤ) - ((k' * g : ℕ) : ℤ)) (((L * g : ℕ) : ℤ) - (k' * g : ℕ)))
    (hlr' : Rl.I₀ ∪ Rl.Z = (window (flagC S) ((k' * g : ℕ) : ℤ) (((k' * g : ℕ) : ℤ) + r)
      ((k' * g : ℕ) : ℤ)).map (ProjSetup.refl r))
    (hlc' : Rl.C₀ ∪ Rl.Z = (window (flagI S) ((k' * g : ℕ) : ℤ) (((k' * g : ℕ) : ℤ) + r)
      ((k' * g : ℕ) : ℤ)).map (ProjSetup.refl r))
    (yR yLR : ℤ → HahnSeries ℤ LamK)
    (hyR : Ru.IsProj (fun x => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) ((r : ℤ) - x)) yR)
    (hyL : Rl.IsProj (fun x => readNu
      ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) ((r : ℤ) - x)) yLR) :
    ((((k' * g : ℕ) : ℤ) : HahnSeries ℤ LamK) - (((k * g : ℕ) : ℤ) : HahnSeries ℤ LamK)) +
      (((gam : ℚ) : HahnSeries ℤ LamK) - (lam : HahnSeries ℤ LamK)) *
        (1 - PowerSeries.coeff 0 (Ru.numer r yR) - PowerSeries.coeff 0 (Rl.numer r yLR)) = 0 := by
  obtain ⟨x1, y1, hx1, hy1, e1⟩ := horizon_top_identity hSc hPS hspS hr0 hrg hk1
    (by omega) lam hW Ru Rl astar hast hur huc hlr hlc yR yLR hyR hyL
  obtain ⟨x2, y2, hx2, hy2, e2⟩ := horizon_top_identity hSc hPS hspS hr0 hrg (by omega) hkL gam
    hW' Ru Rl astar hast hur' huc' hlr' hlc' yR yLR hyR hyL
  have hx : x2 = x1 := proj_unique Ru hdu hx1 hx2
  have hy : y2 = y1 := proj_unique Rl hdl hy1 hy2
  subst hx hy
  push_cast at e1 e2 ⊢
  linear_combination e1 - e2

end SkewRibbonPeriod.Response
