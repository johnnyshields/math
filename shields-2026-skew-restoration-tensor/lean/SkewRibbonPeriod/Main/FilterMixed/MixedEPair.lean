-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEPair.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEPair.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEPair.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedEEnds
import SkewRibbonPeriod.Main.FilterWindows.QReturn

/-!
# The Hall identity for the return setups of a template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `eq:cap-high`) and section "Type and clock compatibility"
(`prop:clocks`: "for mixed/mixed charts the genuine relation is `T_R + T_L = 1`").

`pair_windows`: the return sets `I₀ ∪ Z_R`, `C₀ ∪ Z_R` of a template whose core is the strict part
of the reference lists at `q = B g` are the windows of `S` at the horizon `q`, upper and (reflected)
lower.  `mixed_hall_sum` is `horizon_top_identity_hall` for return setups carrying them: the
constant coefficients of the numerators of the projections of the readings of the first-window
coframes have sum exactly `1`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- The return sets of a template whose core is the strict part of the lists at `q = B g` are the
windows of the source at the horizon `q`. -/
theorem pair_windows {S : Diagram} {g L r B : ℕ} (hspS : span S = L * g + r)
    (T : CapTemplate) (hc : T.c = r)
    (a1 : refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a2 : refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (a3 : lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a4 : lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀) :
    T.I₀ ∪ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) =
        window (flagI S) (((L * g : ℕ) : ℤ) - (B * g : ℕ)) ((span S : ℤ) - ((B * g : ℕ) : ℤ))
          (((L * g : ℕ) : ℤ) - (B * g : ℕ)) ∧
      T.C₀ ∪ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) =
        window (flagC S) (((L * g : ℕ) : ℤ) - (B * g : ℕ)) ((span S : ℤ) - ((B * g : ℕ) : ℤ))
          (((L * g : ℕ) : ℤ) - (B * g : ℕ)) ∧
      T.C₀.map (ProjSetup.refl T.c) ∪
          (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
            (ProjSetup.refl T.c) =
        (window (flagC S) ((B * g : ℕ) : ℤ) (((B * g : ℕ) : ℤ) + r) ((B * g : ℕ) : ℤ)).map
          (ProjSetup.refl r) ∧
      T.I₀.map (ProjSetup.refl T.c) ∪
          (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
            (ProjSetup.refl T.c) =
        (window (flagI S) ((B * g : ℕ) : ℤ) (((B * g : ℕ) : ℤ) + r) ((B * g : ℕ) : ℤ)).map
          (ProjSetup.refl r) := by
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspS
  have eL : ((span S : ℤ) - ((B * g : ℕ) : ℤ) - r) = ((L * g : ℕ) : ℤ) - (B * g : ℕ) := by
    push_cast; rw [hNz]; ring
  have e1 := (return_eq_core_union ⟨a1, a2⟩).1
  have e2 := (return_eq_core_union ⟨a1, a2⟩).2
  have e3 := (return_eq_core_union ⟨a3, a4⟩).1
  have e4 := (return_eq_core_union ⟨a3, a4⟩).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e1]
    unfold refRowsOf
    rw [eL]
  · rw [← e2]
    unfold refColsOf
    rw [eL]
  · rw [← Finset.map_union, ← e4, hc]
    rfl
  · rw [← Finset.map_union, ← e3, hc]
    rfl

/-- **The Hall identity for return setups carrying the lists at the horizon `B g`**: the sum of the
constant coefficients of the numerators of the projections of the first-window readings is `1`. -/
theorem mixed_hall_sum {S : Diagram} {g L r B : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hB1 : 1 ≤ B) (hBL : B < L)
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0)
    (T : CapTemplate) (hc : T.c = r)
    (a1 : refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a2 : refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (a3 : lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a4 : lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (Ru Rl : ProjSetup) (hRuI : Ru.I₀ = T.I₀) (hRuC : Ru.C₀ = T.C₀)
    (hRuZ : Ru.Z = refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
    (hRlI : Rl.I₀ = T.C₀.map (ProjSetup.refl T.c)) (hRlC : Rl.C₀ = T.I₀.map (ProjSetup.refl T.c))
    (hRlZ : Rl.Z = (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
      (ProjSetup.refl T.c))
    (hdu : Ru.A.det ≠ 0) (hdl : Rl.A.det ≠ 0) (astar : ℤ) (hast : (r : ℤ) < astar)
    (yR yLR : ℤ → HahnSeries ℤ LamK)
    (hyR : Ru.IsProj (fun x => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) ((r : ℤ) - x)) yR)
    (hyL : Rl.IsProj (fun x => readNu
      ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) ((r : ℤ) - x)) yLR) :
    PowerSeries.coeff 0 (Ru.numer r yR) + PowerSeries.coeff 0 (Rl.numer r yLR) = 1 := by
  obtain ⟨w1, w2, w3, w4⟩ := pair_windows hspS T hc a1 a2 a3 a4
  exact Response.horizon_top_identity_hall hSc hPS hspS hr0 hrg hB1 hBL hW Ru Rl hdu hdl astar hast
    (by rw [hRuI, hRuZ]; exact w1) (by rw [hRuC, hRuZ]; exact w2)
    (by rw [hRlI, hRlZ]; exact w3) (by rw [hRlC, hRlZ]; exact w4) yR yLR hyR hyL

end SkewRibbonPeriod
