-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonSum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonSum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonSum.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HorizonTransfer
import SkewRibbonPeriod.Main.FilterWindows.ScalarSum

/-!
# The constant coefficient of the cap-high equations at one horizon

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:cap-high`, `lem:sum-horizon`).

At the horizon `k g` of a source with a clocked zero `𝔇_{k g}(λ) s_S = 0`, the constant coefficient
of the cap-high equation is `(N - k g - λ) = X⁰ - λ X^u + Y⁰ - λ Y^u`, where `X^u`, `Y^u` are the
constant coefficients of the unweighted return polynomials `x_R`, `y_L`, and `X⁰`, `Y⁰` those of the
weighted ones at `λ = 0` (`horizon_top_identity`).  The vectors are given as the projections of
two return setups whose window lists are the lists of the source at the horizon; the unweighted
projections `yR`, `yLR` are those of the template, and the weighted ones at `λ = 0` are produced
as projections of the same setups against the clock-zero readings of the first-window coframes.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset HahnSeries SkewRibbonPeriod

/-- **The constant coefficient of the cap-high equations at the horizon `k g`.** -/
theorem horizon_top_identity {S : Diagram} {g L r k : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hk1 : 1 ≤ k) (hkL : k < L) (lam : ℚ)
    (hW : clockDer (k * g) lam (cellProfile S).2.schur = 0)
    (Ru Rl : ProjSetup) (astar : ℤ) (hast : (r : ℤ) < astar)
    (hur : Ru.I₀ ∪ Ru.Z = window (flagI S) (((L * g : ℕ) : ℤ) - (k * g : ℕ))
      ((span S : ℤ) - ((k * g : ℕ) : ℤ)) (((L * g : ℕ) : ℤ) - (k * g : ℕ)))
    (huc : Ru.C₀ ∪ Ru.Z = window (flagC S) (((L * g : ℕ) : ℤ) - (k * g : ℕ))
      ((span S : ℤ) - ((k * g : ℕ) : ℤ)) (((L * g : ℕ) : ℤ) - (k * g : ℕ)))
    (hlr : Rl.I₀ ∪ Rl.Z = (window (flagC S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r)
      ((k * g : ℕ) : ℤ)).map (ProjSetup.refl r))
    (hlc : Rl.C₀ ∪ Rl.Z = (window (flagI S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r)
      ((k * g : ℕ) : ℤ)).map (ProjSetup.refl r))
    (yR yLR : ℤ → HahnSeries ℤ LamK)
    (hyR : Ru.IsProj (fun x => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) ((r : ℤ) - x)) yR)
    (hyL : Rl.IsProj (fun x => readNu
      ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) ((r : ℤ) - x)) yLR) :
    ∃ xr0 yr0 : ℤ → HahnSeries ℤ LamK,
      Ru.IsProj (fun x => obsReadNu 0
        ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) ((r : ℤ) - x)) xr0 ∧
      Rl.IsProj (fun x => obsReadNu 0
        ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) ((r : ℤ) - x)) yr0 ∧
      (((span S : ℤ) - ((k * g : ℕ) : ℤ) : ℤ) : HahnSeries ℤ LamK) - (lam : HahnSeries ℤ LamK) =
        (xr0 r - (lam : HahnSeries ℤ LamK) * PowerSeries.coeff 0 (Ru.numer r yR)) +
          (yr0 r - (lam : HahnSeries ℤ LamK) * PowerSeries.coeff 0 (Rl.numer r yLR)) := by
  classical
  obtain ⟨xv, yv, h1, h2, h3⟩ := cap_high_nu_at hSc hPS hspS hr0 hrg hk1 hkL lam hW
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspS
  have hLg : ((L * g : ℕ) : ℤ) = (L : ℤ) * g := by push_cast; ring
  have hkg : ((k * g : ℕ) : ℤ) = (k : ℤ) * g := by push_cast; ring
  have hrg' : (r : ℤ) < g := by exact_mod_cast hrg
  have hLk : (k : ℤ) + 1 ≤ L := by exact_mod_cast hkL
  have hLkg : (g : ℤ) ≤ (L : ℤ) * g - (k : ℤ) * g := by nlinarith
  have hgpos : (0 : ℤ) < g := by omega
  have hI : ∀ i, srcRows S i ≤ (span S : ℤ) := fun i => (srcRows_lt_span hSc i).le
  have hC : ∀ j, 0 ≤ srcCols S j := fun j => by have := srcCols_pos hSc j; omega
  set a : ℤ := ((L * g : ℕ) : ℤ) - (k * g : ℕ) with ha
  set m : ℤ := (span S : ℤ) - ((k * g : ℕ) : ℤ) with hm
  set q : ℤ := ((k * g : ℕ) : ℤ) with hq
  have hma : m = a + r := by omega
  have har : (r : ℤ) < a := by omega
  have hNm : (span S : ℤ) - m = q := by omega
  have hNa : (span S : ℤ) - a = q + r := by omega
  -- the unweighted vectors
  have hξu : ∀ j, (srcCols S j ≤ m ∧ ¬ srcCols S j < a) →
      ∑ i ∈ Finset.univ.filter (fun i => srcRows S i ≤ m ∧ ¬ srcRows S i < a),
        hnu (srcRows S i - srcCols S j) * xiU S a m yR i =
      readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ) a).map nuScaleK)
        (m - srcCols S j) := by
    intro j hj
    rw [xiU_system hSc Ru a m _ yR hyR hur huc j hj]
    beta_reduce
    rw [show (r : ℤ) - (srcCols S j - a) = m - srcCols S j by omega]
    refine readNu_congr _ _ ?_ ?_
    · omega
    intro e he
    exact leftBase_map_coeff_congr _ _ _ hI (by omega) (by omega)
  have hηu : ∀ i, ((span S : ℤ) - m ≤ srcRows S i ∧ ¬ (span S : ℤ) - a < srcRows S i) →
      ∑ j ∈ Finset.univ.filter (fun j => (span S : ℤ) - m ≤ srcCols S j ∧
          ¬ (span S : ℤ) - a < srcCols S j),
        hnu (srcRows S i - srcCols S j) * etaU S r q yLR j =
      readNu ((rightBase (srcRows S) (srcCols S) a).map nuScaleK) (m - ((span S : ℤ) - srcRows S i)) := by
    intro i hi
    have hi' : q ≤ srcRows S i ∧ srcRows S i ≤ q + r := by omega
    rw [Finset.sum_congr (Finset.filter_congr fun j _ => (by omega :
      ((span S : ℤ) - m ≤ srcCols S j ∧ ¬ (span S : ℤ) - a < srcCols S j) ↔
        (q ≤ srcCols S j ∧ srcCols S j ≤ q + r))) fun _ _ => rfl]
    rw [etaU_system hSc Rl r q _ yLR hyL hlr hlc i hi']
    beta_reduce
    rw [show (r : ℤ) - (r - (srcRows S i - q)) = m - ((span S : ℤ) - srcRows S i) by omega]
    refine readNu_congr _ _ ?_ ?_
    · omega
    intro e he
    exact rightBase_map_coeff_congr _ _ hC (by omega) (by omega)
  obtain ⟨ξ0, η0, e1, e2, e3⟩ := cap_high_split (srcRows S) (srcCols S) (span S : ℤ) a m lam xv yv (xiU S a m yR) (etaU S r q yLR)
    h1 h2 h3 hξu hηu
  refine ⟨xiRel S a m ξ0, etaRel S r q η0, ?_, ?_, ?_⟩
  · refine xi_isProj hSc Ru a m _ ξ0 hur huc fun j hj => ?_
    rw [e1 j hj]
    beta_reduce
    rw [show (r : ℤ) - (srcCols S j - a) = m - srcCols S j by omega]
    refine obsReadNu_congr _ _ _ ?_ ?_
    · omega
    intro e he
    exact leftBase_map_coeff_congr _ _ _ hI (by omega) (by omega)
  · refine eta_isProj hSc Rl r q _ η0 hlr hlc fun i hi => ?_
    have hi' : (span S : ℤ) - m ≤ srcRows S i ∧ ¬ (span S : ℤ) - a < srcRows S i := by omega
    rw [Finset.sum_congr (Finset.filter_congr fun j _ => (by omega :
      (q ≤ srcCols S j ∧ srcCols S j ≤ q + r) ↔
        ((span S : ℤ) - m ≤ srcCols S j ∧ ¬ (span S : ℤ) - a < srcCols S j))) fun _ _ => rfl]
    rw [e2 i hi']
    beta_reduce
    rw [show (r : ℤ) - (r - (srcRows S i - q)) = m - ((span S : ℤ) - srcRows S i) by omega]
    refine obsReadNu_congr _ _ _ ?_ ?_
    · omega
    intro e he
    exact rightBase_map_coeff_congr _ _ hC (by omega) (by omega)
  · have E := e3 0 (by simp; omega)
    simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_zero] at E
    have c1 : ((rightBase (srcRows S) (srcCols S) a).map nuScaleK).coeff 0 = 1 := by
      rw [Polynomial.coeff_map, rightBase_coeff_zero _ _ (fun j => srcCols_pos hSc j), map_one]
    have c2 : ((leftBase (srcRows S) (srcCols S) (span S : ℤ) a).map nuScaleK).coeff 0 = 1 := by
      rw [Polynomial.coeff_map, leftBase_coeff_zero _ _ _ (fun i => srcRows_lt_span hSc i),
        map_one]
    rw [c1, c2] at E
    have tX := numer_coeff_xiU hSc Ru r a m hma yR hur 0
    have tY := numer_coeff_etaU hSc Rl r q m (by omega) yLR hlr 0
    rw [show m - (r : ℤ) = a by omega] at tY
    have tX0 := capXNu_coeff_zero (S := S) a m ξ0
    have tY0 := capYNu_coeff_zero (S := S) r q a m (by omega) (by omega) η0
    rw [show m - a = (r : ℤ) by omega] at tX0
    rw [← tX, ← tY] at E
    rw [tX0, tY0] at E
    push_cast at E ⊢
    simpa using E

end SkewRibbonPeriod.Response
