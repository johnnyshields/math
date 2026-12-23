-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/CapCtxHigh.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/CapCtxHigh.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/CapCtxHigh.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.PinCards
import SkewRibbonPeriod.Main.FilterWindows.ClockProps
import SkewRibbonPeriod.Main.FilterWindows.OrdinaryBranch

/-!
# The cap-high equations on the context of the window filter

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:whole-observers`, `eq:cap-high`).

For a source `S ∈ {F, AT F}` of a `CapCtx` with a clocked zero `𝔇_q(λ) s_S = 0`, `q = B g`,
`a = L g - q`, `m = N - q = a + r`, the hypotheses of `cap_high_nu_of_clock` hold: the window
counts are the pinned counts of `horizon_cards`, and `a ≤ m + 1`, `m < 2 a` follow from
`2 A ≤ L`, `B < A`, `r < g`.  The conclusion is stated for the source rows `srcRows S`, columns
`srcCols S` and `N = span S`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response

section Ctx

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **The cap-high equations of a clocked zero of the source or its antitranspose, on the context
of the window filter.** -/
theorem cap_high_nu_ctx (x : CapCtx c A B g L r σ τ) (S : Diagram) (hS : S = F ∨ S = antitranspose F)
    (lam : ℚ) (hW : clockDer (B * g) lam (cellProfile S).2.schur = 0) :
    ∃ xv yv : Fin (cellProfile S).1 → HahnSeries ℤ LamK,
      (∀ j, (srcCols S j ≤ (span S : ℤ) - ((B * g : ℕ) : ℤ) ∧
          ¬ srcCols S j < ((L * g : ℕ) : ℤ) - (B * g : ℕ)) →
        ∑ i ∈ Finset.univ.filter (fun i => srcRows S i ≤ (span S : ℤ) - ((B * g : ℕ) : ℤ) ∧
              ¬ srcRows S i < ((L * g : ℕ) : ℤ) - (B * g : ℕ)),
            hnu (srcRows S i - srcCols S j) * xv i =
          obsReadNu lam ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
            (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK)
            ((span S : ℤ) - ((B * g : ℕ) : ℤ) - srcCols S j)) ∧
      (∀ i, ((span S : ℤ) - ((span S : ℤ) - ((B * g : ℕ) : ℤ)) ≤ srcRows S i ∧
            ¬ (span S : ℤ) - (((L * g : ℕ) : ℤ) - (B * g : ℕ)) < srcRows S i) →
        ∑ j ∈ Finset.univ.filter (fun j =>
              (span S : ℤ) - ((span S : ℤ) - ((B * g : ℕ) : ℤ)) ≤ srcCols S j ∧
              ¬ (span S : ℤ) - (((L * g : ℕ) : ℤ) - (B * g : ℕ)) < srcCols S j),
            hnu (srcRows S i - srcCols S j) * yv j =
          obsReadNu lam ((rightBase (srcRows S) (srcCols S)
            (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK)
            ((span S : ℤ) - ((B * g : ℕ) : ℤ) - ((span S : ℤ) - srcRows S i))) ∧
      ∀ s : ℕ, (s : ℤ) ≤ (span S : ℤ) - ((B * g : ℕ) : ℤ) - (((L * g : ℕ) : ℤ) - (B * g : ℕ)) →
        ((((span S : ℤ) - ((B * g : ℕ) : ℤ) - s : ℤ) : HahnSeries ℤ LamK) -
            (lam : HahnSeries ℤ LamK)) *
            ((rightBase (srcRows S) (srcCols S)
                (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK *
              (leftBase (srcRows S) (srcCols S) (span S : ℤ)
                (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK).coeff s =
          ((rightBase (srcRows S) (srcCols S)
                (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK *
              capXNu (srcRows S) xv (((L * g : ℕ) : ℤ) - (B * g : ℕ))
                ((span S : ℤ) - ((B * g : ℕ) : ℤ))).coeff s +
            ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
                (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK *
              capYNu (srcCols S) (span S : ℤ) yv (((L * g : ℕ) : ℤ) - (B * g : ℕ))
                ((span S : ℤ) - ((B * g : ℕ) : ℤ))).coeff s := by
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  have hBA := x.hBA
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hSc : IsConnectedSkew S ∧ HasPHeights S g r ∧ span S = L * g + r := by
    rcases hS with rfl | rfl
    · exact ⟨hFc, hPF, x.hspan⟩
    · exact ⟨isConnectedSkew_antitranspose hFc, hPF.antitranspose_of, by
        rw [span_antitranspose]; exact x.hspan⟩
  obtain ⟨hSc, hPS, hspS⟩ := hSc
  have hg : 0 < g := by have := x.hrg; omega
  have hBL : B < L := by omega
  obtain ⟨c1, c2, c3, c4⟩ := horizon_cards hSc hPS hspS x.hr0 x.hrg hB1 hBL
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspS
  have hxi := span_eq_xi_zero hSc
  have hqz : ((B * g : ℕ) : ℤ) = (B : ℤ) * g := by push_cast; ring
  have hLz : ((L * g : ℕ) : ℤ) = (L : ℤ) * g := by push_cast; ring
  have hB2 : (B : ℤ) + 1 ≤ L := by exact_mod_cast hBL
  have hBg : (g : ℤ) ≤ (B : ℤ) * g := by
    have : (1 : ℤ) ≤ B := by exact_mod_cast hB1
    nlinarith
  have hLg : (B : ℤ) * g + g ≤ (L : ℤ) * g := by nlinarith
  have hrg : (r : ℤ) < g := by exact_mod_cast x.hrg
  have hr0 : (0 : ℤ) < r := by exact_mod_cast x.hr0
  have hpos : 0 < (cellProfile S).2.xi 0 := (cellProfile S).2.xi_pos 0
  have hqpos : 0 < B * g := Nat.mul_pos (by omega) hg
  have hqm : (0 : ℤ) ≤ (cellProfile S).2.xi 0 - ((B * g : ℕ) : ℤ) := by omega
  have e1 : (cellProfile S).2.xi 0 - ((cellProfile S).2.xi 0 - ((B * g : ℕ) : ℤ)) =
      ((B * g : ℕ) : ℤ) := by ring
  have e2 : ((L * g : ℕ) : ℤ) - (B * g : ℕ) - 1 =
      (span S : ℤ) - ((B * g : ℕ) : ℤ) - r - 1 := by omega
  have e3 : (cellProfile S).2.xi 0 - (((L * g : ℕ) : ℤ) - (B * g : ℕ) - 1) =
      ((B * g : ℕ) : ℤ) + r + 1 := by omega
  obtain ⟨xv, yv, h1, h2, h3⟩ := cap_high_nu_of_clock (cellProfile S).2.xi
    (cellProfile S).2.zeta (cellProfile S).2.xi_strictAnti (cellProfile S).2.zeta_strictAnti
    (cellProfile S).2.zeta_last
    (fun i => by have := (cellProfile S).2.r_pos i; have := (cellProfile S).2.xi_sub_zeta i; omega)
    (q := B * g) hqpos lam hpos hqm hW (srcDet_ne_zero hSc)
    (((L * g : ℕ) : ℤ) - (B * g : ℕ)) (by omega) (by omega)
    (by rw [← hxi]; exact c1) (by rw [e1]; exact c3) (by rw [e2]; exact c2)
    (by rw [e3]; exact c4)
  rw [← hxi] at h1 h2 h3
  exact ⟨xv, yv, h1, h2, h3⟩

end Ctx

end SkewRibbonPeriod
