-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonCap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonCap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonCap.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.CapCtxHigh

/-!
# The cap-high equations at an arbitrary horizon

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:cap-high`, `lem:sum-horizon`).

`cap_high_nu_at` is `cap_high_nu_ctx` for a connected source `S` with `𝒫(g, r)` and a horizon
`q = k g`, `1 ≤ k < L`, in place of the context of the window filter: the counts of `horizon_cards`
and the inequalities `a ≤ m + 1`, `m < 2 a` use only `0 < r < g` and `k < L`.  It is applied at the
sum horizon `(A + B) g` of a context, where no `CapCtx` exists.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response

/-- **The cap-high equations of a clocked zero at the horizon `k g`.** -/
theorem cap_high_nu_at {S : Diagram} {g L r k : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hk1 : 1 ≤ k) (hkL : k < L) (lam : ℚ)
    (hW : clockDer (k * g) lam (cellProfile S).2.schur = 0) :
    ∃ xv yv : Fin (cellProfile S).1 → HahnSeries ℤ LamK,
      (∀ j, (srcCols S j ≤ (span S : ℤ) - ((k * g : ℕ) : ℤ) ∧
          ¬ srcCols S j < ((L * g : ℕ) : ℤ) - (k * g : ℕ)) →
        ∑ i ∈ Finset.univ.filter (fun i => srcRows S i ≤ (span S : ℤ) - ((k * g : ℕ) : ℤ) ∧
              ¬ srcRows S i < ((L * g : ℕ) : ℤ) - (k * g : ℕ)),
            hnu (srcRows S i - srcCols S j) * xv i =
          obsReadNu lam ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
            (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK)
            ((span S : ℤ) - ((k * g : ℕ) : ℤ) - srcCols S j)) ∧
      (∀ i, ((span S : ℤ) - ((span S : ℤ) - ((k * g : ℕ) : ℤ)) ≤ srcRows S i ∧
            ¬ (span S : ℤ) - (((L * g : ℕ) : ℤ) - (k * g : ℕ)) < srcRows S i) →
        ∑ j ∈ Finset.univ.filter (fun j =>
              (span S : ℤ) - ((span S : ℤ) - ((k * g : ℕ) : ℤ)) ≤ srcCols S j ∧
              ¬ (span S : ℤ) - (((L * g : ℕ) : ℤ) - (k * g : ℕ)) < srcCols S j),
            hnu (srcRows S i - srcCols S j) * yv j =
          obsReadNu lam ((rightBase (srcRows S) (srcCols S)
            (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK)
            ((span S : ℤ) - ((k * g : ℕ) : ℤ) - ((span S : ℤ) - srcRows S i))) ∧
      ∀ s : ℕ, (s : ℤ) ≤ (span S : ℤ) - ((k * g : ℕ) : ℤ) - (((L * g : ℕ) : ℤ) - (k * g : ℕ)) →
        ((((span S : ℤ) - ((k * g : ℕ) : ℤ) - s : ℤ) : HahnSeries ℤ LamK) -
            (lam : HahnSeries ℤ LamK)) *
            ((rightBase (srcRows S) (srcCols S)
                (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK *
              (leftBase (srcRows S) (srcCols S) (span S : ℤ)
                (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK).coeff s =
          ((rightBase (srcRows S) (srcCols S)
                (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK *
              capXNu (srcRows S) xv (((L * g : ℕ) : ℤ) - (k * g : ℕ))
                ((span S : ℤ) - ((k * g : ℕ) : ℤ))).coeff s +
            ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
                (((L * g : ℕ) : ℤ) - (k * g : ℕ))).map nuScaleK *
              capYNu (srcCols S) (span S : ℤ) yv (((L * g : ℕ) : ℤ) - (k * g : ℕ))
                ((span S : ℤ) - ((k * g : ℕ) : ℤ))).coeff s := by
  obtain ⟨c1, c2, c3, c4⟩ := horizon_cards hSc hPS hspS hr0 hrg hk1 hkL
  have hg : 0 < g := by omega
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspS
  have hxi := span_eq_xi_zero hSc
  have hqz : ((k * g : ℕ) : ℤ) = (k : ℤ) * g := by push_cast; ring
  have hLz : ((L * g : ℕ) : ℤ) = (L : ℤ) * g := by push_cast; ring
  have hB2 : (k : ℤ) + 1 ≤ L := by exact_mod_cast hkL
  have hBg : (g : ℤ) ≤ (k : ℤ) * g := by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hLg : (k : ℤ) * g + g ≤ (L : ℤ) * g := by nlinarith
  have hrg' : (r : ℤ) < g := by exact_mod_cast hrg
  have hr0' : (0 : ℤ) < r := by exact_mod_cast hr0
  have hpos : 0 < (cellProfile S).2.xi 0 := (cellProfile S).2.xi_pos 0
  have hqpos : 0 < k * g := Nat.mul_pos (by omega) hg
  have hqm : (0 : ℤ) ≤ (cellProfile S).2.xi 0 - ((k * g : ℕ) : ℤ) := by omega
  have e1 : (cellProfile S).2.xi 0 - ((cellProfile S).2.xi 0 - ((k * g : ℕ) : ℤ)) =
      ((k * g : ℕ) : ℤ) := by ring
  have e2 : ((L * g : ℕ) : ℤ) - (k * g : ℕ) - 1 =
      (span S : ℤ) - ((k * g : ℕ) : ℤ) - r - 1 := by omega
  have e3 : (cellProfile S).2.xi 0 - (((L * g : ℕ) : ℤ) - (k * g : ℕ) - 1) =
      ((k * g : ℕ) : ℤ) + r + 1 := by omega
  obtain ⟨xv, yv, h1, h2, h3⟩ := cap_high_nu_of_clock (cellProfile S).2.xi
    (cellProfile S).2.zeta (cellProfile S).2.xi_strictAnti (cellProfile S).2.zeta_strictAnti
    (cellProfile S).2.zeta_last
    (fun i => by have := (cellProfile S).2.r_pos i; have := (cellProfile S).2.xi_sub_zeta i; omega)
    (q := k * g) hqpos lam hpos hqm hW (srcDet_ne_zero hSc)
    (((L * g : ℕ) : ℤ) - (k * g : ℕ)) (by omega) (by omega)
    (by rw [← hxi]; exact c1) (by rw [e1]; exact c3) (by rw [e2]; exact c2)
    (by rw [e3]; exact c4)
  rw [← hxi] at h1 h2 h3
  exact ⟨xv, yv, h1, h2, h3⟩

end SkewRibbonPeriod
