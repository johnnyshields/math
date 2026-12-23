/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleCondensation
import SkewRestorationBash.Exit.SingleFaithfulBeta

/-!
# Nonvanishing of the exterior-window corners in condensation

The factors `L_- = κ_U` and `L_+ = κ_W` of the condensation identity are corners of connected
increasing boards, hence nonzero.
-/

namespace SkewRestorationBash

namespace Faithful

open PeriodBand CornerGluing

/-- A block `DD` whose rows and columns are read off a connected increasing board is its corner,
hence nonzero. -/
theorem DD_ne_zero_of_board (ρ γ : ℕ → ℤ) (s t n : ℕ) (r c : Fin (n + 1) → ℤ)
    (hr : StrictMono r) (hc : StrictMono c) (hconn : IncConnected r c)
    (hrow : ∀ i : Fin n, ρ (i + s) = r i.castSucc) (hcol : ∀ j : Fin n, γ (j + t) = c j.succ) :
    DD hh ρ γ (fun k => k + s) (fun k => k + t) n ≠ 0 := by
  have := corner_ne_zero_of_incConnected r c hr hc hconn
  have e : DD hh ρ γ (fun k => k + s) (fun k => k + t) n =
      ((rawMatrix hh r c).submatrix Fin.castSucc Fin.succ).det := by
    unfold DD
    congr 1
    refine Matrix.ext fun i j => ?_
    simp [rawMatrix, hrow, hcol]
  rw [e]
  exact this

/-- `L_- L_+ ≠ 0` for connected exterior windows `U` and `W`. -/
theorem windows_ne_zero (ρ γ : ℕ → ℤ) (u q w : ℕ) (rU cU : Fin (u + 1) → ℤ)
    (rW cW : Fin (w + 1) → ℤ) (hrU : StrictMono rU) (hcU : StrictMono cU)
    (hrW : StrictMono rW) (hcW : StrictMono cW) (hU : IncConnected rU cU)
    (hW : IncConnected rW cW)
    (hrowU : ∀ i : Fin u, ρ (i + 0) = rU i.castSucc) (hcolU : ∀ j : Fin u, γ (j + 1) = cU j.succ)
    (hrowW : ∀ i : Fin w, ρ (i + (u + q + 1)) = rW i.castSucc)
    (hcolW : ∀ j : Fin w, γ (j + (u + q + 2)) = cW j.succ) :
    DD hh ρ γ (fun k => k) (fun k => k + 1) u *
      DD hh ρ γ (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) w ≠ 0 :=
  mul_ne_zero (DD_ne_zero_of_board ρ γ 0 1 u rU cU hrU hcU hU hrowU hcolU)
    (DD_ne_zero_of_board ρ γ _ _ w rW cW hrW hcW hW hrowW hcolW)

end Faithful

end SkewRestorationBash
