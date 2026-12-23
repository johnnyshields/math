-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/WholeObserverZeros.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/WholeObserverZeros.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/WholeObserverZeros.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.WholeObservers
import SkewRibbonPeriod.Response.ObserverZero

/-!
# The original zeros as vanishing whole observers

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, after `eq:whole-observers`): "The original mixed chart supplies `O_H = 0`;
an original ordinary chart supplies `O_λ = 0` at its own fixed signed clock."

For full beta lists `ξ`, `ζ` (strictly decreasing, `ζ_n = 0`, `ζ_i < ξ_i`) of a source with
nonvanishing `κ`, a Hall zero `δ_q s_S = 0` (`hall_read_eq_zero`) or a clocked zero
`𝔇_q(λ) s_S = 0` (`clock_read_eq_zero`) is the vanishing of the corresponding coefficient reading
of `R_S L_S`, with `N = ξ_0`, `I = ξ_{>0}` and `C = ζ_{<n}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response Finset

variable {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ)

/-- **`O_H = 0`.** -/
theorem hall_read_eq_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    (hne : ∀ i, ζ i < ξ i) {q : ℕ} (hq : 0 < q) (hN0 : 0 < ξ 0)
    (hW : Response.hallDer q (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) (K : ℕ) (hK : ξ 0 - q < K) :
    ∑ d ∈ range K, iota (hh (ξ 0 - q - d)) *
      (srcR (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) *
        srcL (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0)).coeff d = 0 := by
  have hC : ∀ j, 0 ≤ (ζ ∘ Fin.castSucc) j := fun j => by
    rw [← hz]; exact hζ.antitone (Fin.le_last _)
  have hI : ∀ i, (ξ ∘ Fin.succ) i ≤ ξ 0 := fun i => hξ.antitone (Fin.zero_le _)
  rw [← hall_srcF_read _ _ _ hκ hC hI hq K hK]
  exact hall_srcF_eq_zero ξ ζ hξ hζ hz hne hq hN0 hW hκ

/-- **`O_λ = 0`.** -/
theorem clock_read_eq_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    (hne : ∀ i, ζ i < ξ i) {q : ℕ} (hq : 0 < q) (lam : ℚ) (hN0 : 0 < ξ 0)
    (hW : Response.clockDer q lam (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) (K : ℕ) (hK : ξ 0 - q < K) :
    ∑ d ∈ range K, ((((ξ 0 - q : ℤ) : LamK) - (lam : LamK) - (d : LamK)) *
      iota (hh (ξ 0 - q - d))) *
      (srcR (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) *
        srcL (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0)).coeff d = 0 := by
  have hC : ∀ j, 0 ≤ (ζ ∘ Fin.castSucc) j := fun j => by
    rw [← hz]; exact hζ.antitone (Fin.le_last _)
  have hI : ∀ i, (ξ ∘ Fin.succ) i ≤ ξ 0 := fun i => hξ.antitone (Fin.zero_le _)
  rw [← clock_srcF_read _ _ _ hκ hC hI hq lam K hK]
  exact clock_srcF_eq_zero ξ ζ hξ hζ hz hne hq lam hN0 hW hκ

end SkewRibbonPeriod
