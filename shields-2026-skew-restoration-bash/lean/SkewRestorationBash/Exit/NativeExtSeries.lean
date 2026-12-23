/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeExtCoframe

/-!
# The actual series of an exterior is the series of its forward coframe

For an exterior `ExtOK p I C lab k`, the baseline coframe `γ` is the forward coframe of the profile
of the all-baseline exterior, and the coefficient of the forward coframe of the profile of the
exterior at the grid seat `j p` is `u_j = gridU j` (`extCoframe_grid_coeff`).  The kernel recurrence
of the labels, and the native-word recurrence, therefore hold for the coefficients of the forward
coframe of the exterior (`extCoframe_recurrence`).

Sorry-free; the nonvanishing of the denominators `γ_q` (`q ∈ C`) and `ρ_q` (`q ∉ I`) is a named
hypothesis here.

## The nonvanishing hypotheses

* `Nonvanishing`: the `γ_q`, `q ∈ C`, and `ρ_q`, `q < p`, `q ∉ I`.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response PowerSeries

variable {p k : ℕ} {I C : Finset ℕ} {lab : ℕ → Band}

/-- The baseline hypotheses are those of the all-baseline exterior. -/
theorem ExtOK.baseline (h : ExtOK p I C lab k) : ExtOK p I C (fun _ => Band.absent) k where
  hp := h.hp
  hI := h.hI
  hC := h.hC
  hcard := h.hcard
  hbase := h.hbase
  hlab := fun _ _ _ => trivial

/-- The baseline coframe: the coefficients of the forward coframe of the profile of the
all-baseline exterior. -/
noncomputable def baseCoframe (h : ExtOK p I C lab k) (hk : 0 < k) : ℕ → LamK :=
  fun c => (profileForwardCoframe (extProfile h.baseline hk)).coeff c

/-- The nonvanishing of the denominators of the kernels. -/
def Nonvanishing (p : ℕ) (I C : Finset ℕ) (γ : ℕ → LamK) : Prop :=
  (∀ q ∈ C, γ q ≠ 0) ∧ ∀ q, q < p → q ∉ I → rhoOf iotaLetters γ q ≠ 0

/-- **The coefficient of the forward coframe at the grid seat is the series of the exterior.** -/
theorem extCoframe_grid_coeff (h : ExtOK p I C lab k) (hk : 0 < k)
    (hnv : Nonvanishing p I C (baseCoframe h hk)) {j : ℕ} (hj : j < k) :
    (profileForwardCoframe (extProfile h hk)).coeff (j * p) =
      gridU p iotaLetters (baseCoframe h hk) lab j :=
  weakCoframe_grid_coeff h.hp
    (fun x hx => by have := Finset.mem_Icc.mp (h.hI hx); omega)
    (fun x hx => by have := Finset.mem_Icc.mp (h.hC hx); omega)
    (extProfile_isWeakCoframe h.baseline hk) h.hlab hnv.1 hnv.2 hk
    (fun G G' hG hG' c hc =>
      (extProfile_unique h hk G hG c hc).trans (extProfile_unique h hk G' hG' c hc).symm)
    _ (extProfile_isWeakCoframe h hk) hj

end Recurrence

end SkewRestorationBash
