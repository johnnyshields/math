/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeRunOf.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FirstHeadLower

/-!
# The hypotheses of `lem:free-stop` from the head data

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`, proof): "`D u, X_1 u` have zero constant, and `X_j x` starts at
least at `c`", with the stop `X_k = 0`.

`freeRun_of_heads` assembles `FreeRun` from the head data: initial heads with zero first rows
(`D e_d` has zero constant), deviations with zero first rows (`X_1 e_d` has zero constant), no upper
entries of any `X_j` at displacements greater than `d` (`X_j e_w` has order at least `c = w - d`),
the stop `X_k = 0`, and the pivot and edge identities.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- A vector `M e_w` has order at least `c = w - d` when `M` has no entries above the displacement
`d`: `M i w = 0` for `i < c`. -/
theorem vz_of_upper (M : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {d c : ℕ} (hcd : c + d = w)
    (hM : ∀ i j : Fin (w + 1), (i : ℕ) + d < (j : ℕ) → M i j = 0) : Vz (M *ᵥ mono w w) c := by
  intro i hi
  rw [mulVec_mono _ le_rfl]
  exact hM i _ (by change (i : ℕ) + d < w; omega)

/-- **`FreeRun` from the head data.** -/
noncomputable def freeRun_of_heads {d c k : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (Ap Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (r : K) (rj : ℕ → K) (hr : r ≠ 0)
    (hAp : ∀ j, Ap 0 j = 0) (hAm : ∀ j, Am 0 j = 0) (hX0 : ∀ j, X 1 0 j = 0)
    (hup : ∀ j, 1 ≤ j → j ≤ k → ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X j a b = 0)
    (hrj : ∀ j, rj j = 0)
    (hpiv0 : Vz ((Ap - Am) *ᵥ mono w w) c)
    (hpivc : ((Ap - Am) *ᵥ mono w w) ⟨c, by omega⟩ = -r)
    (hedge : ∀ j, 1 ≤ j → j < k →
      InKe w (freeEdge (Ap - Am) (X 1) (X j) (X (j + 1)) (mono w d) (mono w w) r (rj j)))
    (hstop : (X k *ᵥ mono w w) ⟨c, by omega⟩ = 0) : FreeRun K w d c k where
  D := Ap - Am
  X := X
  r := r
  rj := rj
  hcd := hcd
  hc := hc
  hk := hk
  hr := hr
  pivot_low := hpiv0
  pivot_val := hpivc
  zero_Du := by
    rw [mulVec_mono _ (by omega)]
    simp [hAp, hAm]
  zero_Xu := by
    rw [mulVec_mono _ (by omega)]
    exact hX0 _
  order_X := fun j h1 h2 => vz_of_upper (X j) hcd (hup j h1 h2)
  rj_zero := hrj
  edge := hedge
  stop := hstop

end SkewRestorationClock.Cell
