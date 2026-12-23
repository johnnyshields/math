/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/SmallSeries.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Windows.BordersLoc

/-!
# Series with small and regular coefficients at a prime

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "Only regular truncated coefficients were divided, not an entire
possibly singular parent inverse."

For a prime `f` of `Λ`, `LocSeries f m X` says that the coefficients of `X ∈ (Frac Λ)⟦z⟧` in
degrees `≤ m` have denominator prime to `f` (`FLoc f`, the regular elements), and `SmallSeries f m
X` that they lie in `f Λ_{(f)}` (`FSmall f`, vanishing on the normal).  A small series times a
regular series is small (`SmallSeries.mul`), and the inverse of a regular series of constant term
one is regular (`LocSeries.inv`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows PowerSeries

variable {f : Lambda}

/-- The coefficients in degrees `≤ m` are regular at `f`. -/
def LocSeries (f : Lambda) (m : ℕ) (X : PowerSeries LambdaField) : Prop :=
  ∀ d ≤ m, FLoc f (coeff d X)

/-- The coefficients in degrees `≤ m` lie in `f Λ_{(f)}`. -/
def SmallSeries (f : Lambda) (m : ℕ) (X : PowerSeries LambdaField) : Prop :=
  ∀ d ≤ m, FSmall f (coeff d X)

theorem FSmall.add' (hf : Prime f) {x y : LambdaField} (hx : FSmall f x) (hy : FSmall f y) :
    FSmall f (x + y) := by
  have := FSmall.sub hf hx (FSmall.sub hf (FSmall.zero hf) hy)
  simpa using this

theorem SmallSeries.sub (hf : Prime f) {m : ℕ} {X Y : PowerSeries LambdaField}
    (hX : SmallSeries f m X) (hY : SmallSeries f m Y) : SmallSeries f m (X - Y) := fun d hd => by
  rw [map_sub]; exact FSmall.sub hf (hX d hd) (hY d hd)

theorem LocSeries.mul (hf : Prime f) {m : ℕ} {X Y : PowerSeries LambdaField}
    (hX : LocSeries f m X) (hY : LocSeries f m Y) : LocSeries f m (X * Y) := fun d hd => by
  rw [coeff_mul]
  refine Finset.sum_induction _ (FLoc f) (fun a b ha hb => FLoc.add hf ha hb) (FLoc.zero hf)
    (fun x hx => ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact FLoc.mul hf (hX _ (by omega)) (hY _ (by omega))

/-- **A small series times a regular series is small.** -/
theorem SmallSeries.mul (hf : Prime f) {m : ℕ} {X Y : PowerSeries LambdaField}
    (hX : SmallSeries f m X) (hY : LocSeries f m Y) : SmallSeries f m (X * Y) := fun d hd => by
  rw [coeff_mul]
  refine Finset.sum_induction _ (FSmall f) (fun a b ha hb => FSmall.add' hf ha hb) (FSmall.zero hf)
    (fun x hx => ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [mul_comm]
  exact FSmall.of_loc_mul hf (hY _ (by omega)) (hX _ (by omega))

/-- **The inverse of a regular series of constant term one is regular.** -/
theorem LocSeries.inv (hf : Prime f) {m : ℕ} {T : PowerSeries LambdaField}
    (hT : LocSeries f m T) (h0 : constantCoeff T = 1) : LocSeries f m T⁻¹ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    rw [PowerSeries.coeff_inv]
    split_ifs with h
    · rw [h0, inv_one]; exact FLoc.one hf
    · refine FLoc.mul hf (FLoc.neg (by rw [h0, inv_one]; exact FLoc.one hf)) ?_
      refine Finset.sum_induction _ (FLoc f) (fun a b ha hb => FLoc.add hf ha hb) (FLoc.zero hf)
        (fun x hx => ?_)
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      split_ifs with hlt
      · exact FLoc.mul hf (hT _ (by omega)) (ih _ hlt (by omega))
      · exact FLoc.zero hf

end SkewRestorationClock.Grid
