/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Whole

/-!
# `lem:short-window-row`: the two compensated rows

Rows over the letters below `t` which agree on the force of date `t` are equal, and equal rows
give equal normalized coefficients for two continuations of a common load.  That the rows use
only letters below `t` (the pole comparisons), and that the increment of the lemma is such a
normalized coefficient, are not proved here; `lem:short-window-row` is not proved.

* `short_window_rows_eq`: `H_T(w) = H_S(w)` from `(H_T(w) - H_S(w)) f = 0`.
* `coefficient_eq_of_rows`: the common compensated row gives equal coefficients.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The two rows agree on every force.**  `H_Z(w) = e_w^T M_{1/U_0} L_Z`, stopped after the
whole touching `w`. -/
theorem short_window_rows_eq (T S : WeakMask n) {t : ℕ} (t0 : 0 < t) (U₀ : PowerSeries HField)
    (u0 : coeff 0 U₀ = 1) (hu : ∀ k < t, coeff k U₀ ∈ lettersBefore t) (w : Fin (n + 1))
    (lowT : ∀ l, T.stopPostRow U₀ w 0 l ∈ lettersBefore t)
    (lowS : ∀ l, S.stopPostRow U₀ w 0 l ∈ lettersBefore t)
    (scalar : ∑ l, (T.stopPostRow U₀ w 0 l - S.stopPostRow U₀ w 0 l) * postForce U₀ t l.val
      = 0) : T.stopPostRow U₀ w 0 = S.stopPostRow U₀ w 0 := by
  funext l
  refine sub_eq_zero.1 (force_separation_from t0 le_rfl U₀ u0 hu
    (fun l => T.stopPostRow U₀ w 0 l - S.stopPostRow U₀ w 0 l)
    (fun l => (lettersBefore t).sub_mem (lowT l) (lowS l))
    (by rw [scalar]; exact (lettersBefore t).zero_mem) l (by omega))

/-- **Equal compensated rows give equal coefficients** for the two continuations `-L_Z g` of a
common load `g`, normalized by the unit. -/
theorem coefficient_eq_of_rows (T S : WeakMask n) (U₀ : PowerSeries HField) (w : Fin (n + 1))
    (rows : T.stopPostRow U₀ w 0 = S.stopPostRow U₀ w 0) (g : Fin (n + 1) → HField) :
    (toep n U₀⁻¹ *ᵥ -(T.inverse *ᵥ g)) w = (toep n U₀⁻¹ *ᵥ -(S.inverse *ᵥ g)) w := by
  have e : ∀ W : WeakMask n,
      (toep n U₀⁻¹ *ᵥ (W.inverse *ᵥ g)) w = W.stopPostRow U₀ w 0 ⬝ᵥ g := by
    intro W
    rw [mulVec_mulVec, stopPostRow_eq]
    change ∑ l, (toep n U₀⁻¹ * W.inverse) w l * g l = ∑ l, postRow U₀ W.inverse w 0 l * g l
    exact sum_congr rfl fun l _ => by simp [postRow]
  rw [mulVec_neg, mulVec_neg, Pi.neg_apply, Pi.neg_apply, e, e, rows]

end SkewExistenceAyb.Forces
