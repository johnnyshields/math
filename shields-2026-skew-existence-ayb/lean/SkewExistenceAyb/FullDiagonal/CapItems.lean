/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Diagonals
import SkewExistenceAyb.Clocks.StripRows

/-!
# `lem:cap-period` on the diagonal list of the turned comparison

`shields-2026-skew-existence-ayb.tex`, `subsec:shifted-center`: the derivative hypothesis of
`lem:cap-period` is the lowest diagonal list of the comparison `(A, B*)`.

* `dh_logRow_eq_diag`: `∂_{h_{i+e}}` of the log row `i` is `X_{i, l-e-i}` of the turned pair.
* `cap_period_of_diagonal`: `lem:cap-period` for a coequal pair whose turned difference vanishes
  below total `l - e` with the lowest diagonal list a cycle.  Applied to `Matched.coequal` it is
  the step on a matched item.
-/

namespace SkewExistenceAyb.FullDiagonal

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words SkewExistenceAyb.ClosingColumn
open SkewExistenceAyb.Clocks SkewExistenceAyb.Clocks.StripRows
open PowerSeries (coeff)

variable {A B : Diagram} {l N d e : ℕ}

/-- The derivative of the log row at its reach is the lowest diagonal list of the turned pair. -/
theorem dh_logRow_eq_diag (h : Coequal A B l) (el : e ≤ l)
    (low : VanishesBelow (ent h.turn.xM) l (l - e)) {i : ℕ} (i0 : 0 < i) (ie : i + e ≤ l) :
    dh (i + e).toPNat' (logRow h.left (isConnectedSkew_rotate h.right) i)
      = diagList (ent h.turn.xM) (l - e) i := by
  have p : (((i + e).toPNat' : ℕ+) : ℕ) = i + e := by
    rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
  have eq := h.turn.reach_eq (m := l - e) (by omega) low (i + e).toPNat' (i := i) (by omega)
    (by rw [p]; omega)
  change coeff i (qS (isConnectedSkew_rotate h.right) (i + e).toPNat')
    - coeff i (qS h.left (i + e).toPNat') = _ at eq
  have dnat : ∀ (a : ℕ+) (m : ℕ), dh a (m : HField) = 0 := fun a m => by
    have := dh_algebraMap a (m : Lambda)
    simpa only [map_natCast, Derivation.map_natCast, map_zero] using this
  have iK : (i : HField) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have m : (i : HField) * logRow h.left (isConnectedSkew_rotate h.right) i
      = coeff i (zlog (isConnectedSkew_rotate h.right)) - coeff i (zlog h.left) := by
    rw [logRow, mul_div_cancel₀ _ iK]
  have c := congrArg (dh (i + e).toPNat') m
  rw [dh_mul, dnat, zero_mul, zero_add, dh_sub, dh_coeff_zlog, dh_coeff_zlog, ← mul_sub, eq] at c
  exact mul_left_cancel₀ iK c

/-- **`lem:cap-period` from the diagonal list** (`subsec:shifted-center`). -/
theorem cap_period_of_diagonal (h : Coequal A B l) {r₀ : ℤ} {b : ZMod d → HField} (hN : l < N)
    (smaller : FirstMarkBelow N) (cyc : CapCycle d e r₀ b) (agree : ∀ i < d,
      uA h.left i = uA h.right i)
    (long : 2 * d ≤ l) (nonzero : b ≠ 0) (center : (d : ℤ) ∣ (l : ℤ) - e - r₀)
    (low : VanishesBelow (ent h.turn.xM) l (l - e))
    (lead : ∀ i, 0 < i → i + e < l → diagList (ent h.turn.xM) (l - e) i = b (i : ZMod d)) :
    IsTranslate A B ∨ ∃ f : ℕ, d ∣ f ∧ 2 ≤ f ∧ f ≤ l / 2 ∧ CommonTemplate f A B ∧
      LagLt h.left (isConnectedSkew_rotate h.right) f := by
  have el : e < d := cyc.e_lt
  have hA : span A = l := h.span_left
  have D : CapData h.left h.right N d e r₀ b :=
    { smaller := smaller
      agree := agree
      long := by rw [hA]; exact long
      nonzero := nonzero
      center := by rw [hA]; exact center
      lead := fun i i0 ie => by
        rw [hA] at ie
        rw [dh_logRow_eq_diag h (by omega) low i0 ie.le]
        exact lead i i0 ie }
  have := cap_period_strip h.left h.right h.schur (by rw [hA]; exact hN) cyc D
  rwa [hA] at this

end SkewExistenceAyb.FullDiagonal
