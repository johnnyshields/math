/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.NonpositiveSquare
import SkewExistenceAyb.Cases.NegativeAffine
import SkewExistenceAyb.Periods.FirstFull

set_option linter.style.longFile 1700

/-!
# The last nonpositive square

The terminal landing in `eq:negative-square` is completed only after the two
transposed terms are added.  The last-square identity is then obtained from an
actual square at an unsafe row, the safe landing, and the leading walk residue.
-/

namespace SkewExistenceAyb.ChangeWords

open Finset

variable {K : Type*} [Field K]

/-- At the true terminal landing, skewness cancels the two landing corrections;
neither terminal value is assigned a periodic completion separately. -/
theorem terminal_landing_correction (a b u v terminal completion : K)
    (skew : b = -a) :
    a * (u - terminal) + b * (v - terminal) =
      a * (u - completion) + b * (v - completion) := by
  rw [skew]
  ring

/-- The arithmetic behind the fitted landing in `eq:negative-square`.
The nonzero partner is above `c - h`; its fitted third exponent therefore gives
`x + y + j < n + h`, even when `c ≥ h`. -/
theorem fitted_landing_bound {n c h s j x y : ℤ}
    (fit : x + y ≤ n + c - s) (partner : c - h < s - j) :
    x + y + j < n + h := by
  omega

/-- If the landing is on the `h`-grid, the strict bound gives the terminal
itself as the only possible nonproper landing. -/
theorem fitted_grid_landing {n h z : ℤ} (_hpos : 0 < h) (hn : h ∣ n)
    (hz : h ∣ z) (bound : z < n + h) : z ≤ n := by
  by_contra hnot
  have hd : h ∣ z - n := dvd_sub hz hn
  have hp : 0 < z - n := by omega
  have := Int.le_of_dvd hp hd
  omega

/-- The positive products vanish with the terminal correction performed in
the sum.  At a proper landing `actual` equals `completed`; at the true terminal
the two multipliers are skew mates.  The two shift equalities are the individual
periods furnished by the cyclic product argument. -/
theorem positive_products_cancel (S : Finset ℕ)
    (a b u v actual completed : ℕ → K)
    (landing : ∀ j ∈ S, actual j = completed j ∨ b j = -a j)
    (first_shift : ∀ j ∈ S, a j * (u j - completed j) = 0)
    (second_shift : ∀ j ∈ S, b j * (v j - completed j) = 0) :
    ∑ j ∈ S, (a j * (u j - actual j) + b j * (v j - actual j)) = 0 := by
  refine sum_eq_zero fun j hj => ?_
  rcases landing j hj with proper | terminal
  · rw [proper, first_shift j hj, second_shift j hj, add_zero]
  · rw [terminal_landing_correction (a j) (b j) (u j) (v j) (actual j)
      (completed j) terminal, first_shift j hj, second_shift j hj, add_zero]

/-- In the nonpositive part of `eq:nonpositive-square`, every positive
shifted grade is inside the active-guard horizon, independently of `q`. -/
theorem nonpositive_guard_horizon {H v μ r : ℤ}
    (positive : -H < v) (ordered : v ≤ μ) (nonpositive : μ ≤ 0)
    (r0 : 0 ≤ r) (grade : r ≤ H + v) :
    0 < H + v ∧ 0 ≤ H + v - r ∧ H + v - r ≤ H := by
  omega

/-- Two intervals obtained from the same-start and equal-landing probes cover
the fitted integer range whenever their overlap inequality holds. -/
theorem two_probe_ranges_cover {lo hi P j : ℤ} (room : 2 * P ≤ hi - lo + 1) :
    j ≤ hi - P ∨ lo + P ≤ j := by
  omega

/-- The cost-three history in the concrete non-tie square lands at the true
site six.  Its bound uses the surviving partner, not a completion at a
nonphysical index. -/
theorem noncoincident_positive_landing :
    (0 : ℤ) + 3 + 3 < 90 + 3 ∧ (0 : ℤ) + 3 + 3 < 90 := by
  have h := fitted_landing_bound (n := 90) (c := 2) (h := 3) (s := 5) (j := 3)
    (x := 0) (y := 3) (by norm_num) (by norm_num)
  exact ⟨h, by norm_num⟩

/-- A complete fitted `q`-block transports the actual vanishing of an early
grid partner to its cyclic representative. -/
theorem zero_cycle_of_fitted {q n H c ct k : ℕ} [NeZero q]
    (W : ℕ → ℤ → K) (F : ℕ → ZMod q → K)
    (fit : (q : ℤ) - 1 ≤ top n ct k)
    (per : ∀ z : ℤ, -(H : ℤ) - c ≤ z → z ≤ top n ct k → W k z = F k z)
    (vanish : ∀ z, W k z = 0) :
    ∀ g, F k g = 0 := by
  intro g
  have v := ZMod.val_lt g
  have h := per (g.val : ℤ) (by omega) (by omega)
  rw [vanish, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h.symm

/-- Earlier-grade adapter with the corrected surviving-partner bound.  A
partner below `ct` vanishes on the whole grid, so it needs no landing bound.
For a surviving partner the true fit gives a landing at or below `n`; at
`n` the two transposed coefficients cancel.  In particular this imposes no
separate `land` hypothesis on the leading or vanishing partners. -/
theorem positive_eq_of_surviving_partners
    (C W : ℕ → ℤ → K) {n q H c ct w : ℕ} (F : ℕ → ZMod q → K)
    (skew : ∀ (j : ℕ) (x : ℤ), C j x = -C j (n - j - x))
    (per : ∀ w', 1 ≤ w' → w' < w → ∀ z : ℤ,
      -(H : ℤ) - c ≤ z → z ≤ top n ct w' → W w' z = F w' z)
    (zeroW : ∀ w', 1 ≤ w' → w' < ct → ∀ z, W w' z = 0)
    (zeroF : ∀ w', 1 ≤ w' → w' < ct → ∀ g, F w' g = 0)
    {x y : ℤ} (xl : -(H : ℤ) - c ≤ x) (xt : x ≤ top n ct w)
    (yl : -(H : ℤ) - c ≤ y) (yt : y ≤ top n ct w)
    (sl : -(H : ℤ) - c ≤ x + y) (st : x + y ≤ top n ct w) :
    ∑ j ∈ Ico 1 w, (C j x * (W (w - j) y - W (w - j) (x + y + j))
          + C j y * (W (w - j) x - W (w - j) (x + y + j)))
      = NonpositiveData.R C F w x y + NonpositiveData.R C F w y x := by
  unfold NonpositiveData.R
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  by_cases small : w - j < ct
  · simp only [zeroW (w - j) (by omega) small, zeroF (w - j) (by omega) small,
      sub_self, mul_zero, add_zero]
  have mono : top n ct w ≤ top n ct (w - j) := by
    unfold top
    omega
  have px := per (w - j) (by omega) (by omega) x xl (xt.trans mono)
  have py := per (w - j) (by omega) (by omega) y yl (yt.trans mono)
  have cz : ((x + y + j : ℤ) : ZMod q) = (y : ZMod q) + ((x : ZMod q) + j) := by
    push_cast
    ring
  have cz' : (x : ZMod q) + ((y : ZMod q) + j) = (y : ZMod q) + ((x : ZMod q) + j) := by
    ring
  rw [px, py, cz', ← cz]
  have le_n : x + y + j ≤ n := by
    unfold top at st
    omega
  rcases lt_or_eq_of_le le_n with lt' | eqn
  · have zt : x + y + j ≤ top n ct (w - j) := by
      unfold top at st ⊢
      omega
    rw [per (w - j) (by omega) (by omega) (x + y + j) (by omega) zt]
  · have sk : C j y = -C j x := by
      rw [skew j y, show (n : ℤ) - j - y = x by omega]
    rw [sk]
    ring

/-- The earlier-grade small-cycle induction using the corrected physical
landing conversion.  The square is required only on the fitted first `q`
representatives, and lower cyclic values and small-partner vanishing are
explicit. -/
theorem corrected_small_cycle_shifts [CharZero K] {n q H c ct N : ℕ} [NeZero q]
    (C W : ℕ → ℤ → K) (F : ℕ → ZMod q → K)
    (room : ∀ w, 1 ≤ w → w ≤ N → (2 : ℤ) * (q - 1 : ℕ) ≤ top n ct w)
    (lead : ∀ x : ℤ, 0 ≤ x → x < q → C 0 x = 0)
    (skew : ∀ (j : ℕ) (x : ℤ), C j x = -C j (n - j - x))
    (per : ∀ w' w, 1 ≤ w' → w' < w → w ≤ N → ∀ z : ℤ,
      -(H : ℤ) - c ≤ z → z ≤ top n ct w' → W w' z = F w' z)
    (zeroW : ∀ w', 1 ≤ w' → w' < ct → ∀ z, W w' z = 0)
    (zeroF : ∀ w', 1 ≤ w' → w' < ct → ∀ g, F w' g = 0)
    (square : ∀ w, 1 ≤ w → w ≤ N → ∀ x y : ℤ, 0 ≤ x → x < q → 0 ≤ y → y < q →
      C 0 x * (W w y - W w (x + y)) + C 0 y * (W w x - W w (x + y))
        + ∑ j ∈ Ico 1 w, (C j x * (W (w - j) y - W (w - j) (x + y + j))
          + C j y * (W (w - j) x - W (w - j) (x + y + j))) = 0) :
    ∀ w ≤ N, ∀ j, 0 < j → j < w → ∀ x : ZMod q,
      C j (x.val : ℤ) ≠ 0 → ∀ g : ZMod q, F (w - j) (g + (x + j)) = F (w - j) g := by
  apply individual_shifts (fun j x => C j (x.val : ℤ)) F (fun j => (j : ZMod q)) N
  intro w wN x y _
  by_cases w0 : w = 0
  · simp [w0]
  have w1 : 1 ≤ w := by omega
  have vx := x.val_lt
  have vy := y.val_lt
  have bound := room w w1 wN
  have h := square w w1 wN x.val y.val (by omega) (by omega) (by omega) (by omega)
  have conv := positive_eq_of_surviving_partners C W F skew
    (fun a a1 aw z zl zt => per a w a1 aw wN z zl zt) zeroW zeroF
    (x := (x.val : ℤ)) (y := (y.val : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [lead (x.val : ℤ) (by omega) (by omega), lead (y.val : ℤ) (by omega) (by omega),
    zero_mul, zero_mul, zero_add, zero_add, conv] at h
  unfold NonpositiveData.R at h
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [← neg_eq_zero, ← h, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [diffMatrix]
  rw [show y + x + (j : ZMod q) = y + (x + j) by ring,
    show x + y + (j : ZMod q) = x + (y + j) by ring]
  ring

/-- The unsafe-row square, with its actual positive products still visible.
The guard kills the leading coefficient on the unsafe row.  The safe landing
and the positive-product cancellation turn the square into the affine-lift
relation; no value at a missing axis is inserted. -/
theorem affine_from_square (cp cq wunsafe wsafe cl cr positive : K)
    (square : cp * (wunsafe - wsafe) + positive + cq * (cl - cr) = 0)
    (positive_zero : positive = 0) :
    cp * (wunsafe - wsafe) + cq * (cl - cr) = 0 := by
  simpa [positive_zero] using square

/-- The leading-equation walk yields the residue from its actual edge
equations.  The allowed shifts need not contain `1`: they are closed under
reflection and generate together with the list length. -/
theorem leading_walk_from_edges [CharZero K] {M : ℕ} (hM : 2 ≤ M) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 0 < j ∧ j < M) (hsym : ∀ j ∈ S, M - j ∈ S)
    (hgcd : Nat.gcd M (S.gcd id) = 1) (E D : ℕ → K)
    (edges : ∀ j ∈ S, ∀ i, i + j < M → E (i + j) - E i = D j)
    (p : K) (k : ℕ) (hk : k < M) :
    (p * k) * (E 0 - E 1) = p * (E 0 - E k) := by
  obtain ⟨κ, hκ⟩ := SkewExistenceAyb.Coefficient.affine_lift hM S hS hsym hgcd E D edges
  have e1 := hκ 1 (by omega)
  have ek := hκ k hk
  linear_combination -p * k * e1 + p * ek

/-- The leading-walk residue follows from the affine increments at the two
actual lifts.  This uses the same slope at `p` and `Q`, as supplied by the
walk in `eq:first-active-walk`, and does not divide by either scalar. -/
theorem leading_walk_of_affine (p Q κ cl cpLift cQLift : K)
    (at_p : cpLift - cl = κ * p)
    (at_Q : cQLift - cl = κ * Q) :
    Q * (cl - cpLift) = p * (cl - cQLift) := by
  linear_combination -Q * at_p + p * at_Q

/-- The identity of `eq:nonpositive-square` follows from the actual unsafe
square and the residue supplied by the leading-equation walk.  `safe` identifies
the safe landing with the value at `-H`; the walk is the relation between the
`p` and `Q` differences, not the asserted last-square identity. -/
theorem last_square_identity (p Q : K) (cp uq wunsafe wlanding wminus cl cpLift cQLift : K)
    (square : cp * (wunsafe - wlanding) + uq * (cl - cQLift) = 0)
    (safe : wlanding = wminus)
    (leading_walk : Q * (cl - cpLift) = p * (cl - cQLift)) :
    Q * uq * (cl - cpLift) + p * cp * (wunsafe - wminus) = 0 := by
  rw [safe] at square
  linear_combination p * square + uq * leading_walk

/-- The last-square identity directly from the uncorrected finite sum in the
physical square.  The hypotheses `landing`, `first_shift`, and `second_shift`
are the fitted-landing and earlier-cycle obligations; `leading_walk` is the
independent residue of the leading equation. -/
theorem last_square_from_physical_sum (p Q : K)
    (cp uq wunsafe wlanding wminus cl cpLift cQLift : K) (S : Finset ℕ)
    (a b u v actual completed : ℕ → K)
    (landing : ∀ j ∈ S, actual j = completed j ∨ b j = -a j)
    (first_shift : ∀ j ∈ S, a j * (u j - completed j) = 0)
    (second_shift : ∀ j ∈ S, b j * (v j - completed j) = 0)
    (square : cp * (wunsafe - wlanding)
      + (∑ j ∈ S, (a j * (u j - actual j) + b j * (v j - actual j)))
      + uq * (cl - cQLift) = 0)
    (safe : wlanding = wminus)
    (leading_walk : Q * (cl - cpLift) = p * (cl - cQLift)) :
    Q * uq * (cl - cpLift) + p * cp * (wunsafe - wminus) = 0 := by
  have positive := positive_products_cancel S a b u v actual completed landing first_shift
    second_shift
  exact last_square_identity p Q cp uq wunsafe wlanding wminus cl cpLift cQLift
    (affine_from_square cp uq wunsafe wlanding cl cQLift _ square positive) safe leading_walk

/-- The mixed unsafe value equals its reference if the two actual probe values
agree, provided the characteristic-zero scalar and leading multiplier are
nonzero. -/
theorem unsafe_eq_of_probe (p Q : K) (cp uq wunsafe wlanding wminus cl cpLift cQLift : K)
    (pne : p ≠ 0) (cpne : cp ≠ 0)
    (square : cp * (wunsafe - wlanding) + uq * (cl - cQLift) = 0)
    (safe : wlanding = wminus)
    (leading_walk : Q * (cl - cpLift) = p * (cl - cQLift))
    (probe : cl = cpLift) : wunsafe = wminus := by
  have h := last_square_identity p Q cp uq wunsafe wlanding wminus cl cpLift cQLift
    square safe leading_walk
  rw [probe, sub_self, mul_zero, zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero pne cpne))

end SkewExistenceAyb.ChangeWords

namespace SkewExistenceAyb.Induction

open Finset

/-- An earlier nonzero layer on a grid leg has its cost on the same grid. -/
theorem NegativeGcd.layer_cost_local {Y : ℕ → ℕ → HField} {n p q l : ℕ}
    (L : NegativeGcd Y n p q l) {a s : ℕ} (la : l ∣ a) (sq : s < q)
    (ne : Guard.layer Y n s a ≠ 0) : l ∣ s := by
  unfold Guard.layer at ne
  split_ifs at ne with fit
  swap
  · exact absurd rfl ne
  have other := (L.grid s sq a (n + s - a) (by omega) ne).2
  have h := dvd_add other la
  rw [Nat.sub_add_cancel fit] at h
  exact (Nat.dvd_add_right L.dvd_n).1 h

/-- The physical grid hypothesis through the tested cost kills precisely the
private layers needed in the regular comparison. -/
theorem private_layers_of_local_grid {Y : ℕ → ℕ → HField} {n l w : ℕ}
    (grid : ∀ t ≤ w, ∀ I J, I + J = n + t → Y I J ≠ 0 → l ∣ I) :
    ∀ t ≤ w, ∀ d, ¬l ∣ d → Guard.layer Y n t d = 0 := by
  intro t tw d off
  unfold Guard.layer
  split_ifs with fit
  · by_contra ne
    exact off (grid t tw d (n + t - d) (by omega) ne)
  · rfl

/-- Probe differences on `q`-costs disappear by the partner's `q`-period;
at every other cost the two actual probe coefficients agree. -/
theorem local_probe_cancellation {K : Type*} [Field K] (S : Finset ℕ)
    (a b : ℕ → K) (f : ℕ → ℤ → K) (shift : ℕ → ℤ) (q y : ℤ)
    (probe : ∀ j ∈ S, a j ≠ b j → q ∣ shift j)
    (period : ∀ j ∈ S, q ∣ shift j → f j (y + shift j) = f j y) :
    ∑ j ∈ S, a j * (f j y - f j (y + shift j)) =
      ∑ j ∈ S, b j * (f j y - f j (y + shift j)) := by
  refine sum_congr rfl fun j hj => ?_
  by_cases same : a j = b j
  · rw [same]
  · rw [period j hj (probe j hj same), sub_self, mul_zero, mul_zero]

/-- Two actual fitted probe equations give the new `p`-step when all positive
terms cancel separately.  At an unequal probe coefficient the corresponding
earlier partner difference is zero; at an equal coefficient the earlier
partner's two landings agree. -/
theorem step_from_probe_equations {K : Type*} [Field K] (N : ℕ)
    (a b u v z : ℕ → K) (anchor : a 0 = b 0) (nonzero : a 0 ≠ 0)
    (eq1 : ∑ j ∈ range (N + 1), a j * (u j - v j) = 0)
    (eq2 : ∑ j ∈ range (N + 1), b j * (u j - z j) = 0)
    (landings : ∀ j, 0 < j → j ≤ N → v j = z j)
    (unequal : ∀ j, 0 < j → j ≤ N → a j ≠ b j → u j = v j) :
    v 0 = z 0 := by
  have tail : ∀ j ∈ range (N + 1), j ≠ 0 →
      a j * (u j - v j) = b j * (u j - z j) := by
    intro j hj j0
    have jN : j ≤ N := by rw [mem_range] at hj; omega
    rw [← landings j (by omega) jN]
    by_cases same : a j = b j
    · rw [same]
    · rw [unequal j (by omega) jN same, sub_self, mul_zero, mul_zero]
  have diff : ∑ j ∈ range (N + 1),
      (a j * (u j - v j) - b j * (u j - z j)) = 0 := by
    rw [sum_sub_distrib, eq1, eq2, sub_self]
  rw [sum_eq_single 0] at diff
  · rw [← anchor] at diff
    have h : a 0 * (z 0 - v 0) = 0 := by linear_combination diff
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left nonzero)).symm
  · intro j hj j0
    rw [tail j hj j0, sub_self]
  · intro h
    exact absurd (mem_range.2 (by omega)) h

/-- Sparse form: a predecessor landing is required only when its actual
multiplier is nonzero. -/
theorem step_from_sparse_probe_equations {K : Type*} [Field K] (N : ℕ)
    (a b u v z : ℕ → K) (anchor : a 0 = b 0) (nonzero : a 0 ≠ 0)
    (eq1 : ∑ j ∈ range (N + 1), a j * (u j - v j) = 0)
    (eq2 : ∑ j ∈ range (N + 1), b j * (u j - z j) = 0)
    (landings : ∀ j, 0 < j → j ≤ N → b j ≠ 0 → v j = z j)
    (unequal : ∀ j, 0 < j → j ≤ N → a j ≠ b j → u j = v j) :
    v 0 = z 0 := by
  have tail : ∀ j ∈ range (N + 1), j ≠ 0 →
      a j * (u j - v j) = b j * (u j - z j) := by
    intro j hj j0
    have jN : j ≤ N := by rw [mem_range] at hj; omega
    by_cases bz : b j = 0
    · by_cases az : a j = 0
      · simp [az, bz]
      · have ne : a j ≠ b j := by rw [bz]; exact az
        rw [unequal j (by omega) jN ne, sub_self, mul_zero, bz, zero_mul]
    · rw [← landings j (by omega) jN bz]
      by_cases same : a j = b j
      · rw [same]
      · rw [unequal j (by omega) jN same, sub_self, mul_zero, mul_zero]
  have diff : ∑ j ∈ range (N + 1),
      (a j * (u j - v j) - b j * (u j - z j)) = 0 := by
    rw [sum_sub_distrib, eq1, eq2, sub_self]
  rw [sum_eq_single 0] at diff
  · rw [← anchor] at diff
    have h : a 0 * (z 0 - v 0) = 0 := by linear_combination diff
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left nonzero)).symm
  · intro j hj j0
    rw [tail j hj j0, sub_self]
  · intro h
    exact absurd (mem_range.2 (by omega)) h

/-- Equal-landing companion to `step_from_probe_equations`. -/
theorem step_from_equal_landing_equations {K : Type*} [Field K] (N : ℕ)
    (a b u v z : ℕ → K) (anchor : a 0 = b 0) (nonzero : a 0 ≠ 0)
    (eq1 : ∑ j ∈ range (N + 1), a j * (u j - v j) = 0)
    (eq2 : ∑ j ∈ range (N + 1), b j * (z j - v j) = 0)
    (starts : ∀ j, 0 < j → j ≤ N → u j = z j)
    (unequal : ∀ j, 0 < j → j ≤ N → a j ≠ b j → u j = v j) :
    u 0 = z 0 := by
  have first : ∑ j ∈ range (N + 1), a j * (v j - u j) = 0 := by
    rw [← neg_eq_zero, ← eq1, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  have second : ∑ j ∈ range (N + 1), b j * (v j - z j) = 0 := by
    rw [← neg_eq_zero, ← eq2, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  exact step_from_probe_equations N a b v u z anchor nonzero first second starts
    (fun j hj jN ne => (unequal j hj jN ne).symm)

/-- A fitted non-tie square with a genuine positive-cost term.  Costs one
and two vanish by the actual grid, while the cost-three multiplier is retained. -/
theorem Guard.noncoincident_positive_square {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 90 1 24) (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0) :
    Guard.layer Y 90 0 87 * (X 90 11 - X 87 14)
      + Guard.layer Y 90 3 90 * (X 87 11 - X 84 14)
      + Guard.layer Y 90 3 87 * (X 90 8 - X 84 14) = 0 := by
  have za : X 90 6 = 0 := by
    by_contra ne
    have h := G.supp 90 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have zb : X 87 9 = 0 := by
    by_contra ne
    have h := G.supp 87 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have z1a : Guard.layer Y 90 1 90 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 90) (s := 1) (by norm_num) (by norm_num) ne
    norm_num at h
  have z1b : Guard.layer Y 90 1 87 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 87) (s := 1) (by norm_num) (by norm_num) ne
    norm_num at h
  have z2a : Guard.layer Y 90 2 90 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 90) (s := 2) (by norm_num) (by norm_num) ne
    norm_num at h
  have z2b : Guard.layer Y 90 2 87 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 87) (s := 2) (by norm_num) (by norm_num) ne
    norm_num at h
  have sq := G.negative_square (q := 6) (l := 3) (r := 2) (w := 3)
    (M := 98) (a := 90) (b := 87) (c := 14) L pol lower (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by simpa only [Nat.reduceSub] using za, by simpa only [Nat.reduceSub] using zb⟩)
  norm_num only [Nat.reduceAdd, Nat.reduceSub, sum_range_succ, sum_range_zero,
    z1a, z1b, z2a, z2b, zero_mul, zero_add, add_zero, sub_self, mul_zero] at sq
  linear_combination sq

/-- The diagonal first-cycle square proves the cost-three shift directly;
the two identical physical placements contribute the factor two. -/
theorem Guard.noncoincident_diagonal_positive_shift {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 90 1 24) (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0) :
    Guard.layer Y 90 3 90 * (X 90 8 - X 87 11) = 0 := by
  have za : X 90 6 = 0 := by
    by_contra ne
    have h := G.supp 90 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have z1 : Guard.layer Y 90 1 90 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 90) (s := 1) (by norm_num) (by norm_num) ne
    norm_num at h
  have z2 : Guard.layer Y 90 2 90 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 90) (s := 2) (by norm_num) (by norm_num) ne
    norm_num at h
  have sq := G.negative_square (q := 6) (l := 3) (r := 2) (w := 3)
    (M := 98) (a := 90) (b := 90) (c := 11) L pol lower (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by simpa only [Nat.reduceSub] using za, by simpa only [Nat.reduceSub] using za⟩)
  norm_num only [Nat.reduceAdd, Nat.reduceSub, sum_range_succ, sum_range_zero,
    z1, z2, zero_mul, zero_add, add_zero, sub_self, mul_zero] at sq
  have h : (2 : HField) * (Guard.layer Y 90 3 90 * (X 90 8 - X 87 11)) = 0 := by
    linear_combination sq
  exact (mul_eq_zero.1 h).resolve_left two_ne_zero

/-- The other diagonal of the physical first-cycle square, with its positive
history retained. -/
theorem Guard.noncoincident_second_diagonal_square {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 90 1 24) (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0) :
    Guard.layer Y 90 0 87 * (X 87 14 - X 84 17)
      + Guard.layer Y 90 3 87 * (X 87 11 - X 81 17) = 0 := by
  have za : X 87 9 = 0 := by
    by_contra ne
    have h := G.supp 87 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have z1 : Guard.layer Y 90 1 87 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 87) (s := 1) (by norm_num) (by norm_num) ne
    norm_num at h
  have z2 : Guard.layer Y 90 2 87 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 87) (s := 2) (by norm_num) (by norm_num) ne
    norm_num at h
  have sq := G.negative_square (q := 6) (l := 3) (r := 2) (w := 3)
    (M := 98) (a := 87) (b := 87) (c := 17) L pol lower (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by simpa only [Nat.reduceSub] using za, by simpa only [Nat.reduceSub] using za⟩)
  norm_num only [Nat.reduceAdd, Nat.reduceSub, sum_range_succ, sum_range_zero,
    z1, z2, zero_mul, zero_add, add_zero, sub_self, mul_zero] at sq
  have h : (2 : HField) * (Guard.layer Y 90 0 87 * (X 87 14 - X 84 17)
      + Guard.layer Y 90 3 87 * (X 87 11 - X 81 17)) = 0 := by
    linear_combination sq
  exact (mul_eq_zero.1 h).resolve_left two_ne_zero

/-- A non-tie physical square whose cost-three partner lands exactly at the
true terminal.  The zero-exponent entry is kept in the equation. -/
theorem Guard.noncoincident_terminal_square {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 90 1 24) (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0) :
    Guard.layer Y 90 0 51 * (X 42 59 - X 3 98)
      + Guard.layer Y 90 0 42 * (X 51 50 - X 3 98)
      + Guard.layer Y 90 3 51 * (X 42 56 - X 0 98)
      + Guard.layer Y 90 3 42 * (X 51 47 - X 0 98) = 0 := by
  have za : X 51 45 = 0 := by
    by_contra ne
    have h := G.supp 51 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have zb : X 42 54 = 0 := by
    by_contra ne
    have h := G.supp 42 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have z1a : Guard.layer Y 90 1 51 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 51) (s := 1) (by norm_num) (by norm_num) ne
    norm_num at h
  have z1b : Guard.layer Y 90 1 42 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 42) (s := 1) (by norm_num) (by norm_num) ne
    norm_num at h
  have z2a : Guard.layer Y 90 2 51 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 51) (s := 2) (by norm_num) (by norm_num) ne
    norm_num at h
  have z2b : Guard.layer Y 90 2 42 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 42) (s := 2) (by norm_num) (by norm_num) ne
    norm_num at h
  have sq := G.negative_square (q := 6) (l := 3) (r := 2) (w := 3)
    (M := 98) (a := 51) (b := 42) (c := 98) L pol lower (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by simpa only [Nat.reduceSub] using za, by simpa only [Nat.reduceSub] using zb⟩)
  norm_num only [Nat.reduceAdd, Nat.reduceSub, sum_range_succ, sum_range_zero,
    z1a, z1b, z2a, z2b, zero_mul, zero_add, add_zero, sub_self, mul_zero] at sq
  linear_combination sq

/-- A separately fitted tie square with the cost-three history retained.
No `q ≤ H` premise is used. -/
theorem Guard.tie_positive_square {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 96 1 24) (L : NegativeGcd Y 96 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0) :
    Guard.layer Y 96 0 93 * (X 96 5 - X 93 8)
      + Guard.layer Y 96 3 96 * (X 93 5 - X 90 8)
      + Guard.layer Y 96 3 93 * (X 96 2 - X 90 8) = 0 := by
  have za : X 96 0 = 0 := by rw [G.skX, G.rowX, neg_zero]
  have zb : X 93 3 = 0 := by
    by_contra ne
    have h := G.supp 93 (by norm_num) (by simpa only [Nat.reduceSub] using ne)
    norm_num at h
  have z1a : Guard.layer Y 96 1 96 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 96) (s := 1) (by norm_num) (by norm_num) ne
    norm_num at h
  have z1b : Guard.layer Y 96 1 93 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 93) (s := 1) (by norm_num) (by norm_num) ne
    norm_num at h
  have z2a : Guard.layer Y 96 2 96 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 96) (s := 2) (by norm_num) (by norm_num) ne
    norm_num at h
  have z2b : Guard.layer Y 96 2 93 = 0 := by
    by_contra ne
    have h := L.layer_cost_local (a := 93) (s := 2) (by norm_num) (by norm_num) ne
    norm_num at h
  have sq := G.negative_square (q := 6) (l := 3) (r := 2) (w := 3)
    (M := 98) (a := 96) (b := 93) (c := 8) L pol lower (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by simpa only [Nat.reduceSub] using za, by simpa only [Nat.reduceSub] using zb⟩)
  norm_num only [Nat.reduceAdd, Nat.reduceSub, sum_range_succ, sum_range_zero,
    z1a, z1b, z2a, z2b, zero_mul, zero_add, add_zero, sub_self, mul_zero] at sq
  linear_combination sq

/-- The physical regular shift using only the actual older private coefficients.
Unlike `Guard.negative_shift`, neither the cost horizon nor the target grade
is bounded by `q`: the guard is used only through `w ≤ m - n`. -/
theorem Guard.negative_shift_local {X Y : ℕ → ℕ → HField} {m n p l r w a j M : ℕ}
    (G : Guard X Y m n 1 p) (lp : l ∣ p) (ln : l ∣ n)
    (private_zero : ∀ t ≤ w, ∀ d, ¬l ∣ d → Guard.layer Y n t d = 0)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (mM : m + r ≤ M)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (wH : w ≤ m - n) (la : l ∣ a) (am : a ≤ m) (aj : a ≤ n + j) (_rj : r ≤ j)
    (fit : j + n + w - a ≤ m + r) (jm : j ≤ m + r)
    (hj : ¬(l : ℤ) ∣ (j : ℤ) - r) (hw : ¬l ∣ j + w) :
    ∑ s ∈ range (w + 1), Guard.layer Y n s a
      * (X (m + r - j) (j + (w - s)) - X (m + r - (j + n + s - a)) (j + n + w - a)) = 0 := by
  by_cases zero : ∀ s ≤ w, Guard.layer Y n s a = 0
  · exact sum_eq_zero fun s hs => by rw [zero s (by rw [mem_range] at hs; omega), zero_mul]
  push Not at zero
  obtain ⟨s₀, sw, ne⟩ := zero
  have nm := G.nm
  set b := m + r - j with hb
  set c := j + n + w - a with hc
  have sum : a + b + c = m + n + (r + w) := by omega
  have ln' : (l : ℤ) ∣ (n : ℤ) := by exact_mod_cast ln
  have lb : ¬l ∣ b := by
    intro d
    have d' : (l : ℤ) ∣ (b : ℤ) := by exact_mod_cast d
    have lm : (l : ℤ) ∣ (m : ℤ) := by exact_mod_cast lp.trans G.p_dvd
    have := dvd_sub lm d'
    rw [show (m : ℤ) - b = (j : ℤ) - r by omega] at this
    exact hj this
  have lc : ¬l ∣ c := by
    intro d
    refine hw ?_
    have d' : (l : ℤ) ∣ (c : ℤ) := by exact_mod_cast d
    have a' : (l : ℤ) ∣ (a : ℤ) := by exact_mod_cast la
    have := dvd_sub (dvd_add d' a') ln'
    rw [show (c : ℤ) + a - n = ((j + w : ℕ) : ℤ) by push_cast; omega] at this
    exact_mod_cast this
  have aa : X a (m - a) = 0 := by
    by_contra h
    exact ne ((G.active_guard s₀ (by omega) a am).1 h)
  have row0 : ∀ i, X i 0 = 0 := fun i => by rw [G.skX, G.rowX, neg_zero]
  have off : ∀ d, ¬l ∣ d → X d (m - d) = 0 := fun d nd => by
    rcases le_or_gt d m with dm | dm
    · by_contra h
      exact nd (lp.trans (G.supp d dm h))
    · rw [Nat.sub_eq_zero_of_le dm.le]
      exact row0 _
  have ab := off b lb
  have ac := off c lc
  have dead : ∀ a' b' c' : ℕ, a' + b' + c' = m + n + (r + w) → ¬l ∣ c' →
      X a' (m - a') = 0 → X b' (m - b') = 0 →
      ∑ i ∈ range (b' + 1), X a' i * Y (b' - i) c' + ∑ i ∈ range (a' + 1), X i b' * Y c' (a' - i)
        = 0 := by
    intro a' b' c' sum' nc za zb
    rw [G.half_all sum']
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · have : X (m - b') b' = 0 := by
        rcases le_or_gt b' m with h | h
        · rw [G.skX, zb, neg_zero]
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact G.rowX _
      rw [Nat.add_zero, this, za, sub_zero, zero_mul]
    rcases lt_or_ge u r with c1 | c1
    · have h1 : X (m + u - b') b' = 0 := by
        rcases le_or_gt b' (m + u) with h | h
        · exact lower _ _ (by omega) (by omega)
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact G.rowX _
      have h2 : X a' (m + u - a') = 0 := by
        rcases le_or_gt a' (m + u) with h | h
        · exact lower _ _ (by omega) (by omega)
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact row0 _
      rw [h1, h2, sub_zero, zero_mul]
    rw [private_zero _ (by omega) c' nc, mul_zero]
  have am' : a ≤ M := by omega
  have pol' := pol a am' b (by omega) c (by omega)
  rw [dead a b c sum lc aa ab, dead c a b (by omega) lb ac aa, zero_add, add_zero] at pol'
  rw [G.half_all (show b + c + a = m + n + (r + w) by omega)] at pol'
  have split : r + w + 1 = r + (w + 1) := by omega
  rw [split, sum_range_add] at pol'
  have low : ∑ u ∈ range r, (X (m + u - c) c - X b (m + u - b)) * Guard.layer Y n (r + w - u) a
      = 0 := by
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · have : X (m - c) c = 0 := by
        rcases le_or_gt c m with h | h
        · rw [G.skX, ac, neg_zero]
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact G.rowX _
      rw [Nat.add_zero, this, ab, sub_zero, zero_mul]
    · have h1 : X (m + u - c) c = 0 := by
        rcases le_or_gt c (m + u) with h | h
        · exact lower _ _ (by omega) (by omega)
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact G.rowX _
      have h2 : X b (m + u - b) = 0 := by
        rcases le_or_gt b (m + u) with h | h
        · exact lower _ _ (by omega) (by omega)
        · rw [Nat.sub_eq_zero_of_le h.le]
          exact row0 _
      rw [h1, h2, sub_zero, zero_mul]
  rw [low, zero_add, ← sum_range_reflect] at pol'
  rw [← neg_eq_zero, ← sum_neg_distrib, ← pol']
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  have e : w + 1 - 1 - s = w - s := by omega
  rw [e, show r + w - (r + (w - s)) = s by omega, show m + (r + (w - s)) - b = j + (w - s) by omega]
  by_cases h : a ≤ n + s
  · rw [show m + (r + (w - s)) - c = m + r - (j + n + s - a) by omega]
    ring
  · have : Guard.layer Y n s a = 0 := ite_eq_right h
    rw [this]
    ring

/-- The two physical same-start probe comparisons, with their exact fitted
landings.  The hypotheses on positive costs are precisely the older
`p`-steps and the `q`-steps needed when the actual probe entries differ. -/
theorem Guard.negative_two_probes_local {X Y : ℕ → ℕ → HField}
    {m n p l r w t j M : ℕ}
    (G : Guard X Y m n 1 p) (lp : l ∣ p) (ln : l ∣ n) (lt : l ∣ t)
    (private_zero : ∀ s ≤ w, ∀ d, ¬l ∣ d → Guard.layer Y n s d = 0)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (mM : m + r ≤ M)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (wH : w ≤ m - n) (tn : t + p ≤ n) (rj : r ≤ j) (jm : j ≤ m + r)
    (fit1 : j + n + w - (n - t) ≤ m + r)
    (fit2 : j + n + w - (n - t - p) ≤ m + r)
    (hj : ¬(l : ℤ) ∣ (j : ℤ) - r) (hw : ¬l ∣ j + w)
    (anchor : Guard.layer Y n 0 (n - t) = Guard.layer Y n 0 (n - t - p))
    (nonzero : Guard.layer Y n 0 (n - t) ≠ 0)
    (landings : ∀ s, 0 < s → s ≤ w →
      X (m + r - (j + n + s - (n - t))) (j + n + w - (n - t)) =
      X (m + r - (j + n + s - (n - t - p))) (j + n + w - (n - t - p)))
    (unequal : ∀ s, 0 < s → s ≤ w →
      Guard.layer Y n s (n - t) ≠ Guard.layer Y n s (n - t - p) →
      X (m + r - j) (j + (w - s)) =
        X (m + r - (j + n + s - (n - t))) (j + n + w - (n - t))) :
    X (m + r - (j + n - (n - t))) (j + n + w - (n - t)) =
      X (m + r - (j + n - (n - t - p))) (j + n + w - (n - t - p)) := by
  have nm := G.nm
  have la1 : l ∣ n - t := Nat.dvd_sub ln lt
  have la2 : l ∣ n - t - p := Nat.dvd_sub la1 lp
  have eq1 := G.negative_shift_local lp ln private_zero pol mM lower wH la1 (by omega)
    (by omega) rj fit1 jm hj hw
  have eq2 := G.negative_shift_local lp ln private_zero pol mM lower wH la2 (by omega)
    (by omega) rj fit2 jm hj hw
  have step := step_from_probe_equations w
    (fun s => Guard.layer Y n s (n - t)) (fun s => Guard.layer Y n s (n - t - p))
    (fun s => X (m + r - j) (j + (w - s)))
    (fun s => X (m + r - (j + n + s - (n - t))) (j + n + w - (n - t)))
    (fun s => X (m + r - (j + n + s - (n - t - p))) (j + n + w - (n - t - p)))
    anchor nonzero eq1 eq2 landings unequal
  simpa only [Nat.add_zero] using step

/-- Sparse actual same-start comparison: only nonzero probe multipliers
require the earlier `p`-step. -/
theorem Guard.negative_two_probes_sparse {X Y : ℕ → ℕ → HField}
    {m n p l r w t j M : ℕ}
    (G : Guard X Y m n 1 p) (lp : l ∣ p) (ln : l ∣ n) (lt : l ∣ t)
    (private_zero : ∀ s ≤ w, ∀ d, ¬l ∣ d → Guard.layer Y n s d = 0)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (mM : m + r ≤ M)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (wH : w ≤ m - n) (tn : t + p ≤ n) (rj : r ≤ j) (jm : j ≤ m + r)
    (fit1 : j + n + w - (n - t) ≤ m + r)
    (fit2 : j + n + w - (n - t - p) ≤ m + r)
    (hj : ¬(l : ℤ) ∣ (j : ℤ) - r) (hw : ¬l ∣ j + w)
    (anchor : Guard.layer Y n 0 (n - t) = Guard.layer Y n 0 (n - t - p))
    (nonzero : Guard.layer Y n 0 (n - t) ≠ 0)
    (landings : ∀ s, 0 < s → s ≤ w → Guard.layer Y n s (n - t - p) ≠ 0 →
      X (m + r - (j + n + s - (n - t))) (j + n + w - (n - t)) =
      X (m + r - (j + n + s - (n - t - p))) (j + n + w - (n - t - p)))
    (unequal : ∀ s, 0 < s → s ≤ w →
      Guard.layer Y n s (n - t) ≠ Guard.layer Y n s (n - t - p) →
      X (m + r - j) (j + (w - s)) =
        X (m + r - (j + n + s - (n - t))) (j + n + w - (n - t))) :
    X (m + r - (j + n - (n - t))) (j + n + w - (n - t)) =
      X (m + r - (j + n - (n - t - p))) (j + n + w - (n - t - p)) := by
  have nm := G.nm
  have la1 : l ∣ n - t := Nat.dvd_sub ln lt
  have la2 : l ∣ n - t - p := Nat.dvd_sub la1 lp
  have eq1 := G.negative_shift_local lp ln private_zero pol mM lower wH la1 (by omega)
    (by omega) rj fit1 jm hj hw
  have eq2 := G.negative_shift_local lp ln private_zero pol mM lower wH la2 (by omega)
    (by omega) rj fit2 jm hj hw
  have step := step_from_sparse_probe_equations w
    (fun s => Guard.layer Y n s (n - t)) (fun s => Guard.layer Y n s (n - t - p))
    (fun s => X (m + r - j) (j + (w - s)))
    (fun s => X (m + r - (j + n + s - (n - t))) (j + n + w - (n - t)))
    (fun s => X (m + r - (j + n + s - (n - t - p))) (j + n + w - (n - t - p)))
    anchor nonzero eq1 eq2 landings unequal
  simpa only [Nat.add_zero] using step

/-- A predecessor-to-current same-start step with distinct actual fit ranges
for the older `p`- and `q`-steps.  The `p`-step starts at `j+t+s`; the `q`-step
starts at `j` and ends at `j+t+s`.  No bound `w < q` is used. -/
theorem Guard.negative_same_start_from_predecessors {X Y : ℕ → ℕ → HField}
    {m n p q l r w t j M lowerP lowerQ : ℕ}
    (G : Guard X Y m n 1 p) (lp : l ∣ p) (ln : l ∣ n) (lt : l ∣ t) (qt : q ∣ t)
    (private_zero : ∀ s ≤ w, ∀ d, ¬l ∣ d → Guard.layer Y n s d = 0)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (mM : m + r ≤ M)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (wH : w ≤ m - n) (tn : t + p ≤ n) (rj : r ≤ j) (jm : j ≤ m + r)
    (fit1 : j + n + w - (n - t) ≤ m + r)
    (fit2 : j + n + w - (n - t - p) ≤ m + r)
    (hj : ¬(l : ℤ) ∣ (j : ℤ) - r) (hw : ¬l ∣ j + w)
    (anchor : Guard.layer Y n 0 (n - t) = Guard.layer Y n 0 (n - t - p))
    (nonzero : Guard.layer Y n 0 (n - t) ≠ 0)
    (probe : ∀ s, 0 < s → s ≤ w →
      Guard.layer Y n s (n - t) ≠ Guard.layer Y n s (n - t - p) → q ∣ s)
    (pstart : lowerP ≤ j + t + 1) (qstart : lowerQ ≤ j)
    (prevP : ∀ k < w, ∀ x, lowerP ≤ x → x + p + k ≤ m + r →
      X (m + r - (x + p)) (x + p + k) = X (m + r - x) (x + k))
    (prevQ : ∀ k < w, ∀ x d, lowerQ ≤ x → q ∣ d → x + d + k ≤ m + r →
      X (m + r - (x + d)) (x + d + k) = X (m + r - x) (x + k)) :
    X (m + r - (j + t)) (j + t + w) =
      X (m + r - (j + t + p)) (j + t + p + w) := by
  have nm := G.nm
  have bound2 : j + t + p + w ≤ m + r := by omega
  have bound1 : j + t + w ≤ m + r := by omega
  have main := G.negative_two_probes_local lp ln lt private_zero pol mM lower wH tn rj jm
    fit1 fit2 hj hw anchor nonzero
    (by
      intro s s0 sw
      have h := prevP (w - s) (by omega) (j + t + s) (by omega) (by omega)
      have e1 : j + n + s - (n - t) = j + t + s := by omega
      have e2 : j + n + s - (n - t - p) = j + t + p + s := by omega
      have e3 : j + n + w - (n - t) = j + t + w := by omega
      have e4 : j + n + w - (n - t - p) = j + t + p + w := by omega
      rw [e1, e2, e3, e4]
      have f1 : j + t + s + p = j + t + p + s := by omega
      have f2 : j + t + s + p + (w - s) = j + t + p + w := by omega
      have f3 : j + t + s + (w - s) = j + t + w := by omega
      rw [f2, f3, f1] at h
      exact h.symm)
    (by
      intro s s0 sw ne
      have qs : q ∣ t + s := dvd_add qt (probe s s0 sw ne)
      have h := prevQ (w - s) (by omega) j (t + s) qstart qs (by omega)
      have e1 : j + n + s - (n - t) = j + t + s := by omega
      have e3 : j + n + w - (n - t) = j + t + w := by omega
      rw [e1, e3]
      have f1 : j + (t + s) = j + t + s := by omega
      have f2 : j + (t + s) + (w - s) = j + t + w := by omega
      rw [f2, f1] at h
      exact h.symm)
  have e1 : j + n - (n - t) = j + t := by omega
  have e2 : j + n - (n - t - p) = j + t + p := by omega
  have e3 : j + n + w - (n - t) = j + t + w := by omega
  have e4 : j + n + w - (n - t - p) = j + t + p + w := by omega
  rwa [e1, e2, e3, e4] at main

/-- At the second probe of the concrete grade, costs one and two vanish by
the actual skew mate and the private-grid hypothesis. -/
theorem Guard.grade_three_probe_vanish {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 72 66 1 18)
    (private_zero : ∀ s ≤ 3, ∀ d, ¬3 ∣ d → Guard.layer Y 66 s d = 0)
    {s : ℕ} (hs : s ≤ 3) (ns : ¬3 ∣ s) : Guard.layer Y 66 s 45 = 0 := by
  have off : ¬3 ∣ 21 + s := by
    intro h
    exact ns ((Nat.dvd_add_right (show 3 ∣ 21 by norm_num)).1 h)
  have z := private_zero s hs (21 + s) off
  have sk := G.layer_skew (s := s) (c := 45) (by omega)
  have e : 66 + s - 45 = 21 + s := by omega
  rw [e, z, neg_zero] at sk
  exact sk

/-- At the excluded grade `w=q=3`, the actual same-start comparison needs
only the two fitted predecessor steps on regular classes. -/
theorem Guard.negative_same_start_grade_three_sparse {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 72 66 1 18)
    (private_zero : ∀ s ≤ 3, ∀ d, ¬3 ∣ d → Guard.layer Y 66 s d = 0)
    (pol : ∀ a ≤ 73, ∀ b ≤ 73, ∀ c ≤ 73,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (anchor : Guard.layer Y 66 0 63 = Guard.layer Y 66 0 45)
    (nonzero : Guard.layer Y 66 0 63 ≠ 0)
    (probe : ∀ s, 0 < s → s ≤ 3 →
      Guard.layer Y 66 s 63 ≠ Guard.layer Y 66 s 45 → 3 ∣ s)
    (pstep : X 47 26 = X 65 8) (qstep : X 65 8 = X 71 2) :
    X 68 8 = X 50 26 := by
  have low : ∀ i j, 72 < i + j → i + j < 73 → X i j = 0 := by
    intro i j h1 h2
    omega
  have h := G.negative_two_probes_sparse (l := 3) (r := 1) (w := 3) (t := 3) (j := 2) (M := 73)
    (by norm_num) (by norm_num) (by norm_num) private_zero pol (by norm_num) low
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) anchor nonzero
    (by
      intro s s0 sw ne
      have ds : 3 ∣ s := by
        by_contra ns
        apply ne
        simpa only [Nat.reduceSub] using G.grade_three_probe_vanish private_zero sw ns
      obtain ⟨k, hk⟩ := ds
      have ek : k = 1 := by omega
      subst k
      have es : s = 3 := by omega
      subst s
      norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
      exact pstep.symm)
    (by
      intro s s0 sw ne
      have ds := probe s s0 sw (by simpa only [Nat.reduceSub] using ne)
      obtain ⟨k, hk⟩ := ds
      have ek : k = 1 := by omega
      subst k
      have es : s = 3 := by omega
      subst s
      norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
      exact qstep.symm)
  norm_num only [Nat.reduceAdd, Nat.reduceSub] at h
  exact h

/-- Both actual predecessor equalities for the `w=q=3` comparison follow
from the earlier grade-zero regular cycle. -/
theorem Negative.grade_three_predecessors {X Y : ℕ → ℕ → HField}
    (N : Negative X Y 72 66 18 3 3 1 3 73) :
    X 47 26 = X 65 8 ∧ X 65 8 = X 71 2 := by
  have reg8 : Negative.Regular 1 3 0 8 := by norm_num [Negative.Regular]
  have reg2 : Negative.Regular 1 3 0 2 := by norm_num [Negative.Regular]
  have pstep := N.step 0 (by norm_num) 8 (by norm_num) (by norm_num) reg8
  have a := N.value (w := 0) (by norm_num) 2 (by norm_num) (by norm_num) reg2
  have b := N.value (w := 0) (by norm_num) 8 (by norm_num) (by norm_num) reg8
  have q3 := N.q_mem (w := 0) (by norm_num)
  have q6 := (Negative.periods X 72 1 18 3 0 N.gcd.dvd_p).add_mem q3 q3
  have reg := (Negative.regular_iff N.gcd.dvd_p).1 reg2
  have cyc := q6.2 (2 : ZMod 18) reg
  norm_num only [Int.cast_ofNat, Nat.cast_ofNat] at cyc
  constructor
  · simpa only [Nat.reduceAdd, Nat.reduceSub] using pstep
  · have h := b.trans (cyc.trans a.symm)
    simpa only [Nat.reduceAdd, Nat.reduceSub] using h

/-- The concrete current-grade comparison with both predecessor steps supplied
by the earlier regular-cycle theorem.  The cost-three grid is stated
separately because `Negative.gcd` only covers costs strictly below `q`. -/
theorem Negative.grade_three_from_earlier_cycle {X Y : ℕ → ℕ → HField}
    (N : Negative X Y 72 66 18 3 3 1 3 73)
    (grid3 : ∀ I J, I + J = 69 → Y I J ≠ 0 → 3 ∣ I) :
    X 68 8 = X 50 26 := by
  have grid : ∀ s ≤ 3, ∀ I J, I + J = 66 + s → Y I J ≠ 0 → 3 ∣ I := by
    intro s hs I J ij ne
    by_cases sq : s < 3
    · exact (N.gcd.grid s sq I J ij ne).1
    · have e : s = 3 := by omega
      subst s
      exact grid3 I J (by omega) ne
  have private_zero := private_layers_of_local_grid grid
  have anchor := N.same 0 (by norm_num)
  have nonzero : Guard.layer Y 66 0 63 ≠ 0 := by
    unfold Guard.layer
    simp only [show 63 ≤ 66 + 0 by omega, ↓reduceIte]
    simpa only [Nat.reduceAdd, Nat.reduceSub] using N.lead
  have probe : ∀ s, 0 < s → s ≤ 3 →
      Guard.layer Y 66 s 63 ≠ Guard.layer Y 66 s 45 → 3 ∣ s := by
    intro s s0 hs ne
    by_cases sq : s < 3
    · exact absurd (N.same s sq) ne
    · have e : s = 3 := by omega
      subst s
      exact dvd_rfl
  obtain ⟨pstep, qstep⟩ := N.grade_three_predecessors
  exact N.guard.negative_same_start_grade_three_sparse private_zero N.pol
    (by simpa only [Nat.reduceSub] using anchor) nonzero probe pstep qstep

/-- The complementary physical comparison uses two starts whose landings
coincide.  Its explicit earlier-start and unequal-probe premises are the
inductive `p`- and `q`-steps respectively. -/
theorem Guard.negative_equal_landing_local {X Y : ℕ → ℕ → HField}
    {m n p l r w t j M : ℕ}
    (G : Guard X Y m n 1 p) (lp : l ∣ p) (ln : l ∣ n) (lt : l ∣ t)
    (private_zero : ∀ s ≤ w, ∀ d, ¬l ∣ d → Guard.layer Y n s d = 0)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (mM : m + r ≤ M)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (wH : w ≤ m - n) (tn : t + p ≤ n) (rj : r ≤ j) (jm : j + p ≤ m + r)
    (fit1 : j + p + n + w - (n - t) ≤ m + r)
    (fit2 : j + n + w - (n - t - p) ≤ m + r)
    (hj : ¬(l : ℤ) ∣ (j : ℤ) - r) (hw : ¬l ∣ j + w)
    (anchor : Guard.layer Y n 0 (n - t) = Guard.layer Y n 0 (n - t - p))
    (nonzero : Guard.layer Y n 0 (n - t) ≠ 0)
    (starts : ∀ s, 0 < s → s ≤ w →
      X (m + r - (j + p)) (j + p + (w - s)) = X (m + r - j) (j + (w - s)))
    (unequal : ∀ s, 0 < s → s ≤ w →
      Guard.layer Y n s (n - t) ≠ Guard.layer Y n s (n - t - p) →
      X (m + r - (j + p)) (j + p + (w - s)) =
        X (m + r - (j + p + n + s - (n - t))) (j + p + n + w - (n - t))) :
    X (m + r - (j + p)) (j + p + w) = X (m + r - j) (j + w) := by
  have nm := G.nm
  have la1 : l ∣ n - t := Nat.dvd_sub ln lt
  have la2 : l ∣ n - t - p := Nat.dvd_sub la1 lp
  have hp : (l : ℤ) ∣ p := by exact_mod_cast lp
  have hjp : ¬(l : ℤ) ∣ ((j + p : ℕ) : ℤ) - r := by
    intro h
    apply hj
    have h' := dvd_sub h hp
    have e : ((j + p : ℕ) : ℤ) - r - p = (j : ℤ) - r := by
      push_cast
      ring
    rwa [e] at h'
  have hwp : ¬l ∣ j + p + w := by
    intro h
    apply hw
    have h' := Nat.dvd_sub h lp
    rwa [show j + p + w - p = j + w by omega] at h'
  have eq1 := G.negative_shift_local lp ln private_zero pol mM lower wH la1 (by omega)
    (by omega) (by omega) fit1 jm hjp hwp
  have eq2 := G.negative_shift_local lp ln private_zero pol mM lower wH la2 (by omega)
    (by omega) rj fit2 (by omega) hj hw
  have landing1 : ∀ s, j + p + n + s - (n - t) = j + n + s - (n - t - p) := by
    intro s
    omega
  simp only [← landing1] at eq2
  have step := step_from_equal_landing_equations w
    (fun s => Guard.layer Y n s (n - t)) (fun s => Guard.layer Y n s (n - t - p))
    (fun s => X (m + r - (j + p)) (j + p + (w - s)))
    (fun s => X (m + r - (j + p + n + s - (n - t))) (j + p + n + w - (n - t)))
    (fun s => X (m + r - j) (j + (w - s)))
    anchor nonzero eq1 eq2 starts unequal
  simpa only [Nat.sub_zero] using step

/-- The complementary predecessor-to-current step, with the older `p`-step
starting at `j` and the older `q`-step starting at `j+p`. -/
theorem Guard.negative_equal_landing_from_predecessors {X Y : ℕ → ℕ → HField}
    {m n p q l r w t j M lowerP lowerQ : ℕ}
    (G : Guard X Y m n 1 p) (lp : l ∣ p) (ln : l ∣ n) (lt : l ∣ t) (qt : q ∣ t)
    (private_zero : ∀ s ≤ w, ∀ d, ¬l ∣ d → Guard.layer Y n s d = 0)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (mM : m + r ≤ M)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (wH : w ≤ m - n) (tn : t + p ≤ n) (rj : r ≤ j) (jm : j + p ≤ m + r)
    (fit1 : j + p + n + w - (n - t) ≤ m + r)
    (fit2 : j + n + w - (n - t - p) ≤ m + r)
    (hj : ¬(l : ℤ) ∣ (j : ℤ) - r) (hw : ¬l ∣ j + w)
    (anchor : Guard.layer Y n 0 (n - t) = Guard.layer Y n 0 (n - t - p))
    (nonzero : Guard.layer Y n 0 (n - t) ≠ 0)
    (probe : ∀ s, 0 < s → s ≤ w →
      Guard.layer Y n s (n - t) ≠ Guard.layer Y n s (n - t - p) → q ∣ s)
    (pstart : lowerP ≤ j) (qstart : lowerQ ≤ j + p)
    (prevP : ∀ k < w, ∀ x, lowerP ≤ x → x + p + k ≤ m + r →
      X (m + r - (x + p)) (x + p + k) = X (m + r - x) (x + k))
    (prevQ : ∀ k < w, ∀ x d, lowerQ ≤ x → q ∣ d → x + d + k ≤ m + r →
      X (m + r - (x + d)) (x + d + k) = X (m + r - x) (x + k)) :
    X (m + r - (j + p)) (j + p + w) = X (m + r - j) (j + w) := by
  have nm := G.nm
  have main := G.negative_equal_landing_local lp ln lt private_zero pol mM lower wH tn rj jm
    fit1 fit2 hj hw anchor nonzero
    (by
      intro s s0 sw
      exact prevP (w - s) (by omega) j pstart (by omega))
    (by
      intro s s0 sw ne
      have qs : q ∣ t + s := dvd_add qt (probe s s0 sw ne)
      have h := prevQ (w - s) (by omega) (j + p) (t + s) qstart qs (by omega)
      have e1 : j + p + n + s - (n - t) = j + p + (t + s) := by omega
      have e2 : j + p + n + w - (n - t) = j + p + (t + s) + (w - s) := by omega
      rw [e1, e2]
      exact h.symm)
  exact main

/-- At a tie the regular comparison has no positive older cost.  This is an
actual physical comparison and does not invoke `q ≤ H`. -/
theorem Guard.negative_shift_tie {X Y : ℕ → ℕ → HField} {n p l r a j M : ℕ}
    (G : Guard X Y n n 1 p) (lp : l ∣ p) (ln : l ∣ n)
    (private_zero : ∀ d, ¬l ∣ d → Guard.layer Y n 0 d = 0)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (mM : n + r ≤ M)
    (lower : ∀ i j, n < i + j → i + j < n + r → X i j = 0)
    (la : l ∣ a) (am : a ≤ n) (aj : a ≤ n + j) (rj : r ≤ j)
    (fit : j + n - a ≤ n + r) (jm : j ≤ n + r)
    (hj : ¬(l : ℤ) ∣ (j : ℤ) - r) (hw : ¬l ∣ j) :
    Guard.layer Y n 0 a *
      (X (n + r - j) j - X (n + r - (j + n - a)) (j + n - a)) = 0 := by
  have h := G.negative_shift_local lp ln
    (w := 0) (fun t ht d hd => by simpa [show t = 0 by omega] using private_zero d hd)
    pol mM lower (by omega) la am aj rj (by omega) jm hj (by simpa using hw)
  simpa only [Nat.add_zero, Nat.zero_add, Nat.sub_zero, sum_range_one] using h

end SkewExistenceAyb.Induction

namespace SkewExistenceAyb.Induction.Data

open Finset

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M d : ℕ} {W : ℤ → HField}

/-- Actual `Y`-layers on the divided grid, padded only when an exponent is
negative. -/
noncomputable def positiveGridC (Y : ℕ → ℕ → HField) (j : ℕ) (x : ℤ) : HField :=
  SkewExistenceAyb.zent Y (90 - 3 * x) (3 * x + 3 * j)

/-- Actual `X`-layers at costs two and five on the divided grid. -/
noncomputable def positiveGridW (X : ℕ → ℕ → HField) (w : ℕ) (x : ℤ) : HField :=
  SkewExistenceAyb.zent X (90 - 3 * x) (8 + 3 * (w - 1 : ℕ) + 3 * x)

/-- The padded physical `Y`-layers are globally skew, including both
negative-exponent tails. -/
theorem positive_grid_C_skew (G : Guard X Y 96 90 1 24) (j : ℕ) (x : ℤ) :
    positiveGridC Y j x = -positiveGridC Y j (30 - j - x) := by
  unfold positiveGridC
  rw [SkewExistenceAyb.zent_skew G.skY]
  congr 2 <;> ring

/-- The actual nonempty-history square on every first-block grid pair. -/
theorem positive_grid_first_block_grade_two (G : Guard X Y 96 90 1 24)
    (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0)
    {x y : ℤ} (x0 : 0 ≤ x) (x2 : x < 2) (y0 : 0 ≤ y) (y2 : y < 2) :
    positiveGridC Y 0 x * (positiveGridW X 2 y - positiveGridW X 2 (x + y))
      + positiveGridC Y 0 y * (positiveGridW X 2 x - positiveGridW X 2 (x + y))
      + (positiveGridC Y 1 x * (positiveGridW X 1 y - positiveGridW X 1 (x + y + 1))
        + positiveGridC Y 1 y * (positiveGridW X 1 x - positiveGridW X 1 (x + y + 1))) = 0 := by
  have xs : x = 0 ∨ x = 1 := by omega
  have ys : y = 0 ∨ y = 1 := by omega
  rcases xs with rfl | rfl <;> rcases ys with rfl | rfl
  · have h := G.noncoincident_diagonal_positive_shift L pol lower
    change Y 90 3 * (X 90 8 - X 87 11) = 0 at h
    change Y 90 0 * (X 90 11 - X 90 11) + Y 90 0 * (X 90 11 - X 90 11)
      + (Y 90 3 * (X 90 8 - X 87 11) + Y 90 3 * (X 90 8 - X 87 11)) = 0
    linear_combination 2 * h
  · have h := G.noncoincident_positive_square L pol lower
    change Y 87 3 * (X 90 11 - X 87 14) + Y 90 3 * (X 87 11 - X 84 14)
      + Y 87 6 * (X 90 8 - X 84 14) = 0 at h
    change Y 90 0 * (X 87 14 - X 87 14) + Y 87 3 * (X 90 11 - X 87 14)
      + (Y 90 3 * (X 87 11 - X 84 14) + Y 87 6 * (X 90 8 - X 84 14)) = 0
    linear_combination h
  · have h := G.noncoincident_positive_square L pol lower
    change Y 87 3 * (X 90 11 - X 87 14) + Y 90 3 * (X 87 11 - X 84 14)
      + Y 87 6 * (X 90 8 - X 84 14) = 0 at h
    change Y 87 3 * (X 90 11 - X 87 14) + Y 90 0 * (X 87 14 - X 87 14)
      + (Y 87 6 * (X 90 8 - X 84 14) + Y 90 3 * (X 87 11 - X 84 14)) = 0
    linear_combination h
  · have h := G.noncoincident_second_diagonal_square L pol lower
    change Y 87 3 * (X 87 14 - X 84 17) + Y 87 6 * (X 87 11 - X 81 17) = 0 at h
    change Y 87 3 * (X 87 14 - X 84 17) + Y 87 3 * (X 87 14 - X 84 17)
      + (Y 87 6 * (X 87 11 - X 81 17) + Y 87 6 * (X 87 11 - X 81 17)) = 0
    linear_combination 2 * h

/-- The surviving-partner bound includes the true terminal in the concrete
non-tie square: the physical landing is exactly `n`, not beyond it. -/
theorem positive_grid_terminal_fitted :
    (39 : ℤ) + 48 + 3 = 90 ∧ (39 : ℤ) + 48 + 3 < 90 + 3 := by
  have h := SkewExistenceAyb.ChangeWords.fitted_landing_bound
    (n := 90) (c := 2) (h := 3) (s := 5) (j := 3) (x := 39) (y := 48)
    (by norm_num) (by norm_num)
  exact ⟨by norm_num, h⟩

/-- At the terminal landing `x+y+1=30`, the two actual cost-three
multipliers are skew mates and the actual landing has a zero exponent. -/
theorem positive_grid_terminal_pair (G : Guard X Y 96 90 1 24) :
    positiveGridC Y 1 13 = -positiveGridC Y 1 16 ∧ positiveGridW X 1 30 = 0 := by
  constructor
  · have h := positive_grid_C_skew G 1 13
    norm_num only [Nat.cast_one, Int.reduceSub] at h
    exact h
  · unfold positiveGridW SkewExistenceAyb.zent
    norm_num only [Nat.reduceSub, Nat.reduceMul, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceLE, and_self, ↓reduceIte]
    exact G.rowX 98

/-- The actual polarized square at grid sites `39` and `48`, with the
cost-three landing kept at the true terminal `90`. -/
theorem positive_grid_terminal_physical (G : Guard X Y 96 90 1 24)
    (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0) :
    positiveGridC Y 0 13 * (positiveGridW X 2 16 - positiveGridW X 2 29)
      + positiveGridC Y 0 16 * (positiveGridW X 2 13 - positiveGridW X 2 29)
      + (positiveGridC Y 1 13 * (positiveGridW X 1 16 - positiveGridW X 1 30)
        + positiveGridC Y 1 16 * (positiveGridW X 1 13 - positiveGridW X 1 30)) = 0 := by
  have h := G.noncoincident_terminal_square L pol lower
  change Y 51 39 * (X 42 59 - X 3 98) + Y 42 48 * (X 51 50 - X 3 98)
      + Y 51 42 * (X 42 56 - X 0 98) + Y 42 51 * (X 51 47 - X 0 98) = 0 at h
  change Y 51 39 * (X 42 59 - X 3 98) + Y 42 48 * (X 51 50 - X 3 98)
      + (Y 51 42 * (X 42 56 - X 0 98) + Y 42 51 * (X 51 47 - X 0 98)) = 0
  linear_combination h

/-- The terminal landing is completed only after adding the two actual
skew-mated physical terms. -/
theorem positive_grid_terminal_completion (G : Guard X Y 96 90 1 24) (completion : HField) :
    positiveGridC Y 1 13 * (positiveGridW X 1 16 - positiveGridW X 1 30)
      + positiveGridC Y 1 16 * (positiveGridW X 1 13 - positiveGridW X 1 30)
      = positiveGridC Y 1 13 * (positiveGridW X 1 16 - completion)
        + positiveGridC Y 1 16 * (positiveGridW X 1 13 - completion) := by
  apply SkewExistenceAyb.ChangeWords.terminal_landing_correction
  have h := (positive_grid_terminal_pair G).1
  linear_combination h

/-- On the entire actual earlier grid, the padded read agrees with the
genuine `Per` cycle; neither terminal nor negative exponents are invented. -/
theorem positive_grid_earlier_cycle (per : Per X 96 90 6 3 2 98 0) {x : ℤ}
    (lo : -2 ≤ x) (hi : x ≤ 29) :
    positiveGridW X 1 x = F X 96 90 6 3 2 0 (x : ZMod 2) := by
  have fit : -((96 - 90 : ℕ) : ℤ) ≤ 3 * x ∧ 3 * x ≤ (90 : ℤ) - 3 ∧
      3 * x ≤ (90 : ℤ) + (98 - 96 - 2 : ℕ) - 0 := by omega
  have h := per (3 * x) (dvd_mul_right (3 : ℤ) x) fit.1 fit.2.1 fit.2.2
  have div : (3 * x) / 3 = x := by omega
  change T X 96 90 2 0 (3 * x) =
    F X 96 90 6 3 2 0 (((3 * x) / 3 : ℤ) : ZMod 2) at h
  rw [div] at h
  have read : positiveGridW X 1 x = T X 96 90 2 0 (3 * x) := by
    unfold positiveGridW SkewExistenceAyb.zent T
    rw [ite_eq_left (by constructor <;> omega)]
    congr 1
  exact read.trans h

/-- The physical terminal square after skew-paired completion and the
preceding fitted cyclic read.  No cyclic value is assigned at the true zero
exponent itself. -/
theorem positive_grid_terminal_from_earlier (G : Guard X Y 96 90 1 24)
    (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0)
    (per : Per X 96 90 6 3 2 98 0) :
    positiveGridC Y 0 13 * (positiveGridW X 2 16 - positiveGridW X 2 29)
      + positiveGridC Y 0 16 * (positiveGridW X 2 13 - positiveGridW X 2 29)
      + positiveGridC Y 1 16 * (positiveGridW X 1 13 - positiveGridW X 1 16) = 0 := by
  have physical := positive_grid_terminal_physical G L pol lower
  have cycle := positive_grid_earlier_cycle per (x := 16) (by omega) (by omega)
  norm_num only [Int.cast_ofNat] at cycle
  have correction := positive_grid_terminal_completion G (F X 96 90 6 3 2 0 (16 : ZMod 2))
  rw [correction, ← cycle, sub_self, mul_zero, zero_add] at physical
  exact physical

/-- The preceding physical mixed list supplies the actual `q`-step from the
grid site `0` to `6`, using only its `Per` field. -/
theorem positive_square_prior_step {X : ℕ → ℕ → HField}
    (per : Per X 96 90 6 3 2 98 0) :
    X 90 8 = X 84 14 := by
  have a := per 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := per 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change T X 96 90 2 0 0 = F X 96 90 6 3 2 0 (0 : ZMod 2) at a
  change T X 96 90 2 0 6 = F X 96 90 6 3 2 0 (2 : ZMod 2) at b
  rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2] at b
  have h := a.trans b.symm
  change X 90 8 = X 84 14 at h
  exact h

/-- The same earlier-period comparison at a tie, without constructing a
positive-`H` `Data` record. -/
theorem tie_positive_square_prior_step {X : ℕ → ℕ → HField}
    (per : Per X 96 96 6 3 2 98 0) :
    X 96 2 = X 90 8 := by
  have a := per 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := per 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change T X 96 96 2 0 0 = F X 96 96 6 3 2 0 (0 : ZMod 2) at a
  change T X 96 96 2 0 6 = F X 96 96 6 3 2 0 (2 : ZMod 2) at b
  rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2] at b
  have h := a.trans b.symm
  change X 96 2 = X 90 8 at h
  exact h

/-- A non-tie physical square after its actually fitted preceding `q`-step.
The other positive-history term remains visible. -/
theorem positive_square_with_prior {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 90 1 24) (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0)
    (per : Per X 96 90 6 3 2 98 0) :
    Guard.layer Y 90 0 87 * (X 90 11 - X 87 14)
      + Guard.layer Y 90 3 90 * (X 87 11 - X 84 14) = 0 := by
  have h := G.noncoincident_positive_square L pol lower
  rw [positive_square_prior_step per, sub_self, mul_zero, add_zero] at h
  exact h

/-- The same positive-history reduction at a tie uses its own earlier period,
not the unequal-total induction. -/
theorem tie_positive_square_with_prior {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 96 1 24) (L : NegativeGcd Y 96 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0)
    (per : Per X 96 96 6 3 2 98 0) :
    Guard.layer Y 96 0 93 * (X 96 5 - X 93 8)
      + Guard.layer Y 96 3 96 * (X 93 5 - X 90 8) = 0 := by
  have h := G.tie_positive_square L pol lower
  rw [tie_positive_square_prior_step per, sub_self, mul_zero, add_zero] at h
  exact h

/-- A concrete non-tie individual positive shift, obtained from the physical
square and the preceding physical cycle rather than assuming it. -/
theorem positive_square_individual_shift {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 90 1 24) (L : NegativeGcd Y 90 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0)
    (per : Per X 96 90 6 3 2 98 0) (leading_zero : Guard.layer Y 90 0 87 = 0) :
    Guard.layer Y 90 3 90 * (X 87 11 - X 84 14) = 0 := by
  have h := positive_square_with_prior G L pol lower per
  rwa [leading_zero, zero_mul, zero_add] at h

/-- The corresponding individual shift at a tie, with its own preceding
physical period. -/
theorem tie_positive_square_individual_shift {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 96 1 24) (L : NegativeGcd Y 96 24 6 3)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e))
          = 0)
    (lower : ∀ i j, 96 < i + j → i + j < 98 → X i j = 0)
    (per : Per X 96 96 6 3 2 98 0) (leading_zero : Guard.layer Y 96 0 93 = 0) :
    Guard.layer Y 96 3 96 * (X 93 5 - X 90 8) = 0 := by
  have h := tie_positive_square_with_prior G L pol lower per
  rwa [leading_zero, zero_mul, zero_add] at h

/-- The safe landing at an arbitrary fitted lift of the probe. -/
theorem last_square_safe_landing_lift (D : Data X Y m n p q l r t M)
    (P : Profile Y m n p q t d W) {w jp kp : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w)
    (hj : p ∣ jp) (hk : p ∣ kp) (fit : jp + kp + p ≤ m) :
    T X m n r w ((jp : ℤ) - (m - n : ℕ) + (t + kp : ℕ)) = T X m n r w 0 := by
  obtain ⟨_, q0, _, _, _, _, _, _, _, _, _, _, _⟩ := D.facts
  have nm := D.guard.nm
  have bound := D.bound
  obtain ⟨_, _, qt⟩ := D.V0_lift
  have tn := D.tn
  have qdiff : q ∣ m - n := Nat.dvd_sub (D.qp.trans D.guard.p_dvd) D.qn
  have qx : (q : ℤ) ∣ ((jp : ℤ) - (m - n : ℕ) + (t + kp : ℕ)) := by
    have qjp : q ∣ jp := D.qp.trans hj
    have qkp : q ∣ kp := D.qp.trans hk
    exact dvd_add (dvd_sub (by exact_mod_cast qjp) (by exact_mod_cast qdiff))
      (by exact_mod_cast dvd_add qt qkp)
  apply D.safe_sites P wq hw IH qx (by omega) (by omega)
  have e : (((n : ℤ) - ((jp : ℤ) - (m - n : ℕ) + (t + kp : ℕ))).toNat)
      = m - jp - kp - t := by omega
  rw [e]
  apply D.off
  intro dp
  have h1 : p ∣ jp + kp + t := by
    have h := Nat.dvd_sub D.guard.p_dvd dp
    rwa [show m - (m - jp - kp - t) = jp + kp + t by omega] at h
  have h2 : p ∣ t := (Nat.dvd_add_right (dvd_add hj hk)).1 h1
  have := Nat.le_of_dvd (lt_of_lt_of_le q0 D.qt) h2
  omega

/-- The lower reference `-H` is an actual safe site and agrees with the
reference at zero. -/
theorem last_square_base (D : Data X Y m n p q l r t M)
    (P : Profile Y m n p q t d W) {w : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w) :
    T X m n r w (-((m - n : ℕ) : ℤ)) = T X m n r w 0 := by
  obtain ⟨_, q0, p0, _, _, _, _, _, _, _, _, three, _⟩ := D.facts
  have nm := D.guard.nm
  have qdiff : q ∣ m - n := Nat.dvd_sub (D.qp.trans D.guard.p_dvd) D.qn
  apply D.safe_sites P wq hw IH (dvd_neg.mpr (by exact_mod_cast qdiff)) (by omega) (by omega)
  exact D.off_top (by omega) (by omega) (by omega)

/-- The actual unsafe square at `jp - H`, with the safe landing and the
reference `-H` restored. -/
theorem last_square_physical_affine (D : Data X Y m n p q l r t M)
    (P : Profile Y m n p q t d W) (r0 : 0 < r) {w jp : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w)
    (hp : p ∣ jp) (jp0 : 0 < jp) (fit : jp + p ≤ m)
    (ne : X (m - jp) (m - (m - jp)) ≠ 0) :
    V Y n 0 (n - t) *
        (T X m n r w ((jp : ℤ) - (m - n : ℕ))
          - T X m n r w (-((m - n : ℕ) : ℤ)))
      + X (m - jp) (m - (m - jp)) *
        (V Y n (r + w) (n - t) - V Y n (r + w) (n - t - jp)) = 0 := by
  have sq := D.unsafe_square r0 wq hw IH (jp := jp) (kp := 0) hp (dvd_zero p) jp0
    (by omega) ne
  have safe := D.last_square_safe_landing_lift P wq hw IH (jp := jp) (kp := 0) hp
    (dvd_zero p) (by omega)
  simp only [Nat.add_zero] at safe
  have base := D.last_square_base P wq hw IH
  simp only [Nat.add_zero, Nat.zero_add, Nat.sub_zero] at sq
  rw [safe, ← base] at sq
  linear_combination -sq

/-- The actual-layer last-square identity, from the polarized unsafe square,
the restored safe landing, and the leading-equation walk edges.  The edges
are stated at the physical `Y`-layer; no last-square identity or walk residue
is assumed. -/
theorem last_square_physical_of_walk (D : Data X Y m n p q l r t M)
    (P : Profile Y m n p q t d W) (r0 : 0 < r) {w k : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w)
    (k0 : 0 < k) (fit : k * p + p ≤ m)
    (ne : X (m - k * p) (m - (m - k * p)) ≠ 0)
    (S : Finset ℕ)
    (hS : ∀ j ∈ S, 0 < j ∧ j < m / p)
    (hsym : ∀ j ∈ S, m / p - j ∈ S)
    (hgcd : Nat.gcd (m / p) (S.gcd id) = 1) (δ : ℕ → HField)
    (edges : ∀ j ∈ S, ∀ i, i + j < m / p →
      V Y n (r + w) (n - t - (i + j) * p) - V Y n (r + w) (n - t - i * p) = δ j) :
    ((k * p : ℕ) : HField) * X (m - k * p) (m - (m - k * p)) *
        (V Y n (r + w) (n - t) - V Y n (r + w) (n - t - p))
      + (p : HField) * V Y n 0 (n - t) *
        (T X m n r w (((k * p : ℕ) : ℤ) - (m - n : ℕ))
          - T X m n r w (-((m - n : ℕ) : ℤ))) = 0 := by
  obtain ⟨_, _, p0, _, _, _, _, _, _, _, _, three, _⟩ := D.facts
  have hM : 2 ≤ m / p := by
    have := (Nat.le_div_iff_mul_le p0).2 (show 3 * p ≤ m by omega)
    omega
  have hk : k < m / p := by
    have hh : (k + 1) * p ≤ m := by nlinarith
    have := (Nat.le_div_iff_mul_le p0).2 hh
    omega
  let E : ℕ → HField := fun i => V Y n (r + w) (n - t - i * p)
  have walk := SkewExistenceAyb.ChangeWords.leading_walk_from_edges hM S hS hsym hgcd E δ
    (by simpa [E] using edges) (p : HField) k hk
  have sq := D.last_square_physical_affine P r0 wq hw IH (jp := k * p)
    (Nat.dvd_mul_left p k) (Nat.mul_pos k0 p0) fit ne
  simp only [E, Nat.zero_mul, Nat.sub_zero, Nat.one_mul] at walk
  push_cast at walk sq ⊢
  linear_combination (p : HField) * sq + X (m - k * p) (m - (m - k * p)) * walk

/-- The walk edges on the actual layers are consequences of the polarized
squares at active old shifts and the restored safe landings. -/
theorem last_square_walk_edges (D : Data X Y m n p q l r t M)
    (P : Profile Y m n p q t d W) (r0 : 0 < r) {w : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w)
    {j i : ℕ} (j0 : 0 < j) (ij : i + j < m / p)
    (ne : X (m - j * p) (m - (m - j * p)) ≠ 0) :
    V Y n (r + w) (n - t - (i + j) * p) - V Y n (r + w) (n - t - i * p)
      = (V Y n 0 (n - t) *
        (T X m n r w (((j * p : ℕ) : ℤ) - (m - n : ℕ)) - T X m n r w 0)) /
          X (m - j * p) (m - (m - j * p)) := by
  obtain ⟨_, _, p0, _, _, _, _, _, _, _, _, _, _⟩ := D.facts
  have nm := D.guard.nm
  have bound := D.bound
  have pM : p * (m / p) = m := Nat.mul_div_cancel' D.guard.p_dvd
  have fit : j * p + i * p + p ≤ m := by
    have h := Nat.mul_le_mul_right p (show i + j + 1 ≤ m / p by omega)
    rw [mul_comm (m / p) p, pM] at h
    nlinarith
  have sq := D.unsafe_square r0 wq hw IH (jp := j * p) (kp := i * p)
    (Nat.dvd_mul_left p j) (Nat.dvd_mul_left p i) (Nat.mul_pos j0 p0) fit ne
  have safe := D.last_square_safe_landing_lift P wq hw IH
    (Nat.dvd_mul_left p j) (Nat.dvd_mul_left p i) fit
  have c0 := D.V0_const P (Nat.dvd_mul_left p i) (k := i * p) (by omega)
  rw [safe, c0] at sq
  rw [show i * p + j * p = (i + j) * p by ring] at sq
  apply (eq_div_iff ne).2
  linear_combination sq

/-- The actual old support supplies the walk edges.  The remaining finite
support conditions are symmetry and generation of the lift cycle. -/
theorem last_square_physical_of_support (D : Data X Y m n p q l r t M)
    (P : Profile Y m n p q t d W) (r0 : 0 < r) {w k : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w)
    (k0 : 0 < k) (fit : k * p + p ≤ m)
    (ne : X (m - k * p) (m - (m - k * p)) ≠ 0)
    (S : Finset ℕ) (hS : ∀ j ∈ S, 0 < j ∧ j < m / p)
    (hsym : ∀ j ∈ S, m / p - j ∈ S)
    (hgcd : Nat.gcd (m / p) (S.gcd id) = 1)
    (active : ∀ j ∈ S, X (m - j * p) (m - (m - j * p)) ≠ 0) :
    ((k * p : ℕ) : HField) * X (m - k * p) (m - (m - k * p)) *
        (V Y n (r + w) (n - t) - V Y n (r + w) (n - t - p))
      + (p : HField) * V Y n 0 (n - t) *
        (T X m n r w (((k * p : ℕ) : ℤ) - (m - n : ℕ))
          - T X m n r w (-((m - n : ℕ) : ℤ))) = 0 := by
  let δ : ℕ → HField := fun j =>
    (V Y n 0 (n - t) *
      (T X m n r w (((j * p : ℕ) : ℤ) - (m - n : ℕ)) - T X m n r w 0)) /
        X (m - j * p) (m - (m - j * p))
  apply D.last_square_physical_of_walk P r0 wq hw IH k0 fit ne S hS hsym hgcd δ
  intro j hj i ij
  exact D.last_square_walk_edges P r0 wq hw IH (hS j hj).1 ij (active j hj)

/-- The actual leading support is symmetric and generates the lift cycle. -/
theorem last_square_support (D : Data X Y m n p q l r t M) :
    ∃ S : Finset ℕ, (∀ j ∈ S, 0 < j ∧ j < m / p) ∧
      (∀ j ∈ S, m / p - j ∈ S) ∧ Nat.gcd (m / p) (S.gcd id) = 1 ∧
      ∀ j ∈ S, X (m - j * p) (m - (m - j * p)) ≠ 0 := by
  classical
  obtain ⟨_, _, p0, _, _, _, _, _, _, _, _, _, _⟩ := D.facts
  have G := D.guard
  set M0 := m / p with hM0
  have pM : p * M0 = m := Nat.mul_div_cancel' G.p_dvd
  set A : ℕ → HField := fun j => X (m - j * p) (m - (m - j * p)) with hA
  set S : Finset ℕ := (range M0).filter (fun j => 0 < j ∧ A j ≠ 0) with hS
  have mem : ∀ j, j ∈ S ↔ 0 < j ∧ j < M0 ∧ A j ≠ 0 := fun j => by
    simp only [hS, mem_filter, mem_range]
    tauto
  have jp_le : ∀ j, j < M0 → j * p + p ≤ m := fun j hj => by
    have h := Nat.mul_le_mul_right p (show j + 1 ≤ M0 by omega)
    rw [add_mul, one_mul, mul_comm M0 p, pM] at h
    exact h
  have sym : ∀ j ∈ S, M0 - j ∈ S := by
    intro j hj
    rw [mem] at hj ⊢
    obtain ⟨j0, jM, ne⟩ := hj
    refine ⟨by omega, by omega, ?_⟩
    have e : m - (M0 - j) * p = j * p := by
      rw [Nat.sub_mul, mul_comm M0 p, pM]
      have := jp_le j jM
      omega
    simp only [hA, e]
    rw [G.skX (j * p) (m - j * p)]
    intro z
    apply ne
    simp only [hA]
    have z' : X (m - j * p) (j * p) = 0 := by
      have := neg_eq_zero.1 z
      rwa [show j * p = m - (m - j * p) by have := jp_le j jM; omega] at this ⊢
    rw [show m - (m - j * p) = j * p by have := jp_le j jM; omega]
    exact z'
  have gcd : Nat.gcd M0 (S.gcd id) = 1 := by
    set g := Nat.gcd M0 (S.gcd id) with hg
    have gM : g ∣ M0 := Nat.gcd_dvd_left _ _
    have gS : ∀ j ∈ S, g ∣ j := fun j hj =>
      (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (f := id) hj)
    have sub : AddSubgroup.closure {z : ℤ | ∃ x ≤ m, X x (m - x) ≠ 0 ∧ (x : ℤ) = z}
        ≤ AddSubgroup.zmultiples ((g * p : ℕ) : ℤ) := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨x, xm, ne, rfl⟩
      obtain ⟨c, hc⟩ := G.supp x xm ne
      have c0 : 0 < c := Nat.pos_of_ne_zero fun z => by
        rw [z, mul_zero] at hc
        subst hc
        exact ne (G.rowX _)
      have cM : c < M0 := by
        by_contra h'
        have : m ≤ x := by
          have := Nat.mul_le_mul_left p (show M0 ≤ c by omega)
          omega
        have : x = m := le_antisymm xm this
        subst this
        exact ne (by rw [Nat.sub_self, G.skX, G.rowX, neg_zero])
      have jin : M0 - c ∈ S := by
        rw [mem]
        refine ⟨by omega, by omega, ?_⟩
        simp only [hA]
        have e : m - (M0 - c) * p = x := by
          rw [Nat.sub_mul, mul_comm M0 p, pM, hc, mul_comm]
          omega
        rw [e]
        exact ne
      have gc : g ∣ c := by
        have := Nat.dvd_sub gM (gS _ jin)
        rwa [Nat.sub_sub_self cM.le] at this
      obtain ⟨u, hu⟩ := gc
      change (x : ℤ) ∈ AddSubgroup.zmultiples ((g * p : ℕ) : ℤ)
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨u, ?_⟩
      rw [hc, hu]
      push_cast
      ring
    have pmem : (p : ℤ) ∈ AddSubgroup.zmultiples ((g * p : ℕ) : ℤ) := by
      refine sub ?_
      rw [G.gen]
      exact AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 pmem
    have one : (g : ℤ) ∣ 1 := by
      simp only [zsmul_eq_mul] at hk
      push_cast at hk
      have h1 : (p : ℤ) * 1 = (p : ℤ) * (k * g) := by linear_combination -hk
      have h := mul_left_cancel₀ (by exact_mod_cast p0.ne' : (p : ℤ) ≠ 0) h1
      exact ⟨k, by linarith⟩
    exact Int.natCast_dvd_natCast.1 (by simpa using one) |> Nat.dvd_one.1
  exact ⟨S, fun j hj => ⟨(mem j).1 hj |>.1, (mem j).1 hj |>.2.1⟩,
    sym, gcd, fun j hj => (mem j).1 hj |>.2.2⟩

/-- The last-square identity on the actual layers, with the walk obtained
from the old support and its physical square equations. -/
theorem last_square_physical (D : Data X Y m n p q l r t M)
    (P : Profile Y m n p q t d W) (r0 : 0 < r) {w k : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w)
    (k0 : 0 < k) (fit : k * p + p ≤ m)
    (ne : X (m - k * p) (m - (m - k * p)) ≠ 0) :
    ((k * p : ℕ) : HField) * X (m - k * p) (m - (m - k * p)) *
        (V Y n (r + w) (n - t) - V Y n (r + w) (n - t - p))
      + (p : HField) * V Y n 0 (n - t) *
        (T X m n r w (((k * p : ℕ) : ℤ) - (m - n : ℕ))
          - T X m n r w (-((m - n : ℕ) : ℤ))) = 0 := by
  obtain ⟨S, hS, hsym, hgcd, active⟩ := D.last_square_support
  exact D.last_square_physical_of_support P r0 wq hw IH k0 fit ne S hS hsym hgcd active

/-- Equality of the two actual probes pays every fitted unsafe old site. -/
theorem last_square_unsafe_of_probe (D : Data X Y m n p q l r t M)
    (P : Profile Y m n p q t d W) (r0 : 0 < r) {w k : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w)
    (k0 : 0 < k) (fit : k * p + p ≤ m)
    (ne : X (m - k * p) (m - (m - k * p)) ≠ 0)
    (probe : V Y n (r + w) (n - t) = V Y n (r + w) (n - t - p)) :
    T X m n r w (((k * p : ℕ) : ℤ) - (m - n : ℕ))
      = T X m n r w (-((m - n : ℕ) : ℤ)) := by
  have eq := D.last_square_physical P r0 wq hw IH k0 fit ne
  rw [probe, sub_self, mul_zero, zero_add] at eq
  have cp := D.V0_lift.1
  have p0 : 0 < p := D.facts.2.2.1
  have pne : (p : HField) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
  exact sub_eq_zero.1 ((mul_eq_zero.1 eq).resolve_left (mul_ne_zero pne cp))

/-- With equal actual probes the whole fitted `q`-grid, including its unsafe
old sites, agrees with the actual lower reference. -/
theorem last_square_grid_of_probe (D : Data X Y m n p q l r t M)
    (P : Profile Y m n p q t d W) (r0 : 0 < r) {w : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w)
    (probe : V Y n (r + w) (n - t) = V Y n (r + w) (n - t - p))
    {y : ℤ} (qy : (q : ℤ) ∣ y) (yH : -((m - n : ℕ) : ℤ) ≤ y)
    (yn : y ≤ (n : ℤ) - q) :
    T X m n r w y = T X m n r w (-((m - n : ℕ) : ℤ)) := by
  obtain ⟨_, q0, p0, _, _, _, _, _, _, _, _, _, _⟩ := D.facts
  have nm := D.guard.nm
  have base := D.last_square_base P wq hw IH
  by_cases safe : X ((n : ℤ) - y).toNat (m - ((n : ℤ) - y).toNat) = 0
  · exact (D.safe_sites P wq hw IH qy yH yn safe).trans base.symm
  set a := ((n : ℤ) - y).toNat with ha
  have am : a ≤ m := by omega
  obtain ⟨c, hc⟩ := D.guard.supp a am safe
  have a0 : 0 < a := Nat.pos_of_ne_zero fun z => safe (by rw [z]; exact D.guard.rowX _)
  have ap : p ≤ a := Nat.le_of_dvd a0 ⟨c, hc⟩
  have alt : a < m := by
    rcases lt_or_eq_of_le am with h | h
    · exact h
    · exact absurd (by rw [h, Nat.sub_self, D.guard.skX, D.guard.rowX, neg_zero]) safe
  obtain ⟨k, hk⟩ : p ∣ m - a := Nat.dvd_sub D.guard.p_dvd ⟨c, hc⟩
  have k0 : 0 < k := Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at hk; omega
  have ke : k * p = m - a := by rw [hk, mul_comm]
  have fit : k * p + p ≤ m := by omega
  have e1 : ((k * p : ℕ) : ℤ) - (m - n : ℕ) = y := by omega
  have e2 : m - k * p = a := by omega
  have ne : X (m - k * p) (m - (m - k * p)) ≠ 0 := by simpa [e2] using safe
  have result := D.last_square_unsafe_of_probe P r0 wq hw IH k0 fit ne probe
  rwa [e1] at result

/-- At a fitted grade, the actual probe equality closes the whole induction
grade: the mixed list is cyclic and the earlier active shifts are individual
periods. -/
theorem last_square_good_of_probe (D : Data X Y m n p q l r t M)
    (P : Profile Y m n p q t d W) (r0 : 0 < r) {w : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w)
    (probe : V Y n (r + w) (n - t) = V Y n (r + w) (n - t - p)) :
    Good X Y m n q l r M w := by
  apply D.good_at wq hw IH
  intro y qy yH yn
  exact (D.last_square_grid_of_probe P r0 wq hw IH probe qy yH yn).trans
    (D.last_square_base P wq hw IH)

end SkewExistenceAyb.Induction.Data
