/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Subst
import SkewExistenceAyb.Coefficient.LagTests
import SkewExistenceAyb.Offsets.LagAssembly

/-!
# The first and last powers at a short width (`subsec:first-grid`)

The comparison has lag `t`, its matrix `X'` has lowest total `n = N - e`, the leading diagonal is
supported on multiples of `b` in the first exponent with `b ∣ t`, `e < b ≤ t`, and every positive
grade through `l`, `e ≤ l < b`, is zero.  Then the two tests of `lem:lag-marker` hold at
`(D, ω) = (t, e)`: the change of variable is trivial through `l`, the rows `t + j`, `0 < j ≤ l`,
vanish on every column before and after it, and the unions and intersections of the two heads are
the initial and final masks.

* `ShortStep`: the hypotheses.
* `ShortStep.rows`: trivial tangent and whole post rows.
* `ShortStep.unions`: the unions and intersections of the heads.
* `ShortStep.below`, `ShortStep.post`: the rows below the lag and the post rows, on every column.
* `ShortStep.lag_field`, `ShortStep.post_field`: the same as hypotheses of `lem:lag-slice`.
-/

namespace SkewExistenceAyb.FirstGrid

open Finset SkewGluing SkewExistenceAyb SkewExistenceAyb.Coefficient SkewExistenceAyb.LagMarker
  SkewExistenceAyb.Caps
open PowerSeries (coeff)

/-- The hypotheses of the first and last powers of `subsec:first-grid`, for the comparison
`X'(i, j) = substXY φ (ent h.xM) i j` of lag `t`, lowest total `N - e` and step `b`, with all
positive grades through `l` zero. -/
structure ShortStep {F G : Diagram} {N : ℕ} (h : Coequal F G N) (φ : PowerSeries HField)
    (t e b l : ℕ) : Prop where
  lag_low : ∀ i < t, uA h.left i = uA h.right i
  lag_ne : uA h.left t ≠ uA h.right t
  constant : PowerSeries.constantCoeff φ = 0
  linear : coeff 1 φ = 1
  e_le : e ≤ l
  l_lt : l < b
  b_le : b ≤ t
  b_dvd : b ∣ t
  room : t + e ≤ N
  /-- The lowest total is `N - e`. -/
  below_lowest : ∀ i j, i + j + e < N → substXY φ (ent h.xM) i j = 0
  /-- The leading diagonal has its first exponent on `b`. -/
  leading : ∀ i j, i + j + e = N → substXY φ (ent h.xM) i j ≠ 0 → b ∣ i
  /-- Every positive grade through `l` is zero, past the span included. -/
  grades : ∀ g i j, 0 < g → g ≤ l → i + j + e = N + g → substXY φ (ent h.xM) i j = 0
  /-- The visible pivot. -/
  pivot : substXY φ (ent h.xM) t (N - (t + e)) ≠ 0

namespace ShortStep

variable {F G : Diagram} {N : ℕ} {h : Coequal F G N} {φ : PowerSeries HField} {t e b l : ℕ}

theorem t_pos (H : ShortStep h φ t e b l) : 0 < t := by
  have := H.l_lt
  have := H.b_le
  omega

private theorem off (H : ShortStep h φ t e b l) {k : ℕ} (k0 : 0 < k) (kl : k ≤ l) :
    ¬ b ∣ t + k := fun d => by
  have := Nat.le_of_dvd k0 ((Nat.dvd_add_right H.b_dvd).1 d)
  have := H.l_lt
  omega

private theorem visible (H : ShortStep h φ t e b l) (i c : ℕ) (ti : t < i) (il : i ≤ t + l)
    (ic : i ≤ c) (cN : c ≤ N) : substXY φ (ent h.xM) i (N - c) = 0 := by
  have := H.e_le
  rcases lt_trichotomy (i + (N - c) + e) N with q | q | q
  · exact H.below_lowest _ _ q
  · by_contra ne
    have d := H.leading _ _ q ne
    rw [show i = t + (i - t) by omega] at d
    exact H.off (by omega) (by omega) d
  · exact H.grades (i + (N - c) + e - N) _ _ (by omega) (by omega) (by omega)

private theorem last (H : ShortStep h φ t e b l) (a : ℕ) (ha : a < N - (t + e)) :
    substXY φ (ent h.xM) t a = 0 :=
  H.below_lowest _ _ (by omega)

private theorem far (H : ShortStep h φ t e b l) (y : ℕ) (ty : t + e < y) (yl : y ≤ t + l)
    (yN : y + (t + e) ≤ N) : substXY φ (ent h.xM) (y + t) (N - (y + (t + e))) = 0 := by
  by_contra ne
  have d := H.leading _ _ (by omega) ne
  rw [show y + t = t + t + (y - t) by omega] at d
  have d' := (Nat.dvd_add_right (dvd_add H.b_dvd H.b_dvd)).1 d
  have := Nat.le_of_dvd (by omega) d'
  have := H.l_lt
  omega

private theorem vertical (H : ShortStep h φ t e b l) (j : ℕ) (j0 : 0 < j) (jl : j ≤ l) :
    substXY φ (ent h.xM) (t + j) (N - (t + e)) = 0 := by
  have := H.room
  exact H.grades j _ _ j0 jl (by omega)

private theorem transverse (H : ShortStep h φ t e b l) (j : ℕ) (j0 : 0 < j) (jl : j ≤ l) :
    substXY φ (ent h.xM) t (N - (t + e) + j) = 0 := by
  have := H.room
  exact H.grades j _ _ j0 jl (by omega)

/-- **Trivial tangent and whole post rows** (`subsec:first-grid`): the change of variable is
trivial through `l`, and the rows `t + j`, `0 < j ≤ l`, vanish before and after it. -/
theorem rows (H : ShortStep h φ t e b l) :
    (∀ r, 2 ≤ r → r ≤ l + 1 → coeff r φ = 0) ∧
      ∀ j, 0 < j → j ≤ l →
        (∀ a ≤ N, ent h.xM (t + j) a = 0) ∧ ∀ q ≤ N, substXY φ (ent h.xM) (t + j) q = 0 := by
  have m : max e l = l := max_eq_right H.e_le
  have lt : l < t := lt_of_lt_of_le H.l_lt H.b_le
  have := lag_marker_tests_subst h (J₀ := e) (s := l) H.t_pos (lt_of_le_of_lt H.e_le lt) lt
    H.lag_low H.lag_ne H.constant H.linear (by rw [m]; exact H.visible) H.pivot H.last H.far
    H.vertical H.transverse
  exact ⟨this.1, fun j j0 jl => (this.2 j j0 jl).2⟩

/-- **The true stopped unions** (`subsec:first-grid`): the unions of the two heads at `t` and at
`N - (t + e)` are the initial mask through `e`, the intersections are the final mask, and the
heads are exchanged between the two ends. -/
theorem unions (H : ShortStep h φ t e b l) :
    labels F t e ∪ labels G t e = labels F 0 e ∧
      labels F t e ∩ labels G t e = labels F (N - e) e ∧
      labels F (N - (t + e)) e ∪ labels G (N - (t + e)) e = labels F 0 e ∧
      labels F (N - (t + e)) e ∩ labels G (N - (t + e)) e = labels F (N - e) e ∧
      labels F (N - (t + e)) e = labels G t e ∧ labels G (N - (t + e)) e = labels F t e := by
  have lt : l < t := lt_of_lt_of_le H.l_lt H.b_le
  exact lag_marker_unions_subst h (J₀ := e) (s := l) H.t_pos H.e_le lt H.lag_low H.lag_ne
    H.constant H.linear H.visible H.pivot H.last H.far H.vertical H.transverse

private theorem powC_flat {r x : ℕ} (H : ShortStep h φ t e b l) (rx : r < x) (xr : x ≤ r + l) :
    powC φ x r = 0 := by
  have flat : (PowerSeries.X : PowerSeries HField) ^ (l + 2) ∣ φ - PowerSeries.X := by
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
    rw [map_sub, PowerSeries.coeff_X]
    rcases m with _ | _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, H.constant, ite_eq_right zero_ne_one,
        sub_zero]
    · rw [H.linear, ite_eq_left rfl, sub_self]
    · rw [H.rows.1 (m + 2) (by omega) (by omega), ite_eq_right (by omega), sub_zero]
  have step : (PowerSeries.X : PowerSeries HField) ^ (l + 2 + (r - 1)) ∣
      φ ^ r - PowerSeries.X ^ r := by
    rw [pow_add, ← geom_sum₂_mul φ PowerSeries.X r, mul_comm (∑ i ∈ range r, _)]
    refine mul_dvd_mul flat (dvd_sum fun i hi => ?_)
    have := mem_range.1 hi
    have X_φ : (PowerSeries.X : PowerSeries HField) ∣ φ := PowerSeries.X_dvd_iff.2 H.constant
    rw [show r - 1 = i + (r - 1 - i) by omega, pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd X_φ i) (dvd_of_eq (by congr 1; omega))
  have z := PowerSeries.X_pow_dvd_iff.1 step x (by omega)
  rw [map_sub, PowerSeries.coeff_X_pow, ite_eq_right (by omega), sub_zero] at z
  exact z

/-- The rows below the lag, after the substitution, on every column. -/
theorem below (H : ShortStep h φ t e b l) {x : ℕ} (xt : x < t) (q : ℕ) :
    substXY φ (ent h.xM) x q = 0 := by
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r _ => ?_
  have := mem_range.1 hp
  have := H.room
  rcases Nat.lt_or_ge N r with c | c
  · rw [show ent h.xM p r = 0 from dite_eq_right (by omega), mul_zero]
  · rw [rows_below_lag h H.t_pos H.lag_low (p := p) (by omega) (by omega) r c, mul_zero]

/-- The post rows `t < x < t + b`, on every column, when every positive grade below `b` is
zero. -/
theorem post (H : ShortStep h φ t e b l) (full : l + 1 = b) {x : ℕ} (tx : t < x)
    (xb : x < t + b) (q : ℕ) : substXY φ (ent h.xM) x q = 0 := by
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r _ => ?_
  have := mem_range.1 hp
  have := H.room
  have := H.b_le
  have := H.l_lt
  have := H.e_le
  have zero : ∀ p, p < t ∨ p = x → ent h.xM p r = 0 := by
    intro p hp
    rcases Nat.lt_or_ge N r with c | c
    · exact dite_eq_right (by omega)
    rcases Nat.lt_or_ge N p with d | d
    · exact dite_eq_right (by omega)
    rcases hp with hp | rfl
    · exact rows_below_lag h H.t_pos H.lag_low hp d r c
    · have := (H.rows.2 (p - t) (by omega) (by omega)).1 r c
      rwa [show t + (p - t) = p by omega] at this
  rcases Nat.lt_or_ge p t with c | c
  · rw [zero p (Or.inl c), mul_zero]
  rcases (show p ≤ x by omega).lt_or_eq with d | d
  · rw [H.powC_flat d (by omega), zero_mul, zero_mul]
  · rw [zero p (Or.inr d), mul_zero]

/-- The hypothesis `lag` of `lem:lag-slice` (`Offsets.Arrays.lag_slice`). -/
theorem lag_field (H : ShortStep h φ t e b l) (n d : ℕ) :
    ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → x < t →
      Offsets.zEntry (substXY φ (ent h.xM)) x y = 0 := by
  intro α _ x y _ xt
  unfold Offsets.zEntry
  split_ifs with c
  · exact H.below (by omega) _
  · rfl

/-- The hypothesis `post` of `lem:lag-slice` (`Offsets.Arrays.lag_slice`), when every positive
grade below `b` is zero. -/
theorem post_field (H : ShortStep h φ t e b l) (full : l + 1 = b) (n d : ℕ) :
    ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → (t : ℤ) < x → x < t + b →
      Offsets.zEntry (substXY φ (ent h.xM)) x y = 0 := by
  intro α _ x y _ tx xb
  unfold Offsets.zEntry
  split_ifs with c
  · exact H.post full (by omega) (by omega) _
  · rfl

end ShortStep

end SkewExistenceAyb.FirstGrid
