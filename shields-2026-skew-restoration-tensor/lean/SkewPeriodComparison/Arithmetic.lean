-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/Arithmetic.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/Arithmetic.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/Arithmetic.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# The period arithmetic

Formalizes the integer and sign steps of `shields-2026-skew-period-comparison.tex` that the
proofs consume: the atom counts of `lem:fusion-average`, the coprimality steps of
`lem:equal-fusions` and `thm:nonparallel-lcm`, the section grid and collar bound of
`lem:corner-spacing`, the pivot mismatch of `lem:modular-saturation` and `thm:ordinary-probes`,
the nondividing weights of `thm:heterogeneous-reduction` and `prop:oo-residue-reduction`, the
positive top coefficients of `lem:high-quotients`, `lem:long-high-identity`,
`lem:oo-window-construction`, `lem:two-window-recognition` and `lem:oo-positive-gauge`, the area
bound of `thm:ordinary-probes`, the cutoffs of `cor:cross-type` and `prop:prime-power-mo`, and the
drift of `lem:wide-ordinary`.

Every statement is stated with the paper's own parameters and nothing else.

Sorry-free.
-/

namespace SkewPeriodComparison

/-! ### `sec:lcm` -/

/-- **`lem:fusion-average`, the first assertion.**  With `n = bA - f = aB - h`, `0 ≤ f`,
`h ≤ a - 1` and `a > b`, one has `A ≥ B`. -/
theorem atom_count_ge {a b A B f h : ℤ} (hab : b < a) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hf : 0 ≤ f) (hh : h ≤ a - 1) (hn : b * A - f = a * B - h) : B ≤ A := by
  by_contra hlt
  push Not at hlt
  have h1 : a * (A + 1) ≤ a * B := by nlinarith
  nlinarith

/-- **`lem:equal-fusions`, the thresholds differ.**  For coprime `a, b`, `a α = b β` with
`1 ≤ α ≤ b - 2` is impossible: it forces `b ∣ α`. -/
theorem threshold_ne {a b α β : ℤ} (hcop : IsCoprime a b) (hα : 1 ≤ α) (hαb : α ≤ b - 2)
    (h : a * α = b * β) : False := by
  have hd : b ∣ a * α := ⟨β, h⟩
  have := hcop.symm.dvd_of_dvd_mul_left hd
  have := Int.le_of_dvd (by omega) this
  omega

/-- **`thm:nonparallel-lcm`, the closing step.**  With `h' = a - 1 - h` and `f' = b - 1 - f`,
`b ∣ h - f` and `b ∣ h' - f'` contradict coprimality of `a, b` when `b ≥ 2`. -/
theorem nonparallel_contradiction {a b f h : ℤ} (hcop : IsCoprime a b) (hb : 2 ≤ b)
    (h₁ : b ∣ h - f) (h₂ : b ∣ (a - 1 - h) - (b - 1 - f)) : False := by
  have hsum : b ∣ a := by
    have := dvd_add h₁ h₂
    have e : (h - f) + ((a - 1 - h) - (b - 1 - f)) = a - b := by ring
    rw [e] at this
    simpa using dvd_add this (dvd_refl b)
  have hu : IsUnit b := hcop.symm.isUnit_of_dvd' (dvd_refl b) hsum
  rcases Int.isUnit_iff.mp hu with e | e <;> omega

/-- **`lem:end-spread`, the boundary case.**  `a = 2b` is not coprime to `b` when `b ≥ 2`. -/
theorem not_coprime_two_mul {b : ℤ} (hb : 2 ≤ b) : ¬ IsCoprime (2 * b) b := by
  intro h
  have hu : IsUnit b := h.symm.isUnit_of_dvd' (dvd_refl b) (dvd_mul_left b 2)
  rcases Int.isUnit_iff.mp hu with e | e <;> omega

/-! ### `sec:recovered-entry` -/

/-- **`lem:corner-spacing`, the section grid.**  If `p = a d`, `q = b d` with `d > 0` and `a, b`
coprime, then `p (x - 1) = q (y - m)` forces `x = 1 + b k` and `y = m + a k`. -/
theorem section_grid {a b d x y m : ℤ} (hcop : IsCoprime a b) (hb : b ≠ 0) (hd : 0 < d)
    (h : (a * d) * (x - 1) = (b * d) * (y - m)) :
    ∃ k : ℤ, x = 1 + b * k ∧ y = m + a * k := by
  have h' : a * (x - 1) = b * (y - m) := by
    have : d * (a * (x - 1)) = d * (b * (y - m)) := by linarith [h]
    exact mul_left_cancel₀ hd.ne' this
  obtain ⟨k, hk⟩ : b ∣ x - 1 := hcop.symm.dvd_of_dvd_mul_left ⟨y - m, h'⟩
  refine ⟨k, by linarith, ?_⟩
  have : b * (a * k) = b * (y - m) := by rw [← h', hk]; ring
  have := mul_left_cancel₀ hb this
  linarith

/-- **`lem:corner-spacing`, `k_i ≥ 1`.**  A section area `1 + b k ≥ 2` with `b > 0` gives
`k ≥ 1`. -/
theorem section_increment_pos {b k : ℤ} (hb : 0 < b) (h : 2 ≤ 1 + b * k) : 1 ≤ k := by
  by_contra hk
  push Not at hk
  nlinarith

/-- **`lem:corner-spacing`, `m < a`.**  From `m q + u = p + w`, `0 ≤ u`, `w < p`, `p = a d`,
`q = b d`, `d > 0` and `b ≥ 2`, one has `m < a`. -/
theorem selected_span_lt {a b d m u w : ℤ} (hd : 0 < d) (hb : 2 ≤ b) (hu : 0 ≤ u)
    (hw : w < a * d) (hm : 0 ≤ m) (h : m * (b * d) + u = a * d + w) : m < a := by
  have h1 : m * b * d < 2 * a * d := by nlinarith
  have h2 : m * b < 2 * a := by
    by_contra hc; push Not at hc; nlinarith
  nlinarith

/-! ### `sec:older-cells` and `sec:positive-oo` -/

/-- **The pivot mismatch** (`lem:modular-saturation`, `thm:ordinary-probes`).  With `p = a d`,
`q = b d`, `d > 0`, coprime `a, b` and the common pivot `p + w = m q + u`, no source index
`2 ≤ j ≤ b` has `j p + w = k q + u`. -/
theorem pivot_mismatch {a b d m u w j k : ℤ} (hcop : IsCoprime a b) (hd : 0 < d)
    (hL : a * d + w = m * (b * d) + u) (hj : 2 ≤ j) (hjb : j ≤ b)
    (hp : j * (a * d) + w = k * (b * d) + u) : False := by
  have h1 : (a * d) * (j - 1) = (b * d) * (k - m) := by linarith
  obtain ⟨t, ht, -⟩ := section_grid hcop (by omega) hd h1
  rcases lt_trichotomy t 0 with h | h | h
  · nlinarith
  · subst h; omega
  · nlinarith

/-- **The nondividing weight** (`thm:heterogeneous-reduction`, `lem:empty-nonribbon`).  For
coprime `a, b` with `b ≥ 2`, no weight `a + b x` is divisible by `b`; in particular `a - b m` is
not. -/
theorem weight_not_dvd {a b x : ℤ} (hcop : IsCoprime a b) (hb : 2 ≤ b) : ¬ b ∣ a + b * x := by
  intro h
  have ha : b ∣ a := by simpa using dvd_sub h (dvd_mul_right b x)
  have hu : IsUnit b := hcop.symm.isUnit_of_dvd' (dvd_refl b) ha
  rcases Int.isUnit_iff.mp hu with e | e <;> omega

/-- **The wide mark** (`thm:heterogeneous-reduction`, `prop:oo-residue-reduction`).  If
`p + w = m q + u` and `q ∤ p`, then `q ∤ w - u`. -/
theorem wide_mark_not_dvd {p q m u w : ℤ} (hL : p + w = m * q + u) (hqp : ¬ q ∣ p) :
    ¬ q ∣ w - u := by
  intro h
  apply hqp
  have : p = m * q - (w - u) := by linarith
  rw [this]
  exact dvd_sub (dvd_mul_left q m) h

/-- **`thm:ordinary-probes`, the area bound.**  With `K ≥ 2` and `ℓ > 0`, the probe area bound
`n - ℓ (K - 1)` is strictly below `n`. -/
theorem probe_area_lt {n ℓ K : ℤ} (hℓ : 0 < ℓ) (hK : 2 ≤ K) : n - ℓ * (K - 1) < n := by
  nlinarith

/-- **`thm:heterogeneous-reduction`, the exponent.**  `K ≥ t + 1` and `b ≥ 2` give
`b K - 2 t > 0`. -/
theorem hat_exponent_pos {b K t : ℤ} (hb : 2 ≤ b) (ht : 0 ≤ t) (hK : t + 1 ≤ K) :
    0 < b * K - 2 * t := by
  nlinarith

/-! ### Top coefficients -/

/-- **`lem:high-quotients`**, the three top coefficients, positive for `0 < ρ < p`, `b ≥ 2` and
boundary bits in `{0, 1}`. -/
theorem high_quotient_tops {p ρ : ℝ} {b : ℕ} (hb : 2 ≤ b) (hρ : 0 < ρ) (hρp : ρ < p)
    {u₀ v₀ e r₀ s₀ : ℝ} (hu : u₀ = 0 ∨ u₀ = 1) (hv : v₀ = 0 ∨ v₀ = 1) (he : e = 0 ∨ e = 1)
    (hr : r₀ = 0 ∨ r₀ = 1) (hs : s₀ = 0 ∨ s₀ = 1) :
    0 < (b + 1) * p + (1 - u₀ - v₀) * ρ ∧ 0 < b * p + (e - v₀) * ρ ∧
      0 < (b - 1) * p + (r₀ + s₀ - 1) * ρ := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨?_, ?_, ?_⟩ <;>
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases he with rfl | rfl <;>
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> nlinarith

/-- **`prop:oo-residue-reduction`**, the same tops at an arbitrary phase `|ρ| < p`: each has
absolute value at least `(b - 1) p - |ρ| > 0`. -/
theorem residue_tops_ne_zero {p ρ : ℝ} {b : ℕ} (hb : 2 ≤ b) (hρp : |ρ| < p)
    {c : ℝ} (hc : -1 ≤ c ∧ c ≤ 1) {k : ℝ} (hk : k = b + 1 ∨ k = b ∨ k = b - 1) :
    (b - 1) * p - |ρ| ≤ |k * p + c * ρ| ∧ 0 < (b - 1) * p - |ρ| := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < p := lt_of_le_of_lt (abs_nonneg ρ) hρp
  have hcρ : |c * ρ| ≤ |ρ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg ρ) (abs_le.mpr hc)
  have hkp : (b - 1) * p ≤ k * p := by
    rcases hk with rfl | rfl | rfl <;> nlinarith
  refine ⟨?_, by nlinarith⟩
  calc (b - 1) * p - |ρ| ≤ k * p - |c * ρ| := by linarith
    _ ≤ |k * p + c * ρ| := by
        have := abs_sub_abs_le_abs_sub (k * p) (-(c * ρ))
        rw [abs_neg, sub_neg_eq_add] at this
        have hkp0 : 0 ≤ k * p := by nlinarith
        rw [abs_of_nonneg hkp0] at this
        exact this

/-- **`lem:long-high-identity`, the scalar.**  With `|1 - ι| ≤ 1` and `|ϑ| < p`, the scalar
`p + (1 - ι) ϑ` is nonzero. -/
theorem long_scalar_ne_zero {p ι ϑ : ℝ} (hι : |1 - ι| ≤ 1) (hϑ : |ϑ| < p) :
    p + (1 - ι) * ϑ ≠ 0 := by
  have h : |(1 - ι) * ϑ| < p := by
    rw [abs_mul]
    calc |1 - ι| * |ϑ| ≤ 1 * |ϑ| := mul_le_mul_of_nonneg_right hι (abs_nonneg ϑ)
      _ < p := by linarith
  intro h0
  have : (1 - ι) * ϑ = -p := by linarith
  rw [this, abs_neg] at h
  have := abs_nonneg p
  have := le_abs_self p
  linarith

/-- **`lem:oo-window-construction`, the tops.**  For `0 < θ < Q`, flags in `{0, 1}`, `N ≥ 2`
and `a > m ≥ 1`, the three tops `N Q + (1 - U - V) θ`, `a Q + (e₀ - V) θ` and
`(a - m) Q + (u + v - 1) θ` are positive, bounded below by `N Q - θ`, `a Q - θ` and
`(a - m) Q - θ`. -/
theorem window_tops_pos {Q θ : ℝ} (hθ : 0 < θ) (hθQ : θ < Q) {N a m : ℕ} (hN : 2 ≤ N)
    (ham : m < a) (hm : 1 ≤ m) {U V e₀ u v : ℝ} (hU : U = 0 ∨ U = 1) (hV : V = 0 ∨ V = 1)
    (he : e₀ = 0 ∨ e₀ = 1) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    (N * Q - θ ≤ N * Q + (1 - U - V) * θ ∧ 0 < N * Q - θ) ∧
      (a * Q - θ ≤ a * Q + (e₀ - V) * θ ∧ 0 < a * Q - θ) ∧
      ((a - m) * Q - θ ≤ (a - m) * Q + (u + v - 1) * θ ∧ 0 < (a - m) * Q - θ) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ham' : (m : ℝ) + 1 ≤ a := by exact_mod_cast ham
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have bit : ∀ x : ℝ, x = 0 ∨ x = 1 → 0 ≤ x ∧ x ≤ 1 := by
    rintro x (rfl | rfl) <;> norm_num
  obtain ⟨hU0, hU1⟩ := bit U hU
  obtain ⟨hV0, hV1⟩ := bit V hV
  obtain ⟨he0, he1⟩ := bit e₀ he
  obtain ⟨hu0, hu1⟩ := bit u hu
  obtain ⟨hv0, hv1⟩ := bit v hv
  have hQ : 0 < Q := hθ.trans hθQ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_right (show -1 ≤ 1 - U - V by linarith) hθ.le]
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show -1 ≤ e₀ - V by linarith) hθ.le]
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show -1 ≤ u + v - 1 by linarith) hθ.le]
  · nlinarith

/-- **`lem:two-window-recognition`, the least top.**  With `b ≥ 2` and `0 < ρ < p`, the least
top bound `(b - 1) p - ρ` is positive. -/
theorem two_window_top_pos {p ρ : ℝ} {b : ℕ} (hb : 2 ≤ b) (hρp : ρ < p) (hρ : 0 < ρ) :
    0 < (b - 1) * p - ρ := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith

/-- **`lem:oo-positive-gauge`, the phase.**  For an integer phase `0 ≤ ρ < P`, with horizontal
reading `σ = 1` whenever `ρ = 0` and `σ = ±1` otherwise, `0 < 2ρ + σ < 2P`. -/
theorem positive_gauge_phase {ρ σ P : ℤ} (hρ : 0 ≤ ρ) (hρP : ρ < P) (hσ : σ = 1 ∨ σ = -1)
    (h0 : ρ = 0 → σ = 1) : 0 < 2 * ρ + σ ∧ 2 * ρ + σ < 2 * P := by
  rcases hσ with rfl | rfl
  · omega
  · have : ρ ≠ 0 := fun h => by have := h0 h; omega
    omega

/-! ### `sec:parent` -/

/-- **`prop:empty-parent-entry`, the valuation balance.**  `α (N_C - m N_D) = z` with
`N_C - m N_D < 0` and `α, z ≥ 0` forces `α = z = 0`. -/
theorem valuation_balance {α z c : ℤ} (hα : 0 ≤ α) (hz : 0 ≤ z) (hc : c < 0)
    (h : α * c = z) : α = 0 ∧ z = 0 := by
  constructor <;> nlinarith

/-- **`lem:wide-ordinary`, the drift.**  `b D + (u + v - (b - 1)) = 0` with `0 ≤ u, v` and
`u + v ≤ 2 (b - 1)` forces `D = 0` and `u + v = b - 1`. -/
theorem drift_zero {b D u v : ℤ} (hb : 1 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 2 * (b - 1)) (h : b * D + (u + v - (b - 1)) = 0) :
    D = 0 ∧ u + v = b - 1 := by
  have h1 : -(b - 1) ≤ u + v - (b - 1) := by linarith
  have h2 : u + v - (b - 1) ≤ b - 1 := by linarith
  have hD : D = 0 := by
    rcases lt_trichotomy D 0 with hD | hD | hD
    · nlinarith
    · exact hD
    · nlinarith
  subst hD
  constructor <;> linarith

/-! ### `sec:cross` -/

/-- **`cor:cross-type`, the cutoff.**  For `2 ≤ L ≤ a`, the cutoff `a - ⌊a / L⌋ + 1` is at most
`a`. -/
theorem cutoff_le {a L : ℕ} (hL : 0 < L) (hLa : L ≤ a) : a - a / L + 1 ≤ a := by
  have : 1 ≤ a / L := (Nat.one_le_div_iff hL).mpr hLa
  have : a / L ≤ a := Nat.div_le_self a L
  omega

/-- **`cor:cross-type`, the prime.**  A prime power `L = ℓ^e ≥ 2` dividing `b`, with `a`
coprime to `b`, does not have `ℓ ∣ a`. -/
theorem prime_not_dvd {a b ℓ e : ℕ} (hℓ : ℓ.Prime) (he : 1 ≤ e) (hL : ℓ ^ e ∣ b)
    (hcop : Nat.Coprime a b) : ¬ ℓ ∣ a := by
  intro ha
  have hb : ℓ ∣ b := (dvd_pow_self ℓ (by omega)).trans hL
  have hll : Nat.Coprime ℓ ℓ := (hcop.coprime_dvd_left ha).coprime_dvd_right hb
  rw [Nat.coprime_self] at hll
  exact hℓ.one_lt.ne' hll

/-- **`prop:prime-power-mo`, the harmonic exceeds `q`.**  With `L ∣ b`, `L ≤ b < a`, `p = a d`
and `q = b d`, `d > 0`, the harmonic `s = (b / L) p` exceeds `q`. -/
theorem harmonic_gt {a b d L : ℕ} (hd : 0 < d) (hL : L ∣ b) (hL0 : 0 < L) (hab : b < a)
    (hLb : L ≤ b) : b * d < (b / L) * (a * d) := by
  obtain ⟨c, rfl⟩ := hL
  rw [Nat.mul_div_cancel_left c hL0]
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hLb; omega)
  have : L * c * d < c * (a * d) := by
    have h1 : L < a := lt_of_le_of_lt hLb hab
    calc L * c * d = c * (L * d) := by ring
      _ < c * (a * d) := by
        apply Nat.mul_lt_mul_of_pos_left _ hc
        exact Nat.mul_lt_mul_of_pos_right h1 hd
  exact this

/-- **`prop:prime-power-mo`, the two objectives.**  The cutoff `a - ⌊a / L⌋ + 1` is
nondecreasing in `L`, and the harmonic `(b / L) p` is nonincreasing in `L` over divisors. -/
theorem cutoff_mono {a L L' : ℕ} (hL : 0 < L) (hLL : L ≤ L') :
    a - a / L + 1 ≤ a - a / L' + 1 := by
  have : a / L' ≤ a / L := Nat.div_le_div_left hLL hL
  have : a / L ≤ a := Nat.div_le_self a L
  omega

theorem harmonic_anti {b p L L' : ℕ} (hL : 0 < L) (hLL : L ≤ L') :
    (b / L') * p ≤ (b / L) * p :=
  Nat.mul_le_mul_right p (Nat.div_le_div_left hLL hL)

end SkewPeriodComparison
