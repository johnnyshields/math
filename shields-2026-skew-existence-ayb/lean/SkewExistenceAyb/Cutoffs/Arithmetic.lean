/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `app:cutoffs`: the arithmetic of the last incidences and of the smaller comparisons

The backward induction on the gaps between earlier scores, the reach `eq:short-incidence`, and the
inequalities between the pitch `f`, the unit `s` and the lag `D` which place the translated rows of
`subsec:short-histories`.
-/

namespace SkewExistenceAyb.Cutoffs

/-- **Short gaps.**  The scores `l i`, `i₀ ≤ i ≤ k`, end at `R`; `u i` is the cumulative gcd through
the score, so it divides the score and is divided by the later ones.  If every gap is shorter than
the current divisor, `R - l i < u i` at each score.  This is the backward induction of
`prop:short-history` at the last earlier incidences. -/
theorem remaining_lt_divisor {l u : ℕ → ℕ} {R i₀ k : ℕ} (last : l k = R) (upos : 0 < u k)
    (udvd : ∀ i, i₀ ≤ i → i < k → u (i + 1) ∣ u i)
    (ul : ∀ i, i₀ ≤ i → i ≤ k → u i ∣ l i)
    (mono : ∀ i, i₀ ≤ i → i < k → l i ≤ l (i + 1))
    (short : ∀ i, i₀ ≤ i → i < k → l (i + 1) < l i + u i) :
    ∀ i, i₀ ≤ i → i ≤ k → l i ≤ R ∧ R - l i < u i := by
  have main : ∀ d i, i + d = k → i₀ ≤ i → l i ≤ R ∧ R - l i < u i := by
    intro d
    induction d with
    | zero =>
      intro i h hi
      obtain rfl : i = k := by omega
      have : 0 < u i := upos
      omega
    | succ d ih =>
      intro i h hi
      have ik : i < k := by omega
      obtain ⟨le, lt⟩ := ih (i + 1) (by omega) (by omega)
      have m := mono i hi ik
      have s := short i hi ik
      have dv := udvd i hi ik
      have gap : u (i + 1) ∣ l (i + 1) - l i :=
        Nat.dvd_sub (ul _ (by omega) (by omega)) (dv.trans (ul i hi ik.le))
      have both : u (i + 1) ∣ u i - (l (i + 1) - l i) := Nat.dvd_sub dv gap
      have := Nat.le_of_dvd (by omega) both
      omega
  intro i hi ik
  exact main (k - i) i (by omega) hi

/-- **`eq:short-incidence`**: at the first incidence `l_D < R` of the low end `y`, whose divisor
`u` divides `y`, the reach `W = (R - l_D) s + γ` of the lag satisfies `s + γ ≤ W < D = y s`. -/
theorem incidence_reach {R lD u y s γ D : ℕ} (lt : lD < R) (rem : R - lD < u) (uy : u ∣ y)
    (y0 : 0 < y) (γs : γ < s) (hD : D = y * s) :
    s + γ ≤ (R - lD) * s + γ ∧ (R - lD) * s + γ < D := by
  have le := Nat.le_of_dvd y0 uy
  have h1 := Nat.mul_le_mul_right s (show 1 ≤ R - lD by omega)
  have h2 := Nat.mul_le_mul_right s (show R - lD + 1 ≤ y by omega)
  rw [add_mul, one_mul] at h2
  rw [one_mul] at h1
  omega

/-- A multiple of `f` next to a number: `a < a / f * f + f`. -/
private theorem lt_floor_add (a : ℕ) {f : ℕ} (f0 : 0 < f) : a < a / f * f + f := by
  have h1 := Nat.mod_add_div a f
  have h2 := Nat.mod_lt a f0
  rw [mul_comm] at h1
  omega

/-- **Room for the translation at a new lag site.**  With `2 s ≤ D`, a pitch `f ∣ T < s` and
`n₀ = ⌊(D + W) / f⌋ f ≥ 2 T + f`, and `h = (s, f)`, one has `s + T ≤ n₀`, `s + f + h ≤ 2 s` and
`s + f + h ≤ n₀`. -/
theorem translation_room {s f T D W n₀ h : ℕ} (hD : 2 * s ≤ D) (f0 : 0 < f) (T0 : 0 < T)
    (fT : f ∣ T) (Ts : T < s) (hn : n₀ = (D + W) / f * f) (low : 2 * T + f ≤ n₀)
    (hh : h = Nat.gcd s f) : s + T ≤ n₀ ∧ s + f + h ≤ 2 * s ∧ s + f + h ≤ n₀ := by
  have fle := Nat.le_of_dvd T0 fT
  have floor := lt_floor_add (D + W) f0
  rw [← hn] at floor
  have hs : h ∣ s := hh ▸ Nat.gcd_dvd_left s f
  have hf : h ∣ f := hh ▸ Nat.gcd_dvd_right s f
  have h0 : 0 < h := hh ▸ Nat.gcd_pos_of_pos_right s f0
  have le : h ≤ s - f := Nat.le_of_dvd (by omega) (Nat.dvd_sub hs hf)
  refine ⟨by omega, by omega, ?_⟩
  rcases lt_trichotomy s (2 * f) with c | c | c
  · have : h ≤ 2 * f - s := Nat.le_of_dvd (by omega) (Nat.dvd_sub (dvd_mul_of_dvd_right hf 2) hs)
    omega
  · have hfs : h = f := by
      rw [hh, c]
      exact Nat.gcd_eq_right (dvd_mul_left f 2)
    have : 2 * s ≤ n₀ := by
      have dv : f ∣ 2 * s := c ▸ (dvd_mul_of_dvd_right (dvd_mul_left f 2) 2)
      rw [hn]
      calc 2 * s = 2 * s / f * f := (Nat.div_mul_cancel dv).symm
        _ ≤ (D + W) / f * f :=
          Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
    omega
  · have : h ≤ s - 2 * f :=
      Nat.le_of_dvd (by omega) (Nat.dvd_sub hs (dvd_mul_of_dvd_right hf 2))
    omega

/-- **The room at `D = 3 s`.**  If `f ∣ 2 s + γ - e` and `f ∣ T < s`, then
`2 s + T + γ - e ≤ ⌊(3 s + γ) / f⌋ f`. -/
theorem translation_room_three {s f T γ e : ℕ} (f0 : 0 < f) (T0 : 0 < T) (fT : f ∣ T) (Ts : T < s)
    (es : e < s) (dv : f ∣ 2 * s + γ - e) : 2 * s + T + γ - e ≤ (3 * s + γ) / f * f := by
  have T' : T ≤ s / f * f := by
    obtain ⟨k, rfl⟩ := fT
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le f0).2 (by rw [mul_comm]; omega))
  obtain ⟨a, ha⟩ := dv
  have : (a + s / f) * f ≤ (3 * s + γ) / f * f := by
    refine Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le f0).2 ?_)
    have := Nat.div_mul_le_self s f
    rw [add_mul, mul_comm a, ← ha]
    omega
  rw [add_mul, mul_comm a, ← ha] at this
  omega

/-- **The last occupied case.**  If `s ∣ f`, `s ∣ D`, `s ≤ T ≤ D - s`, `f ∣ T`, the split
`s + τ + f` does not fit below `D`, and `n₀ = ⌊(D + W) / f⌋ f ≥ 2 T + f` with `W < D`, then
`D = 2 s` and `f = T = s`. -/
theorem last_occupied_case {s f T D W τ : ℕ} (f0 : 0 < f) (sf : s ∣ f) (sD : s ∣ D)
    (sT : s ≤ T) (TD : T + s ≤ D) (fT : f ∣ T) (τs : τ < s) (nofit : D ≤ s + τ + f)
    (WD : W < D) (low : 2 * T + f ≤ (D + W) / f * f) : D = 2 * s ∧ f = s ∧ T = s := by
  have fle := Nat.le_of_dvd (by omega) fT
  have fD : D - s ≤ f := by
    by_contra c
    have : s ≤ D - s - f :=
      Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.dvd_sub sD dvd_rfl) sf)
    omega
  have le := Nat.div_mul_le_self (D + W) f
  obtain ⟨k, hk⟩ := sD
  have k2 : 2 ≤ k := by
    by_contra c
    have := Nat.mul_le_mul_left s (show k ≤ 1 by omega)
    omega
  have k3 : k < 3 := by
    by_contra c
    have := Nat.mul_le_mul_left s (show 3 ≤ k by omega)
    omega
  obtain rfl : k = 2 := by omega
  omega

/-- **Below the lag at an occupied site.**  If `s ∤ f`, `s ∣ D` and `f ≤ D - s`, then
`f ≤ D - s - h` with `h = (s, f)`. -/
theorem occupied_pitch_le {s f D : ℕ} (sf : ¬s ∣ f) (sD : s ∣ D)
    (fD : f + s ≤ D) : f + s + Nat.gcd s f ≤ D := by
  have ne : f ≠ D - s := fun c => sf (c ▸ Nat.dvd_sub sD dvd_rfl)
  have : Nat.gcd s f ≤ D - s - f :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.dvd_sub ((Nat.gcd_dvd_left s f).trans sD)
      (Nat.gcd_dvd_left s f)) (Nat.gcd_dvd_right s f))
  omega

/-- **The replaced short split.**  If `τ, σ` lie in `(γ, v - e)` and `v < h ≤ s / 2`, then
`τ + h` and `σ + s - h` lie strictly between `γ` and `s`, and their sum has increased by `s`. -/
theorem replaced_split {τ σ γ s h v e : ℕ} (γτ : γ < τ) (γσ : γ < σ) (τv : τ + e < v)
    (σv : σ + e < v) (vh : v < h) (hs : 2 * h ≤ s) :
    (γ < τ + h ∧ τ + h < s) ∧ (γ < σ + s - h ∧ σ + s - h < s) ∧
      (τ + h) + (σ + s - h) = τ + σ + s := by
  omega

/-- The hypotheses of `last_occupied_case` and `translation_room` are satisfiable. -/
example : (∃ s f T D W τ : ℕ, 0 < s ∧ s ∣ f ∧ s ∣ D ∧ T + s ≤ D ∧ f ∣ T ∧ τ < s ∧
    D ≤ s + τ + f ∧ W < D ∧ 2 * T + f ≤ (D + W) / f * f) ∧
    (∃ s f T D W : ℕ, 2 * s ≤ D ∧ f ∣ T ∧ T < s ∧ 2 * T + f ≤ (D + W) / f * f) :=
  ⟨⟨2, 2, 2, 4, 2, 0, by decide⟩, ⟨3, 1, 2, 6, 0, by decide⟩⟩

end SkewExistenceAyb.Cutoffs
