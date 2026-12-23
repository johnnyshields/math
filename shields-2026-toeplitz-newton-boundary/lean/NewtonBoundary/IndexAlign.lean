/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.DiscPlacement
import NewtonBoundary.SubdominantGeom

/-!
# The index alignment

`thm:ML-spectrum` takes its index alignment from the cited enumeration.  This module proves it,
by splicing the two regimes that `InteriorCount` and `SubdominantGeom` open up:

* below `k_0 = ⌊m/5⌋ - 1` the Hadamard gap in the Taylor coefficients counts the zeros exactly,
  and `DiscPlacement` reads that count against the discs;
* from `k_0` upward the summed subdominant bound makes the Rouché comparison effective, so each
  disc holds exactly one zero and the gaps between them hold none.

The splice is an induction on `k`: knowing `w_{k-1}` is in the disc about `s_k`, the next zero
`w_k` is above it, is not in that disc (which holds only one), is not in a gap, and cannot be as
far out as the disc about `s_{k+2}` (which would leave the disc about `s_{k+1}` holding a zero
below `w_{k-1}`).  So it is in the disc about `s_{k+1}`.

## Main results

* `norm_mlSub_lt_norm_mlDom_geom` — the Rouché comparison, off the summed bound.
* `existsUnique_Phi_zero_disc_geom` — one zero per disc.
* `Phi_ne_zero_gap` — none between.
-/

open Metric Filter

namespace NewtonBoundary

variable {m : ℕ}

/-- **The Rouché comparison, from the summed bound.**  On the circle `‖w‖ = ρ` about `s_j` the
remainder is below the dominant pair as soon as `2e^{2ρ\sin(2π/m)}u/(1-u)` is below
`2ρ\sin(π/m)(1-2ρ\sin(π/m))` — a criterion with no factor of `m` in it. -/
theorem norm_mlSub_lt_norm_mlDom_geom (hm : 3 ≤ m) (j : ℕ) {ρ : ℝ} {w : ℂ}
    (hρ : 0 < ρ) (hw : ‖w‖ = ρ)
    (hρ2 : 2 * ρ * Real.sin (Real.pi / m) ≤ 1)
    (hSρ : 0 < mlZero m j - ρ)
    (hside : ρ ≤ (mlZero m j - ρ) * Real.sin (Real.pi / m))
    (hcrit : 2 * Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
        * (mlGeom m (mlZero m j - ρ) / (1 - mlGeom m (mlZero m j - ρ)))
        < 2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m))) :
    ‖mlSub m (((mlZero m j : ℝ) : ℂ) + w)‖ < ‖mlDom m (((mlZero m j : ℝ) : ℂ) + w)‖ := by
  have hnum := norm_mlSub_le_geom_circle (m := m) hm (S := mlZero m j) (ρ := ρ)
    hρ.le hSρ hside (le_of_eq hw)
  have hden := norm_mlDom_ge hm j hw hρ2
  have hE : (0 : ℝ) < Real.exp ((mlZero m j + w.re) * Real.cos (Real.pi / m)
      - w.im * Real.sin (Real.pi / m)) := Real.exp_pos _
  refine lt_of_le_of_lt hnum (lt_of_lt_of_le ?_ hden)
  rw [mul_comm (Real.exp ((mlZero m j + w.re) * Real.cos (Real.pi / m)
      - w.im * Real.sin (Real.pi / m)))]
  exact mul_lt_mul_of_pos_right hcrit hE

/-- **One zero per disc.**  `Φ_m(z^m)` has exactly one zero in the disc of radius `ρ` about the
two-term zero `s_j`. -/
theorem existsUnique_Phi_zero_disc_geom (hm : 3 ≤ m) (j : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < Real.pi / Real.sin (Real.pi / m))
    (hρ2 : 2 * ρ * Real.sin (Real.pi / m) < 1)
    (hSρ : 0 < mlZero m j - ρ)
    (hside : ρ ≤ (mlZero m j - ρ) * Real.sin (Real.pi / m))
    (hcrit : 2 * Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
        * (mlGeom m (mlZero m j - ρ) / (1 - mlGeom m (mlZero m j - ρ)))
        < 2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m))) :
    ∃! z : ℂ, z ∈ ball ((mlZero m j : ℝ) : ℂ) ρ ∧ Phi m (z ^ m) = 0 := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hcomp : ∀ w : ℂ, ‖w‖ = ρ →
      ‖mlSub m (((mlZero m j : ℝ) : ℂ) + w)‖ < ‖mlDom m (((mlZero m j : ℝ) : ℂ) + w)‖ :=
    fun w hw => norm_mlSub_lt_norm_mlDom_geom hm j hρ hw hρ2.le hSρ hside hcrit
  -- exactly one zero of the exponential sum, by Rouché against the dominant pair
  have hone : Shields.zeroCount (mlSum m) ((mlZero m j : ℝ) : ℂ) ρ = 1 := by
    have hfun : mlSum m = mlDom m + mlSub m := funext fun s => mlSum_split (by omega) s
    rw [hfun]
    refine Shields.zeroCount_add_eq_one hρ (analyticOnNhd_mlDom m _) (analyticOnNhd_mlSub m _) ?_
      (zeroCount_mlDom_eq_one hm j hρ hρ1)
    intro z hz
    have hw : ‖z - ((mlZero m j : ℝ) : ℂ)‖ = ρ := by
      rw [← dist_eq_norm]; exact mem_sphere.mp hz
    have h := hcomp _ hw
    rwa [show ((mlZero m j : ℝ) : ℂ) + (z - ((mlZero m j : ℝ) : ℂ)) = z by ring] at h
  -- transfer to `Φ_m`
  have hne0 : ∀ z ∈ ball ((mlZero m j : ℝ) : ℂ) ρ, z ≠ 0 := by
    intro z hz hz0
    rw [hz0, mem_ball, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (mlZero_pos hm j)] at hz
    linarith
  have hns : ∀ z ∈ sphere ((mlZero m j : ℝ) : ℂ) ρ, mlSum m z ≠ 0 := by
    intro z hz
    have hw : ‖z - ((mlZero m j : ℝ) : ℂ)‖ = ρ := by
      rw [← dist_eq_norm]; exact mem_sphere.mp hz
    have hlt := hcomp _ hw
    rw [show ((mlZero m j : ℝ) : ℂ) + (z - ((mlZero m j : ℝ) : ℂ)) = z by ring] at hlt
    intro h0
    have hsplit : mlDom m z = -mlSub m z := by
      have hs := mlSum_split (m := m) (by omega) z
      rw [h0] at hs
      linear_combination -hs
    rw [hsplit, norm_neg] at hlt
    exact absurd hlt (lt_irrefl _)
  obtain ⟨t, g, hsmem, hg, hgne, hfac⟩ :=
    Shields.exists_zeroFactor hρ (analyticOnNhd_mlSum m _) hns
  have hcard : Multiset.card t = 1 := by
    rw [← Shields.zeroCount_eq_card hsmem hg hgne hfac]; exact hone
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hcard
  refine ⟨z₀, ⟨hsmem z₀ (by rw [hz₀]; exact Multiset.mem_singleton_self z₀), ?_⟩, ?_⟩
  · have hzero : mlSum m z₀ = 0 := by
      rw [hfac z₀, hz₀, show Shields.zeroFactor ({z₀} : Multiset ℂ) z₀ = z₀ - z₀ by
        simp [Shields.zeroFactor], sub_self, zero_mul]
    exact (Phi_eq_zero_iff_mlSum (by omega)
      (hne0 z₀ (hsmem z₀ (by rw [hz₀]; exact Multiset.mem_singleton_self z₀)))).mpr hzero
  · rintro z ⟨hzball, hzPhi⟩
    have hzsum : mlSum m z = 0 := (Phi_eq_zero_iff_mlSum (by omega) (hne0 z hzball)).mp hzPhi
    have : Shields.zeroFactor t z * g z = 0 := by rw [← hfac z]; exact hzsum
    rcases mul_eq_zero.mp this with h | h
    · rw [hz₀] at h
      have hz : z - z₀ = 0 := by simpa [Shields.zeroFactor] using h
      exact sub_eq_zero.mp hz
    · exact absurd h (hgne z (ball_subset_closedBall hzball))

/-! ### On the real axis -/

/-- `x/(1-x)` increases on `[0,1)`. -/
theorem div_one_sub_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    a / (1 - a) ≤ b / (1 - b) := by
  have h1 : 0 < 1 - b := by linarith
  have h2 : 0 < 1 - a := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

/-- **The real comparison, from the summed bound.**  Past a reference point `S₀` where the
criterion holds, the remainder is below the dominant pair's size at distance `ρ`. -/
theorem mlSub_lt_mlDom_geom (hm : 3 ≤ m) {ρ s S₀ : ℝ} (hS₀ : 0 < S₀) (hle : S₀ ≤ s)
    (hcrit : mlGeom m S₀ / (1 - mlGeom m S₀) < Real.sin (ρ * Real.sin (Real.pi / m))) :
    ‖mlSub m (s : ℂ)‖
      < 2 * Real.exp (s * Real.cos (Real.pi / m))
          * Real.sin (ρ * Real.sin (Real.pi / m)) := by
  have hs0 : 0 < s := lt_of_lt_of_le hS₀ hle
  have hE : (0 : ℝ) < Real.exp (s * Real.cos (Real.pi / m)) := Real.exp_pos _
  have hu0 : 0 < mlGeom m s := mlGeom_pos m s
  have hu1 : mlGeom m s < 1 := mlGeom_lt_one hm hs0
  have hv1 : mlGeom m S₀ < 1 := mlGeom_lt_one hm hS₀
  have hmono : mlGeom m s / (1 - mlGeom m s) ≤ mlGeom m S₀ / (1 - mlGeom m S₀) :=
    div_one_sub_mono (mlGeom_anti hm hle) hv1
  calc ‖mlSub m (s : ℂ)‖
      ≤ 2 * (mlGeom m s / (1 - mlGeom m s)) * Real.exp (s * Real.cos (Real.pi / m)) :=
        norm_mlSub_le_geom hm hs0
    _ < 2 * Real.sin (ρ * Real.sin (Real.pi / m))
          * Real.exp (s * Real.cos (Real.pi / m)) := by
        have : mlGeom m s / (1 - mlGeom m s) < Real.sin (ρ * Real.sin (Real.pi / m)) :=
          lt_of_le_of_lt hmono hcrit
        nlinarith [hE]
    _ = 2 * Real.exp (s * Real.cos (Real.pi / m))
          * Real.sin (ρ * Real.sin (Real.pi / m)) := by ring

/-- **No zeros between the discs.**  At distance `ρ ≤ |t|` from `s_j`, within the half-spacing,
the dominant pair is at least `2\sin(ρ\sin(π/m))` on its own scale, and the remainder is
below it. -/
theorem Phi_ne_zero_gap (hm : 3 ≤ m) (j : ℕ) {ρ t S₀ : ℝ} (hρ : 0 < ρ) (hS₀ : 0 < S₀)
    (hle : S₀ ≤ mlZero m j + t)
    (h1 : ρ ≤ |t|) (h2 : |t| * Real.sin (Real.pi / m) ≤ Real.pi / 2)
    (hcrit : mlGeom m S₀ / (1 - mlGeom m S₀) < Real.sin (ρ * Real.sin (Real.pi / m))) :
    Phi m (((mlZero m j + t : ℝ) : ℂ) ^ m) ≠ 0 := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hpi := Real.pi_pos
  have hspos : 0 < mlZero m j + t := lt_of_lt_of_le hS₀ hle
  set s : ℝ := mlZero m j + t with hs
  have hE : (0 : ℝ) < Real.exp (s * Real.cos (Real.pi / m)) := Real.exp_pos _
  -- the dominant pair at distance `|t|`
  have habs : Real.sin (ρ * Real.sin (Real.pi / m))
      ≤ |Real.sin (t * Real.sin (Real.pi / m))| := by
    rcases le_or_gt 0 t with ht | ht
    · have hρt : ρ ≤ t := by rwa [abs_of_nonneg ht] at h1
      have h2' : t * Real.sin (Real.pi / m) ≤ Real.pi / 2 := by
        rwa [abs_of_nonneg ht] at h2
      have h1' : ρ * Real.sin (Real.pi / m) ≤ t * Real.sin (Real.pi / m) := by
        nlinarith [hσ]
      have hs1 : Real.sin (ρ * Real.sin (Real.pi / m))
          ≤ Real.sin (t * Real.sin (Real.pi / m)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hσ]) h2' h1'
      have hs2 : 0 ≤ Real.sin (t * Real.sin (Real.pi / m)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hσ]) (by linarith)
      rw [abs_of_nonneg hs2]
      exact hs1
    · have hρt : ρ ≤ -t := by rwa [abs_of_neg ht] at h1
      have h2' : (-t) * Real.sin (Real.pi / m) ≤ Real.pi / 2 := by
        rwa [abs_of_neg ht] at h2
      have h1' : ρ * Real.sin (Real.pi / m) ≤ (-t) * Real.sin (Real.pi / m) := by
        nlinarith [hσ]
      have hs1 : Real.sin (ρ * Real.sin (Real.pi / m))
          ≤ Real.sin ((-t) * Real.sin (Real.pi / m)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hσ]) h2' h1'
      have hflip : Real.sin ((-t) * Real.sin (Real.pi / m))
          = -Real.sin (t * Real.sin (Real.pi / m)) := by
        rw [show (-t) * Real.sin (Real.pi / m) = -(t * Real.sin (Real.pi / m)) by ring,
          Real.sin_neg]
      rw [hflip] at hs1
      exact le_trans hs1 (neg_le_abs _)
  have hRlt := mlSub_lt_mlDom_geom hm hS₀ hle hcrit
  have hre : |(mlSub m (s : ℂ)).re| ≤ ‖mlSub m (s : ℂ)‖ := Complex.abs_re_le_norm _
  have hval := sign_mlSumReal hm j t
  rw [← hs] at hval
  have hne : mlSumReal m s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hval
    have heq : (-1 : ℝ) ^ j * (mlSub m (s : ℂ)).re
        = 2 * Real.exp (s * Real.cos (Real.pi / m))
            * Real.sin (t * Real.sin (Real.pi / m)) := by linarith [hval]
    have hpm : |(-1 : ℝ) ^ j * (mlSub m (s : ℂ)).re| = |(mlSub m (s : ℂ)).re| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hbig : 2 * Real.exp (s * Real.cos (Real.pi / m))
        * Real.sin (ρ * Real.sin (Real.pi / m)) ≤ |(mlSub m (s : ℂ)).re| := by
      rw [← hpm, heq, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
        abs_of_pos hE]
      nlinarith [hE, habs]
    linarith [hre, hRlt, hbig]
  intro hPhi
  have hsne : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
  have := (Phi_eq_zero_iff_mlSum (by omega) hsne).mp hPhi
  exact hne ((mlSum_eq_zero_iff (by omega) s).mp this)

/-- **A real zero in each disc.**  The dominant pair changes sign across `s_j` and the remainder
is below it at both endpoints, so the intermediate value theorem produces a real zero. -/
theorem exists_real_zero_disc (hm : 3 ≤ m) (j : ℕ) {ρ S₀ : ℝ} (hρ : 0 < ρ) (hS₀ : 0 < S₀)
    (hρ' : ρ * Real.sin (Real.pi / m) ≤ Real.pi / 2)
    (hle : S₀ ≤ mlZero m j - ρ)
    (hcrit : mlGeom m S₀ / (1 - mlGeom m S₀) < Real.sin (ρ * Real.sin (Real.pi / m))) :
    ∃ s : ℝ, mlZero m j - ρ < s ∧ s < mlZero m j + ρ ∧ Phi m (((s : ℝ) : ℂ) ^ m) = 0 := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin (ρ * Real.sin (Real.pi / m)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  set a : ℝ := mlZero m j - ρ with ha
  set b : ℝ := mlZero m j + ρ with hb
  have ha0 : 0 < a := lt_of_lt_of_le hS₀ hle
  have hab : a < b := by simp only [ha, hb]; linarith
  have hRa := mlSub_lt_mlDom_geom hm hS₀ hle hcrit
  have hRb := mlSub_lt_mlDom_geom hm hS₀ (le_trans hle hab.le) hcrit
  have hrea : |(mlSub m (a : ℂ)).re| ≤ ‖mlSub m (a : ℂ)‖ := Complex.abs_re_le_norm _
  have hreb : |(mlSub m (b : ℂ)).re| ≤ ‖mlSub m (b : ℂ)‖ := Complex.abs_re_le_norm _
  set g : ℝ → ℝ := fun s => (-1 : ℝ) ^ j * mlSumReal m s with hg
  have hga : 0 < g a := by
    have hval := sign_mlSumReal hm j (-ρ)
    have hcast : mlZero m j + -ρ = a := by simp only [ha]; ring
    rw [hcast] at hval
    have hodd : Real.sin (-ρ * Real.sin (Real.pi / m))
        = -Real.sin (ρ * Real.sin (Real.pi / m)) := by
      rw [show -ρ * Real.sin (Real.pi / m) = -(ρ * Real.sin (Real.pi / m)) by ring, Real.sin_neg]
    rw [hodd] at hval
    have hpm : |(-1 : ℝ) ^ j * (mlSub m (a : ℂ)).re| = |(mlSub m (a : ℂ)).re| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hb1 : (-1 : ℝ) ^ j * (mlSub m (a : ℂ)).re ≥ -‖mlSub m (a : ℂ)‖ := by
      have := abs_le.mp (hpm ▸ hrea)
      linarith [this.1]
    simp only [hg, hval]
    linarith
  have hgb : g b < 0 := by
    have hval := sign_mlSumReal hm j ρ
    have hcast : mlZero m j + ρ = b := hb.symm
    rw [hcast] at hval
    have hpm : |(-1 : ℝ) ^ j * (mlSub m (b : ℂ)).re| = |(mlSub m (b : ℂ)).re| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hb1 : (-1 : ℝ) ^ j * (mlSub m (b : ℂ)).re ≤ ‖mlSub m (b : ℂ)‖ := by
      have := abs_le.mp (hpm ▸ hreb)
      linarith [this.2]
    simp only [hg, hval]
    linarith
  have hcont : ContinuousOn g (Set.Icc a b) :=
    (continuous_const.mul (continuous_mlSumReal m)).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (g b) (g a) := ⟨hgb.le, hga.le⟩
  obtain ⟨s, hsmem, hs0⟩ := intermediate_value_Icc' hab.le hcont hmem
  have hsa : a < s := lt_of_le_of_ne hsmem.1 (by rintro rfl; exact absurd hs0 hga.ne')
  have hsb : s < b := lt_of_le_of_ne hsmem.2 (by rintro rfl; exact absurd hs0 hgb.ne)
  refine ⟨s, hsa, hsb, ?_⟩
  have hspos : 0 < s := lt_trans ha0 hsa
  have hzero : mlSum m (s : ℂ) = 0 := by
    rw [mlSum_eq_zero_iff (by omega)]
    have hpow : (-1 : ℝ) ^ j ≠ 0 := by positivity
    exact (mul_eq_zero.mp hs0).resolve_left hpow
  exact Phi_eq_zero_of_mlSum_eq_zero (by omega) hspos hzero

/-! ### The zeros in the `s` coordinate -/

namespace MLSpectrumData

/-- `w_j^{1/m}` raised to the `m`-th power is `w_j`. -/
theorem rpow_w_pow (D : MLSpectrumData m) (j : ℕ) :
    (((D.w j ^ ((m : ℝ))⁻¹ : ℝ)) : ℂ) ^ m = ((D.w j : ℝ) : ℂ) := by
  have hm0 : m ≠ 0 := by have := D.two_le; omega
  have : (D.w j ^ ((m : ℝ))⁻¹) ^ m = D.w j := Real.rpow_inv_natCast_pow (D.pos j).le hm0
  rw [← Complex.ofReal_pow, this]

/-- Each `w_j^{1/m}` is a zero of `Φ_m(z^m)`. -/
theorem Phi_rpow_w (D : MLSpectrumData m) (j : ℕ) :
    Phi m ((((D.w j ^ ((m : ℝ))⁻¹ : ℝ)) : ℂ) ^ m) = 0 := by
  rw [rpow_w_pow]; exact D.Phi_eq_zero j

/-- `w ↦ w^{1/m}` is strictly increasing on the zeros. -/
theorem rpow_w_strictMono (D : MLSpectrumData m) : StrictMono fun j => D.w j ^ ((m : ℝ))⁻¹ := by
  intro i j hij
  have hm0 : (0 : ℝ) < m := by have := D.two_le; positivity
  exact Real.rpow_lt_rpow (D.pos i).le (D.mono hij) (by positivity)

/-- Every positive real zero of `Φ_m(z^m)` is one of the `w_j^{1/m}`. -/
theorem exists_index_of_zero (D : MLSpectrumData m) {s : ℝ} (hs : 0 < s)
    (h : Phi m (((s : ℝ) : ℂ) ^ m) = 0) : ∃ i, s = D.w i ^ ((m : ℝ))⁻¹ := by
  have hm0 : m ≠ 0 := by have := D.two_le; omega
  have hmR : (0 : ℝ) < m := by have := D.two_le; positivity
  have hcast : (((s : ℝ) : ℂ)) ^ m = ((s ^ m : ℝ) : ℂ) := by rw [Complex.ofReal_pow]
  rw [hcast] at h
  obtain ⟨i, hi⟩ := D.exhaust _ h
  refine ⟨i, ?_⟩
  have hreal : s ^ m = D.w i := by exact_mod_cast hi
  rw [← hreal, Real.pow_rpow_inv_natCast hs.le hm0]

end MLSpectrumData

/-! ### The induction -/

theorem mlZero_succ (m j : ℕ) :
    mlZero m (j + 1) = mlZero m j + Real.pi / Real.sin (Real.pi / m) := by
  rw [mlZero, mlZero]
  push_cast
  ring

namespace MLSpectrumData

/-- **One step of the interleaving.**  If `w_{k-1}` sits in the disc about `s_k`, then `w_k` sits
in the disc about `s_{k+1}`: it is past `w_{k-1}`, it is not in the disc about `s_k` (which holds
only one zero), it is not in a gap, and it cannot reach the disc about `s_{k+2}` without leaving
the disc about `s_{k+1}` holding a zero below `w_{k-1}`. -/
theorem align_step (D : MLSpectrumData m) (hm : 3 ≤ m) {ρ S₀ : ℝ}
    (hρ : 0 < ρ) (hS₀ : 0 < S₀)
    (hsp : 2 * ρ < Real.pi / Real.sin (Real.pi / m))
    (hρ' : ρ * Real.sin (Real.pi / m) ≤ Real.pi / 2)
    (hcritgap : mlGeom m S₀ / (1 - mlGeom m S₀) < Real.sin (ρ * Real.sin (Real.pi / m)))
    {k : ℕ} (hk : 1 ≤ k) (hS : S₀ ≤ mlZero m k + ρ)
    (huniq : ∃! z : ℂ, z ∈ ball ((mlZero m k : ℝ) : ℂ) ρ ∧ Phi m (z ^ m) = 0)
    (hprev : |D.w (k - 1) ^ ((m : ℝ))⁻¹ - mlZero m k| < ρ) :
    |D.w k ^ ((m : ℝ))⁻¹ - mlZero m (k + 1)| < ρ := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  set K : ℝ := Real.pi / Real.sin (Real.pi / m) with hK
  have hsucc : mlZero m (k + 1) = mlZero m k + K := mlZero_succ m k
  set x : ℕ → ℝ := fun i => D.w i ^ ((m : ℝ))⁻¹ with hx
  have hmono : StrictMono x := D.rpow_w_strictMono
  have hzero : ∀ i, Phi m (((x i : ℝ) : ℂ) ^ m) = 0 := fun i => D.Phi_rpow_w i
  have hpos : ∀ i, 0 < x i := fun i => Real.rpow_pos_of_pos (D.pos i) _
  have hprev' := abs_lt.mp hprev
  have hlt : x (k - 1) < x k := hmono (by omega)
  -- `x k` is not in the disc about `s_k`
  have hnotin : ¬ |x k - mlZero m k| < ρ := by
    intro hin
    have hmem : ∀ i, |x i - mlZero m k| < ρ → ((x i : ℝ) : ℂ) ∈ ball ((mlZero m k : ℝ) : ℂ) ρ := by
      intro i hi
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hi
    obtain ⟨z, _, hu⟩ := huniq
    have e1 := hu _ ⟨hmem (k - 1) hprev, hzero (k - 1)⟩
    have e2 := hu _ ⟨hmem k hin, hzero k⟩
    have : ((x (k - 1) : ℝ) : ℂ) = ((x k : ℝ) : ℂ) := by rw [e1, e2]
    exact absurd (Complex.ofReal_injective this) hlt.ne
  have hge : mlZero m k + ρ ≤ x k := by
    rcases le_or_gt (mlZero m k + ρ) (x k) with h | h
    · exact h
    · exact absurd (abs_lt.mpr ⟨by linarith [hprev'.1], by linarith⟩) hnotin
  -- no zero sits in a gap
  have hgap : ∀ j : ℕ, ∀ t : ℝ, ρ ≤ |t| → |t| * Real.sin (Real.pi / m)
      ≤ Real.pi / 2 → S₀ ≤ mlZero m j + t → Phi m (((mlZero m j + t : ℝ) : ℂ) ^ m) ≠ 0 :=
    fun j t h1 h2 hle => Phi_ne_zero_gap hm j hρ hS₀ hle h1 h2 hcritgap
  have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
  have hSk1 : S₀ ≤ mlZero m (k + 1) - ρ := by rw [hsucc]; linarith [hsp]
  -- the lower bound
  have hlow : mlZero m (k + 1) - ρ < x k := by
    by_contra hcon
    push Not at hcon
    have ht : ρ ≤ x k - mlZero m k := by linarith
    have hKhalf : K * Real.sin (Real.pi / m) = Real.pi := by
      rw [hK]; field_simp
    rcases le_or_gt (x k - mlZero m k) (K / 2) with hcase | hcase
    · refine hgap k (x k - mlZero m k) (by rwa [abs_of_nonneg (by linarith)]) ?_ (by linarith)
        (by rw [show mlZero m k + (x k - mlZero m k) = x k by ring]; exact hzero k)
      rw [abs_of_nonneg (by linarith)]
      nlinarith [hKhalf, hσ]
    · have ht' : x k - mlZero m (k + 1) ≤ -ρ := by linarith
      have ht'' : -(K / 2) ≤ x k - mlZero m (k + 1) := by rw [hsucc]; linarith
      refine hgap (k + 1) (x k - mlZero m (k + 1))
        (by rw [abs_of_nonpos (by linarith)]; linarith) ?_ (by linarith [hcon])
        (by rw [show mlZero m (k + 1) + (x k - mlZero m (k + 1)) = x k by ring]; exact hzero k)
      rw [abs_of_nonpos (by linarith)]
      nlinarith [hKhalf, hσ]
  -- the upper bound
  have hup : x k < mlZero m (k + 1) + ρ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs1, hs2, hs3⟩ :=
      exists_real_zero_disc hm (k + 1) hρ hS₀ hρ' hSk1 hcritgap
    obtain ⟨i, rfl⟩ := D.exists_index_of_zero (by linarith [hS₀, hSk1]) hs3
    have hik : x i < x k := lt_of_lt_of_le hs2 hcon
    have hi : i ≤ k - 1 := by
      have : i < k := by
        by_contra hcc
        push Not at hcc
        exact absurd hik (not_lt.mpr (hmono.monotone hcc))
      omega
    have : x i ≤ x (k - 1) := hmono.monotone hi
    have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
    rw [hsucc] at hs1
    linarith [hprev'.2]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end MLSpectrumData

theorem mlZero_mono (hm : 2 ≤ m) : Monotone (mlZero m) := by
  intro i j hij
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos hm
  have hK : (0 : ℝ) < Real.pi / Real.sin (Real.pi / m) := by positivity
  have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  rw [mlZero, mlZero]
  nlinarith [hK, hcast]

namespace MLSpectrumData

/-- **The interleaving, propagated upward.**  From one disc onward, each `w_j` sits in the disc
about `s_{j+1}`: this is the index alignment of `thm:ML-spectrum`.

The two criteria are taken at the two points the proof uses them: the gap bound just above the
disc about `s_{k₀}`, where `w_{k₀}` is first known to lie, and the Rouché bound just below the
disc about `s_{k₀+1}`, the first disc the count does not already settle. -/
theorem align_from (D : MLSpectrumData m) (hm : 3 ≤ m) {ρ : ℝ} {k₀ : ℕ}
    (hρ : 0 < ρ)
    (hρ1 : ρ < Real.pi / Real.sin (Real.pi / m))
    (hρ2 : 2 * ρ * Real.sin (Real.pi / m) < 1)
    (hρ' : ρ * Real.sin (Real.pi / m) ≤ Real.pi / 2)
    (hsp : 2 * ρ < Real.pi / Real.sin (Real.pi / m))
    (hside : ρ ≤ (mlZero m (k₀ + 1) - ρ) * Real.sin (Real.pi / m))
    (hcritgap : mlGeom m (mlZero m k₀ + ρ) / (1 - mlGeom m (mlZero m k₀ + ρ))
        < Real.sin (ρ * Real.sin (Real.pi / m)))
    (hcritcirc : 2 * Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
        * (mlGeom m (mlZero m (k₀ + 1) - ρ) / (1 - mlGeom m (mlZero m (k₀ + 1) - ρ)))
        < 2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m)))
    (hbase : |D.w k₀ ^ ((m : ℝ))⁻¹ - mlZero m (k₀ + 1)| < ρ) :
    ∀ j, k₀ ≤ j → |D.w j ^ ((m : ℝ))⁻¹ - mlZero m (j + 1)| < ρ := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  set Sg : ℝ := mlZero m k₀ + ρ with hSgdef
  set Sc : ℝ := mlZero m (k₀ + 1) - ρ with hScdef
  have hSgpos : 0 < Sg := by rw [hSgdef]; linarith [mlZero_pos hm k₀]
  have hgc : Sg ≤ Sc := by
    rw [hSgdef, hScdef, mlZero_succ m k₀]; linarith
  -- both reference points move right with `k`, and `mlGeom` decreases
  have hmono : ∀ k : ℕ, k₀ + 1 ≤ k → Sc ≤ mlZero m k - ρ := by
    intro k hk
    have := mlZero_mono (m := m) (by omega) hk
    rw [hScdef]; linarith
  have hSgk : ∀ k : ℕ, k₀ ≤ k → Sg ≤ mlZero m k + ρ := by
    intro k hk
    have := mlZero_mono (m := m) (by omega) hk
    rw [hSgdef]; linarith
  have hScpos : 0 < Sc := lt_of_lt_of_le hSgpos hgc
  have hratio : ∀ k : ℕ, k₀ + 1 ≤ k →
      mlGeom m (mlZero m k - ρ) / (1 - mlGeom m (mlZero m k - ρ))
        ≤ mlGeom m Sc / (1 - mlGeom m Sc) := by
    intro k hk
    exact div_one_sub_mono (mlGeom_anti hm (hmono k hk)) (mlGeom_lt_one hm hScpos)
  have huniqAll : ∀ k : ℕ, k₀ + 1 ≤ k →
      ∃! z : ℂ, z ∈ ball ((mlZero m k : ℝ) : ℂ) ρ ∧ Phi m (z ^ m) = 0 := by
    intro k hk
    have hSk := hmono k hk
    have hSρ : 0 < mlZero m k - ρ := lt_of_lt_of_le hScpos hSk
    have hle : ρ ≤ mlZero m k := by linarith
    have hsidek : ρ ≤ (mlZero m k - ρ) * Real.sin (Real.pi / m) := by
      rw [hScdef] at hside hSk
      nlinarith [hσ, hSk]
    have hcirck : 2 * Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
        * (mlGeom m (mlZero m k - ρ) / (1 - mlGeom m (mlZero m k - ρ)))
        < 2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m)) := by
      have hE : (0 : ℝ) < 2 * Real.exp (2 * ρ * Real.sin (2 * Real.pi / m)) := by positivity
      have hr := hratio k hk
      nlinarith [hE, hr, hcritcirc]
    exact existsUnique_Phi_zero_disc_geom hm k hρ hρ1 hρ2 hSρ hsidek hcirck
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
      have hprev : |D.w ((n + 1) - 1) ^ ((m : ℝ))⁻¹ - mlZero m (n + 1)| < ρ := by
        rw [show n + 1 - 1 = n from rfl]; exact ih
      exact D.align_step hm hρ hSgpos hsp hρ' hcritgap (by omega)
        (hSgk (n + 1) (by omega)) (huniqAll (n + 1) (by omega)) hprev

/-- **The base of the induction.**  `DiscPlacement` puts `w_{k₀-1}` below the disc about
`s_{k₀+1}` and `w_{k₀}` above the disc about `s_{k₀}`; the gap lemma and the existence of a zero
in the disc about `s_{k₀+1}` pin `w_{k₀}` inside it. -/
theorem align_base (D : MLSpectrumData m) (hm : 3 ≤ m) {ρ S₀ : ℝ}
    (hρ : 0 < ρ) (hS₀ : 0 < S₀) (hsp : 2 * ρ < Real.pi / Real.sin (Real.pi / m))
    (hρ' : ρ * Real.sin (Real.pi / m) ≤ Real.pi / 2)
    (hcritgap : mlGeom m S₀ / (1 - mlGeom m S₀) < Real.sin (ρ * Real.sin (Real.pi / m)))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hS : S₀ ≤ mlZero m k₀ + ρ)
    (hlowprev : mlZero m k₀ + ρ < D.w k₀ ^ ((m : ℝ))⁻¹)
    (hupprev : D.w (k₀ - 1) ^ ((m : ℝ))⁻¹ < mlZero m (k₀ + 1) - ρ) :
    |D.w k₀ ^ ((m : ℝ))⁻¹ - mlZero m (k₀ + 1)| < ρ := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  set K : ℝ := Real.pi / Real.sin (Real.pi / m) with hK
  have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
  have hsucc : mlZero m (k₀ + 1) = mlZero m k₀ + K := mlZero_succ m k₀
  set x : ℕ → ℝ := fun i => D.w i ^ ((m : ℝ))⁻¹ with hx
  have hmono : StrictMono x := D.rpow_w_strictMono
  have hzero : ∀ i, Phi m (((x i : ℝ) : ℂ) ^ m) = 0 := fun i => D.Phi_rpow_w i
  have hgap : ∀ j : ℕ, ∀ t : ℝ, ρ ≤ |t| → |t| * Real.sin (Real.pi / m) ≤ Real.pi / 2 →
      S₀ ≤ mlZero m j + t → Phi m (((mlZero m j + t : ℝ) : ℂ) ^ m) ≠ 0 :=
    fun j t h1 h2 hle => Phi_ne_zero_gap hm j hρ hS₀ hle h1 h2 hcritgap
  have hSk1 : S₀ ≤ mlZero m (k₀ + 1) - ρ := by rw [hsucc]; linarith [hsp]
  have hKhalf : K * Real.sin (Real.pi / m) = Real.pi := by rw [hK]; field_simp
  have hz1 : Phi m (((mlZero m k₀ + (x k₀ - mlZero m k₀) : ℝ) : ℂ) ^ m) = 0 := by
    rw [show mlZero m k₀ + (x k₀ - mlZero m k₀) = x k₀ by ring]; exact hzero k₀
  have hz2 : Phi m (((mlZero m (k₀ + 1) + (x k₀ - mlZero m (k₀ + 1)) : ℝ) : ℂ) ^ m) = 0 := by
    rw [show mlZero m (k₀ + 1) + (x k₀ - mlZero m (k₀ + 1)) = x k₀ by ring]; exact hzero k₀
  have hlow : mlZero m (k₀ + 1) - ρ < x k₀ := by
    by_contra hcon
    push Not at hcon
    have ht : ρ ≤ x k₀ - mlZero m k₀ := by linarith
    rcases le_or_gt (x k₀ - mlZero m k₀) (K / 2) with hcase | hcase
    · refine hgap k₀ (x k₀ - mlZero m k₀) (by rwa [abs_of_nonneg (by linarith)]) ?_
        (by linarith) hz1
      rw [abs_of_nonneg (by linarith)]
      nlinarith [hKhalf, hσ]
    · refine hgap (k₀ + 1) (x k₀ - mlZero m (k₀ + 1))
        (by rw [abs_of_nonpos (by linarith)]; linarith) ?_ (by linarith) hz2
      rw [abs_of_nonpos (by linarith), hsucc]
      nlinarith [hKhalf, hσ]
  have hup : x k₀ < mlZero m (k₀ + 1) + ρ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs1, hs2, hs3⟩ :=
      exists_real_zero_disc hm (k₀ + 1) hρ hS₀ hρ' hSk1 hcritgap
    obtain ⟨i, rfl⟩ := D.exists_index_of_zero (by linarith [hS₀, hSk1]) hs3
    have hik : x i < x k₀ := lt_of_lt_of_le hs2 hcon
    have hi : i ≤ k₀ - 1 := by
      have hlt : i < k₀ := by
        by_contra hcc
        push Not at hcc
        exact absurd hik (not_lt.mpr (hmono.monotone hcc))
      omega
    have := hmono.monotone hi
    linarith [hupprev]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **The index alignment of `thm:ML-spectrum`.**  From `k₀` on, the `j`-th zero of `Φ_m` sits in
the Rouché disc of radius `ρ` about the `(j+1)`-st two-term zero.

The two regimes meet at `k₀`: below it the Hadamard gap in the Taylor coefficients counts the
zeros (`InteriorCount`, read against the discs by `DiscPlacement`), and from it upward the summed
subdominant bound makes the Rouché comparison effective. -/
theorem align_of (D : MLSpectrumData m) (hm : 10 ≤ m) {ρ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hmk : 5 * (k₀ + 1) ≤ m) (hρ : 0 < ρ)
    (hρc : 2 * ρ * Real.sin (Real.pi / m) ≤ 1 / 4)
    (hside : ρ ≤ (mlZero m (k₀ + 1) - ρ) * Real.sin (Real.pi / m))
    (hcritgap : mlGeom m (mlZero m k₀ + ρ) / (1 - mlGeom m (mlZero m k₀ + ρ))
        < Real.sin (ρ * Real.sin (Real.pi / m)))
    (hcritcirc : 2 * Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
        * (mlGeom m (mlZero m (k₀ + 1) - ρ) / (1 - mlGeom m (mlZero m (k₀ + 1) - ρ)))
        < 2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m))) :
    ∀ j, k₀ ≤ j → |D.w j ^ ((m : ℝ))⁻¹ - mlZero m (j + 1)| < ρ := by
  have hm3 : 3 ≤ m := by omega
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hpi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hρ2 : 2 * ρ * Real.sin (Real.pi / m) < 1 := by linarith
  have hρ' : ρ * Real.sin (Real.pi / m) ≤ Real.pi / 2 := by linarith
  have hsp : 2 * ρ < Real.pi / Real.sin (Real.pi / m) := by
    rw [lt_div_iff₀ hσ]; linarith
  have hρ1 : ρ < Real.pi / Real.sin (Real.pi / m) := by linarith
  have hSgpos : 0 < mlZero m k₀ + ρ := by linarith [mlZero_pos hm3 k₀]
  have hbase : |D.w k₀ ^ ((m : ℝ))⁻¹ - mlZero m (k₀ + 1)| < ρ :=
    D.align_base hm3 hρ hSgpos hsp hρ' hcritgap hk₀ le_rfl
      (D.mlZero_lt_rpow_w hm hk₀ hmk hρ.le hρc) (D.rpow_w_lt_mlZero hm hk₀ hmk hρc)
  exact D.align_from hm3 hρ hρ1 hρ2 hρ' hsp hside hcritgap hcritcirc hbase

/-- The same, in the `Filter.Eventually` form the `MLSpectrumData.align` field carries. -/
theorem align_eventually (D : MLSpectrumData m) (hm : 10 ≤ m) {ρ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hmk : 5 * (k₀ + 1) ≤ m) (hρ : 0 < ρ)
    (hρc : 2 * ρ * Real.sin (Real.pi / m) ≤ 1 / 4)
    (hside : ρ ≤ (mlZero m (k₀ + 1) - ρ) * Real.sin (Real.pi / m))
    (hcritgap : mlGeom m (mlZero m k₀ + ρ) / (1 - mlGeom m (mlZero m k₀ + ρ))
        < Real.sin (ρ * Real.sin (Real.pi / m)))
    (hcritcirc : 2 * Real.exp (2 * ρ * Real.sin (2 * Real.pi / m))
        * (mlGeom m (mlZero m (k₀ + 1) - ρ) / (1 - mlGeom m (mlZero m (k₀ + 1) - ρ)))
        < 2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m))) :
    ∀ᶠ j : ℕ in atTop, |D.w j ^ ((m : ℝ))⁻¹ - mlZero m (j + 1)| < ρ :=
  eventually_atTop.mpr ⟨k₀, D.align_of hm hk₀ hmk hρ hρc hside hcritgap hcritcirc⟩

end MLSpectrumData

end NewtonBoundary
