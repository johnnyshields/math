/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MittagLefflerAsymptotic

/-!
# The dominant pair between the Rouché discs

Formalizes the missing quantitative input of `thm:ML-spectrum`'s index alignment, the field
`MLSpectrum.MLSpectrumData.align` that the paper takes from Popov--Sedletskii.

`MittagLefflerAsymptotic` proves the Rouché comparison `‖R‖ < ‖T‖` **on a circle of radius `ρ`
about `s_j`** under `2ρ\sin(π/m) ≤ 1` — `norm_mlSub_lt_norm_mlDom`, whose lower bound
`norm_mlDom_ge` is the *linear* estimate `|1 - e^v| ≥ |v|(1-|v|)`, valid only for `|v| ≤ 1`.
That restriction is what confines the comparison to a small disc and leaves the region
*between* consecutive discs untouched — and it is an artifact of the estimate, not of the
geometry: the dominant pair is already known to be zero-free on the whole disc of radius
`π/\sin(π/m)`, the full spacing, by `mlDom_ne_zero_of_ne`.

What is missing is a lower bound valid out to the spacing.  It is supplied here.  `1 - e^v`
vanishes exactly on `2πi\Z`, so on a closed annulus `a ≤ ‖v‖ ≤ b` with `b < 2π` it is
continuous and zero-free, hence bounded below — `exists_pos_norm_one_sub_exp`.  Transporting
that through `mlDom_factored` gives `norm_mlDom_ge_of_annulus`, the dominant pair bounded below
on `a ≤ ‖w‖ ≤ b` for any `b < π/\sin(π/m)`, with the same exponential prefactor the small-disc
estimate carries.

**What this closes and what it does not.**  With this bound the Rouché comparison extends from
the small disc to the whole punctured spacing, and the analytic half of the enumeration is then a
theorem rather than a remark: `exists_threshold_Phi_ne_zero` says that past a threshold `Φ_m` has
**no zeros on the positive real axis outside the discs**.  The comparison is between two bounds
carrying the same exponential scale — `c` from the annulus below, `(m-2)e^{-ϰ_ms}` from
`norm_mlSub_le` above — so the gap `ϰ_m > 0` is what decides it, and the threshold is where
`(m-2)e^{-ϰ_ms}` falls under `c`.

What `align` needs in addition is the *indexing* — that the number of zeros below the threshold
equals the number of discs below it, so that the increasing enumeration `w_j` meets `s_j` with
**no shift** (at the offset `MLZeroTwo` fixed: `w_j` against `s_{j+1}`).  That is a finite count
depending on `m`, and it is the part of Popov--Sedletskii's enumeration that no estimate here
replaces — every bound in this file is asymptotic, and the count is over the initial segment
where they do not yet apply.  The constant here is obtained by compactness and is therefore not
effective; an effective version would need `|1 - e^v| ≥ c|v|` on the annulus, which is available
but not needed for a non-vanishing statement.

Sorry-free.
-/

open Complex Metric Filter

open scoped Real Topology

namespace NewtonBoundary

variable {m : ℕ}

/-- **`1 - e^v` is bounded below on a closed annulus inside `‖v‖ < 2π`.**  Its zeros are exactly
`2πi\Z`, so the punctured disc of radius `2π` carries none, and a continuous zero-free function
on a compact set has a positive minimum. -/
theorem exists_pos_norm_one_sub_exp {a b : ℝ} (ha : 0 < a) (hb : b < 2 * Real.pi) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ℂ, a ≤ ‖v‖ → ‖v‖ ≤ b → c ≤ ‖1 - Complex.exp v‖ := by
  set K : Set ℂ := {v | a ≤ ‖v‖ ∧ ‖v‖ ≤ b} with hK
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact fun v hv => by rw [mem_closedBall, dist_zero_right]; exact hv.2
  have hpos : ∀ v ∈ K, 1 - Complex.exp v ≠ 0 := by
    intro v hv hzero
    obtain ⟨hv1, hv2⟩ : a ≤ ‖v‖ ∧ ‖v‖ ≤ b := hv
    have hone : Complex.exp v = 1 := (sub_eq_zero.mp hzero).symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hone
    have hvn : ‖v‖ = 2 * Real.pi * |(n : ℝ)| := by
      rw [hn]
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      ring
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [hvn] at hv1
      simp only [Int.cast_zero, abs_zero, mul_zero] at hv1
      linarith
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (by exact_mod_cast hn0)
      have hge : 2 * Real.pi ≤ ‖v‖ := by
        rw [hvn]
        nlinarith [Real.pi_pos]
      linarith
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, one_pos, fun v h1 h2 => absurd (show v ∈ K from ⟨h1, h2⟩) (by rw [hKe]; simp)⟩
  obtain ⟨v₀, hv₀, hmin⟩ :=
    hKc.exists_isMinOn hKne ((continuous_const.sub Complex.continuous_exp).norm.continuousOn)
  exact ⟨‖1 - Complex.exp v₀‖, norm_pos_iff.mpr (hpos v₀ hv₀),
    fun v h1 h2 => hmin (show v ∈ K from ⟨h1, h2⟩)⟩

/-- **The dominant pair, bounded below out to the full spacing.**  For any annulus
`a ≤ ‖w‖ ≤ b` with `b` below the spacing `π/\sin(π/m)`, the dominant pair of `eq:ML-two-term`
is at least a positive constant times the exponential factor — the estimate the small-disc
bound `norm_mlDom_ge` gives only for `2ρ\sin(π/m) ≤ 1`. -/
theorem norm_mlDom_ge_of_annulus (hm : 3 ≤ m) {a b : ℝ} (ha : 0 < a)
    (hb : b < Real.pi / Real.sin (Real.pi / m)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ) (w : ℂ), a ≤ ‖w‖ → ‖w‖ ≤ b →
      c * Real.exp ((mlZero m j + w.re) * Real.cos (Real.pi / m)
          - w.im * Real.sin (Real.pi / m))
        ≤ ‖mlDom m (((mlZero m j : ℝ) : ℂ) + w)‖ := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  obtain ⟨c, hc, hbound⟩ := exists_pos_norm_one_sub_exp
    (a := 2 * Real.sin (Real.pi / m) * a) (b := 2 * Real.sin (Real.pi / m) * b)
    (by positivity)
    (by
      rw [lt_div_iff₀ hσ] at hb
      nlinarith [hb])
  refine ⟨c, hc, fun j w h1 h2 => ?_⟩
  have hvn : ‖((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I * w‖
      = 2 * Real.sin (Real.pi / m) * ‖w‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sin (Real.pi / m))]
  have hlow : c ≤ ‖1 - Complex.exp (((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ)
      * Complex.I * w)‖ := by
    refine hbound _ ?_ ?_
    · rw [hvn]; nlinarith [hσ]
    · rw [hvn]; nlinarith [hσ]
  rw [mlDom_factored hm j w, norm_mul, norm_mul, norm_mlRoot, one_mul, Complex.norm_exp]
  have hre : ((((mlZero m j : ℝ) : ℂ) + w) * mlRoot m 0).re
      = (mlZero m j + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m) := by
    rw [mlRoot_zero_eq]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_I_im, Complex.I_re]
    ring
  rw [hre, mul_comm]
  exact mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le

/-! ### No zeros between the discs -/

/-- **The analytic half of the enumeration.**  Past a threshold, `Φ_m` has no zeros on the
positive real axis outside the discs about the two-term zeros: on the annulus `a ≤ |t| ≤ b` about
`s_j`, `norm_mlDom_ge_of_annulus` bounds the dominant pair below by `c` times the exponential
scale, while `norm_mlSub_le` bounds the remainder above by `(m-2)e^{-ϰ_ms}` times the same scale,
and `e^{-ϰ_ms} → 0` decides between them.

This is what the file's bound was for, and it is the half of the alignment an estimate can reach.
The other half is the **indexing** — that the zeros below the threshold number exactly the discs
below it — which is a finite count depending on `m` and is not a consequence of any bound here. -/
theorem exists_threshold_Phi_ne_zero (hm : 3 ≤ m) {a b : ℝ} (ha : 0 < a)
    (hb : b < Real.pi / Real.sin (Real.pi / m)) :
    ∃ T : ℝ, 0 < T ∧ ∀ (j : ℕ) (t : ℝ), a ≤ |t| → |t| ≤ b → T + b ≤ mlZero m j →
      Phi m ((((mlZero m j + t : ℝ)) : ℂ) ^ m) ≠ 0 := by
  obtain ⟨c, hc, hdom⟩ := norm_mlDom_ge_of_annulus hm ha hb
  have hgap : 0 < mlGap m := mlGap_pos hm
  have hexp : Tendsto (fun s : ℝ => ((m : ℝ) - 2) * Real.exp (-(mlGap m) * s)) atTop (𝓝 0) := by
    have hk : Tendsto (fun s : ℝ => mlGap m * s) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hgap tendsto_id
    have h0 : Tendsto (fun s : ℝ => Real.exp (-(mlGap m * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hk
    simpa [neg_mul] using h0.const_mul ((m : ℝ) - 2)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hexp.eventually_lt_const hc)
  refine ⟨max T₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun j t h1 h2 hj => ?_⟩
  set s : ℝ := mlZero m j + t with hs
  have hspos : 0 < s := by
    have : |t| ≤ b := h2
    have habs := abs_le.mp this
    have : max T₀ 1 + b ≤ mlZero m j := hj
    have h1le : (1 : ℝ) ≤ max T₀ 1 := le_max_right _ _
    rw [hs]; linarith [habs.1]
  have hsT : T₀ ≤ s := by
    have habs := abs_le.mp h2
    have h0le : T₀ ≤ max T₀ 1 := le_max_left _ _
    rw [hs]; linarith [habs.1]
  -- the dominant pair, bounded below on the annulus
  have hlow := hdom j ((t : ℝ) : ℂ) (by simpa using h1) (by simpa using h2)
  rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  have hcast : (((mlZero m j : ℝ) : ℂ) + ((t : ℝ) : ℂ)) = ((s : ℝ) : ℂ) := by
    rw [hs]; push_cast; ring
  rw [hcast] at hlow
  -- the remainder, bounded above
  have hup := norm_mlSub_le hm hspos.le
  -- and the comparison
  have hstrict : ‖mlSub m ((s : ℝ) : ℂ)‖ < ‖mlDom m ((s : ℝ) : ℂ)‖ := by
    refine lt_of_le_of_lt hup (lt_of_lt_of_le ?_ hlow)
    have hpos : 0 < Real.exp (s * Real.cos (Real.pi / m)) := Real.exp_pos _
    have hlt := hT₀ s hsT
    calc ((m : ℝ) - 2) * (Real.exp (s * Real.cos (Real.pi / m))
            * Real.exp (-(mlGap m) * s))
        = (((m : ℝ) - 2) * Real.exp (-(mlGap m) * s))
            * Real.exp (s * Real.cos (Real.pi / m)) := by ring
      _ < c * Real.exp (s * Real.cos (Real.pi / m)) := by
          exact mul_lt_mul_of_pos_right hlt hpos
  have hsum : mlSum m ((s : ℝ) : ℂ) ≠ 0 := by
    rw [mlSum_split (by omega) ((s : ℝ) : ℂ)]
    intro h0
    have : mlDom m ((s : ℝ) : ℂ) = -mlSub m ((s : ℝ) : ℂ) := by linear_combination h0
    rw [this, norm_neg] at hstrict
    exact lt_irrefl _ hstrict
  -- transfer to `Φ_m` through `eq:root-unity-ML`
  intro hPhi
  refine hsum ?_
  have hsne : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
  have hru := Phi_root_unity (by omega : 2 ≤ m) hsne
  rw [hPhi] at hru
  have hfac : (-((Nat.factorial (m - 1) : ℂ) / m) * ((s : ℝ) : ℂ) ^ (1 - (m : ℤ))) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ?_ ?_)) (zpow_ne_zero _ hsne)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hru.symm).resolve_left hfac

end NewtonBoundary
