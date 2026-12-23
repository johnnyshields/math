/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MittagLefflerGap
import NewtonBoundary.ProductGrowth

/-!
# The growth of the zeros, without the index alignment

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, `thm:ML-spectrum`.

`MLZeroData.align` is the one field of the cited enumeration that carries an **index**, and it is
the part of Popov--Sedletskii no estimate in this development replaces.  It is also, as the bundle
stands, load-bearing twice over: `exists_growth_of_align` reads the growth `w_j ≥ (cj)^m` off it,
and the growth is what makes `∑ w_j^{-1}` converge, hence what the canonical product and the whole
factorization run on.

The growth does not need the index.  Two zeros that lie in *different* Rouché discs are at least a
spacing apart, and past the threshold there is at most one zero per disc
(`exists_Phi_zero_unique`) and none outside them (`exists_threshold_Phi_ne_zero`).  So the zeros
are **separated**, and a strictly increasing separated sequence grows linearly whatever its
indexing — `exists_growth_of_separated`.  Which disc a given zero sits in never enters.

That confines the cited indexing to `MLSpectrum.zero_asymptotic`, the sharp placement
`eq:ML-zero-asymptotic`, which is a *statement of the paper* rather than an input to anything else
here.

Sorry-free.
-/

open Complex Metric Filter Topology

open scoped Real

namespace NewtonBoundary

variable {m : ℕ}

/-! ### A separated increasing sequence grows linearly -/

/-- Iterating a gap: past `J` the sequence has risen by at least `δ` per step. -/
theorem le_of_gap {u : ℕ → ℝ} {δ : ℝ} {J : ℕ}
    (hgap : ∀ j, J ≤ j → u j + δ ≤ u (j + 1)) :
    ∀ j, J ≤ j → u J + δ * ((j : ℝ) - J) ≤ u j := by
  intro j hj
  induction j with
  | zero =>
    have hJ : J = 0 := Nat.le_zero.mp hj
    subst hJ
    simp
  | succ k ih =>
    rcases Nat.lt_or_ge J (k + 1) with h | h
    · have hJk : J ≤ k := Nat.lt_succ_iff.mp h
      have h1 := ih hJk
      have h2 := hgap k hJk
      push_cast
      linarith
    · have hJk : J = k + 1 := le_antisymm hj h
      subst hJk
      simp

/-- A gap past `J` forces an eventual linear lower bound, with half the gap as slope. -/
theorem eventually_linear_of_gap {u : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {J : ℕ}
    (hgap : ∀ j, J ≤ j → u j + δ ≤ u (j + 1)) (hu : 0 ≤ u J) :
    ∀ᶠ j : ℕ in atTop, δ / 2 * (j : ℝ) ≤ u j := by
  filter_upwards [eventually_ge_atTop (2 * J)] with j hj
  have hJj : J ≤ j := le_trans (by omega) hj
  have hle := le_of_gap hgap j hJj
  have hjr : (2 * J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  nlinarith [hle, hu, hjr]

/-- **Growth from separation.**  A strictly increasing sequence of positive reals whose `m`-th
roots are separated past some index grows like `j^m`, with no reference to which disc any zero
sits in.  This is `MLZeroInput.exists_growth_of_align` with the alignment replaced by a gap. -/
theorem exists_growth_of_separated (hm : 2 ≤ m) {w : ℕ → ℝ} (hpos : ∀ j, 0 < w j)
    {δ : ℝ} (hδ : 0 < δ) {J : ℕ}
    (hgap : ∀ j, J ≤ j → w j ^ ((m : ℝ)⁻¹) + δ ≤ w (j + 1) ^ ((m : ℝ)⁻¹)) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j := by
  have hu : (0 : ℝ) ≤ w J ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg (hpos J).le _
  refine exists_global_growth hpos (by linarith : 0 < δ / 2) (by omega) ?_
  filter_upwards [eventually_linear_of_gap hδ hgap hu] with j hj
  have hnn : (0 : ℝ) ≤ δ / 2 * (j : ℝ) := by positivity
  calc (δ / 2 * (j : ℝ)) ^ m
      ≤ (w j ^ ((m : ℝ)⁻¹)) ^ m := pow_le_pow_left₀ hnn hj m
    _ = w j := Real.rpow_inv_natCast_pow (hpos j).le (by omega)

/-! ### Every point of the axis is near a two-term zero -/

/-- The two-term zeros are spaced by exactly `K = π/\sin(π/m)`, so every nonnegative real is
within half a spacing of one.  The index is `⌊s/K + 1/m⌋`, and the same formula serves below the
first two-term zero as above it. -/
theorem exists_mlZero_near (hm : 2 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    ∃ j : ℕ, |s - mlZero m j| ≤ Real.pi / Real.sin (Real.pi / m) / 2 := by
  set K : ℝ := Real.pi / Real.sin (Real.pi / m) with hK
  have hKpos : 0 < K := slope_pos_of_two_le hm
  have hmpos : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set x : ℝ := s / K + 1 / m with hx
  have hx0 : 0 ≤ x := by
    rw [hx]
    have : 0 ≤ s / K := div_nonneg hs hKpos.le
    have : 0 < 1 / (m : ℝ) := by positivity
    linarith
  have hxK : K * x = s + K / (m : ℝ) := by
    rw [hx]
    field_simp
  refine ⟨⌊x⌋₊, ?_⟩
  have hlo : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hhi : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hloK : K * (⌊x⌋₊ : ℝ) ≤ s + K / (m : ℝ) := by
    rw [← hxK]
    exact mul_le_mul_of_nonneg_left hlo hKpos.le
  have hhiK : s + K / (m : ℝ) < K * ((⌊x⌋₊ : ℝ) + 1) := by
    rw [← hxK]
    exact mul_lt_mul_of_pos_left hhi hKpos
  have hml : mlZero m ⌊x⌋₊ = K * (⌊x⌋₊ : ℝ) + K / 2 - K / (m : ℝ) := by
    rw [show mlZero m ⌊x⌋₊ = K * ((⌊x⌋₊ : ℝ) + 1 / 2 - 1 / (m : ℝ)) from rfl]
    ring
  rw [hml, abs_le]
  constructor <;> linarith [hloK, hhiK]

/-! ### The zeros are separated -/

/-- **Separation.**  Past a threshold, two distinct zeros of `Φ_m` on the positive axis are at
least half a spacing apart.  Each lies within `a` of a two-term zero — within half a spacing by
`exists_mlZero_near`, and then within `a` because `exists_threshold_Phi_ne_zero` forbids the
annulus between — and two zeros near the *same* two-term zero coincide by
`exists_Phi_zero_unique`, while two near different ones inherit the full spacing `K` less the two
slacks. -/
theorem exists_separation (hm : 3 ≤ m) :
    ∃ δ T : ℝ, 0 < δ ∧ ∀ s s' : ℝ, T ≤ s → T ≤ s' →
      Phi m ((s : ℂ) ^ m) = 0 → Phi m ((s' : ℂ) ^ m) = 0 → s ≠ s' → δ ≤ |s - s'| := by
  set K : ℝ := Real.pi / Real.sin (Real.pi / m) with hK
  have hKpos : 0 < K := slope_pos_of_two_le (by omega)
  have hσ : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  set a : ℝ := min (K / 4) (1 / (4 * Real.sin (Real.pi / m))) with ha
  have hapos : 0 < a := lt_min (by linarith) (by positivity)
  have haK : a ≤ K / 4 := min_le_left _ _
  have hasin : 2 * a * Real.sin (Real.pi / m) < 1 := by
    have h1 : a ≤ 1 / (4 * Real.sin (Real.pi / m)) := min_le_right _ _
    have h2 : a * (4 * Real.sin (Real.pi / m)) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]
      exact h1
    nlinarith [hapos, hσ]
  have haKlt : a < K := by linarith
  obtain ⟨T₀, hT₀pos, hT₀⟩ :=
    exists_threshold_Phi_ne_zero hm (a := a) (b := 3 * K / 4) hapos (by linarith)
  set Tz : ℝ := max (max a (mlCircleThreshold m a + a + 1)) (max (mlThreshold m a + a + 1)
    (T₀ + 3 * K / 4)) with hTz
  have hTz1 : a ≤ Tz := le_trans (le_max_left _ _) (le_max_left _ _)
  have hTz2 : mlCircleThreshold m a + a + 1 ≤ Tz := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTz3 : mlThreshold m a + a + 1 ≤ Tz := le_trans (le_max_left _ _) (le_max_right _ _)
  have hTz4 : T₀ + 3 * K / 4 ≤ Tz := le_trans (le_max_right _ _) (le_max_right _ _)
  have hTzpos : 0 < Tz := lt_of_lt_of_le hapos hTz1
  refine ⟨K / 2, Tz + K / 2, by linarith, ?_⟩
  intro s s' hs hs' hz hz' hne
  -- every zero past the threshold sits within `a` of a two-term zero
  have key : ∀ x : ℝ, Tz + K / 2 ≤ x → Phi m ((x : ℂ) ^ m) = 0 →
      ∃ j : ℕ, |x - mlZero m j| < a ∧ Tz ≤ mlZero m j := by
    intro x hx hxz
    obtain ⟨j, hj⟩ := exists_mlZero_near (m := m) (by omega) (by linarith : (0:ℝ) ≤ x)
    rw [← hK] at hj
    have hjb := abs_le.mp hj
    have hjT : Tz ≤ mlZero m j := by linarith [hjb.2]
    refine ⟨j, ?_, hjT⟩
    by_contra hcon
    push Not at hcon
    refine hT₀ j (x - mlZero m j) hcon ?_ (by linarith) ?_
    · rw [abs_sub_comm] at hj ⊢
      rw [abs_sub_comm]
      linarith [hjb.1, hjb.2, abs_le.mpr ⟨hjb.1, hjb.2⟩]
    · rw [show mlZero m j + (x - mlZero m j) = x by ring]
      exact hxz
  obtain ⟨j, hja, hjT⟩ := key s hs hz
  obtain ⟨j', hja', hjT'⟩ := key s' hs' hz'
  -- two zeros near the same two-term zero coincide
  have hjj : j ≠ j' := by
    rintro rfl
    obtain ⟨u, -, -, -, huniq⟩ := exists_Phi_zero_unique hm j hapos haKlt hasin
      (by linarith) (by linarith) (by linarith)
    have hmem : ∀ x : ℝ, |x - mlZero m j| < a →
        ((x : ℝ) : ℂ) ∈ ball ((mlZero m j : ℝ) : ℂ) a := by
      intro x hx
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hx
    have h1 := huniq _ (hmem s hja) hz
    have h2 := huniq _ (hmem s' hja') hz'
    exact hne (by exact_mod_cast h1.trans h2.symm)
  -- different two-term zeros are a full spacing apart
  have hone : (1 : ℝ) ≤ |(j : ℝ) - (j' : ℝ)| := by
    rcases Nat.lt_or_ge j j' with h | h
    · have hc : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hlt : j' < j := lt_of_le_of_ne h fun hh => hjj hh.symm
      have hc : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hsep : K ≤ |mlZero m j - mlZero m j'| := by
    have hdiff : mlZero m j - mlZero m j' = K * ((j : ℝ) - (j' : ℝ)) := by
      simp only [mlZero, ← hK]
      ring
    rw [hdiff, abs_mul, abs_of_pos hKpos]
    nlinarith [hone, hKpos]
  -- and the triangle inequality finishes it
  have htri : |mlZero m j - mlZero m j'|
      ≤ |mlZero m j - s| + |s - s'| + |s' - mlZero m j'| := by
    calc |mlZero m j - mlZero m j'|
        ≤ |mlZero m j - s| + |s - mlZero m j'| := abs_sub_le _ _ _
      _ ≤ |mlZero m j - s| + (|s - s'| + |s' - mlZero m j'|) := by
          gcongr
          exact abs_sub_le _ _ _
      _ = |mlZero m j - s| + |s - s'| + |s' - mlZero m j'| := by ring
  rw [abs_sub_comm (mlZero m j) s] at htri
  linarith [hja, hja', hsep, haK, htri]

/-! ### The zeros run to infinity, and the growth follows -/

/-- An increasing sequence of zeros of `Φ_m` is unbounded: a bounded one would converge, and its
limit would be an accumulation point of zeros, forcing `Φ_m ≡ 0` by the identity theorem against
`Φ_m(0) = 1`. -/
theorem tendsto_atTop_of_zeros (hm : 1 ≤ m) {w : ℕ → ℝ} (hmono : StrictMono w)
    (hzero : ∀ j, Phi m ((w j : ℝ) : ℂ) = 0) : Tendsto w atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone' hmono.monotone ?_
  intro hbdd
  set S : ℝ := ⨆ j, w j with hS
  have hconv : Tendsto w atTop (𝓝 S) := tendsto_atTop_ciSup hmono.monotone hbdd
  have hlt : ∀ j, w j < S := fun j =>
    lt_of_lt_of_le (hmono (Nat.lt_succ_self j)) (le_ciSup hbdd (j + 1))
  have hconvC : Tendsto (fun j => ((w j : ℝ) : ℂ)) atTop (𝓝 ((S : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hconv
  have hne : ∀ j, ((w j : ℝ) : ℂ) ∈ ({((S : ℝ) : ℂ)}ᶜ : Set ℂ) := by
    intro j
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun h => (hlt j).ne (Complex.ofReal_injective h)
  have hwithin : Tendsto (fun j => ((w j : ℝ) : ℂ)) atTop (𝓝[≠] ((S : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconvC
      (Filter.Eventually.of_forall hne)
  have hfreq : ∃ᶠ z in 𝓝[≠] ((S : ℝ) : ℂ), Phi m z = 0 :=
    hwithin.frequently ((Filter.Eventually.of_forall hzero).frequently)
  have hall : Set.EqOn (Phi m) 0 Set.univ :=
    ((differentiable_Phi hm).differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ _) hfreq
  exact Phi_ne_zero_of_ofReal_nonpos hm (le_refl (0 : ℝ))
    (by simpa using hall (Set.mem_univ (0 : ℂ)))

/-- **The growth, from the zero data alone.**  No index alignment: the zeros are separated past a
threshold because each sits in its own Rouché disc, and a separated increasing sequence grows
linearly whatever it is indexed by.  This is what `MLZeroInput.exists_growth_of_align` needed
`align` for. -/
theorem exists_growth_of_zeros (hm : 3 ≤ m) {w : ℕ → ℝ} (hpos : ∀ j, 0 < w j)
    (hmono : StrictMono w) (hzero : ∀ j, Phi m ((w j : ℝ) : ℂ) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j := by
  obtain ⟨δ, T, hδ, hsep⟩ := exists_separation hm
  have hminv : (0 : ℝ) < ((m : ℝ))⁻¹ := by
    have : (0 : ℝ) < m := by positivity
    positivity
  set u : ℕ → ℝ := fun j => w j ^ ((m : ℝ)⁻¹) with hu
  have hupow : ∀ j, ((u j : ℝ) : ℂ) ^ m = ((w j : ℝ) : ℂ) := by
    intro j
    rw [← Complex.ofReal_pow, hu]
    norm_cast
    exact Real.rpow_inv_natCast_pow (hpos j).le (by omega)
  have huz : ∀ j, Phi m (((u j : ℝ) : ℂ) ^ m) = 0 := by
    intro j; rw [hupow j]; exact hzero j
  have humono : StrictMono u := by
    intro i j hij
    exact Real.rpow_lt_rpow (hpos i).le (hmono hij) hminv
  have hutop : Tendsto u atTop atTop := by
    have hw := tendsto_atTop_of_zeros (by omega) hmono hzero
    exact (tendsto_rpow_atTop hminv).comp hw
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hutop.eventually_ge_atTop T)
  refine exists_growth_of_separated (by omega) hpos hδ (J := J) ?_
  intro j hj
  have h1 : T ≤ u j := hJ j hj
  have h2 : T ≤ u (j + 1) := hJ (j + 1) (by omega)
  have hlt : u j < u (j + 1) := humono (Nat.lt_succ_self j)
  have hd := hsep (u j) (u (j + 1)) h1 h2 (huz j) (huz (j + 1)) hlt.ne
  rw [abs_of_nonpos (by linarith)] at hd
  linarith

end NewtonBoundary
