/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsExtendsThrough.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Strip.WordsExtensionLong
import SkewRestorationClock.Strip.WordsPrivP3Actual

/-!
# `lem:extension` in the form `ExtendsThrough` for the ratio of a composite to its trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`): "If the ratio in one read is gridded strictly before a large interval
`[a p, (a + l) p + w]`, it is gridded through that interval."

`extendsThrough_of_trial`: for a legal mark `ω` of period `p ≥ 2`, a row outer `R` of span `N`, a
connected outer `A` (the mate) and a connected outer `T` (the trial) of span `M < N`, and a family
`large` of coarse children `[a, a + l]` of `A` (`0 < a`, `a + l < M`, `heightB A (a + l) = 1`, a
profile of span `l` carrying the flags of `A` on the interval), the ratio
`U_{ω ∘ A} / U_{ω ∘ T}` extends through every child of `large`:
`Grid.ExtendsThrough p ω.width large`.
The trial strip input is the one of `lem_strip` for `T`; `lem_extension` is applied to it and the
two ratios are compared below `M p`.  `p3_extendsThrough`, `p3_extendsThrough'` are the forward and
turned instances at the `p = 3` pair, in the form `trialRatio`, `trialRatio'` consumed by
`lem_calibration_final`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

theorem agreeBelow_inv {n : ℕ} {U V : LambdaField⟦X⟧} (hU : constantCoeff U ≠ 0)
    (hV : constantCoeff V ≠ 0) (h : AgreeBelow n U V) : AgreeBelow n U⁻¹ V⁻¹ := by
  rw [AgreeBelow.iff_dvd] at h ⊢
  have e : U⁻¹ - V⁻¹ = U⁻¹ * V⁻¹ * (V - U) := by
    rw [mul_sub, mul_assoc, mul_comm V⁻¹ V, PowerSeries.mul_inv_cancel V hV, mul_one,
      mul_comm U⁻¹ V⁻¹, mul_assoc, PowerSeries.inv_mul_cancel U hU, mul_one]
  rw [e]
  exact Dvd.dvd.mul_left (by rw [← neg_sub]; exact (dvd_neg).2 h) _

/-- **`lem:extension` across a free neutral head**: the head at `a p` of the composite `ω ∘ A`
(`0 < a < M < N`), a cut with both outer bits equal (`wordY A a = 1 ↔ wordX A a = 1`), the ratio
gridded below `a p` is gridded through `a p + w`.  Same hypotheses as `lem_extension`; the
phases, `σ_s ≠ 0` and the coarse nonsingularity (the `1 × 1` square `(c_0)`) are derived. -/
theorem lem_extension_free_head_long {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal)
    (hper : ω.period = p) (hf : 2 ≤ p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) {M N a : ℕ} (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (ha : 0 < a) (haM : a < M) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    {lc : LambdaField⟦X⟧} (hlc : constantCoeff lc = 1) (hh : heightB A a = 1)
    (hn : wordY A a = 1 ↔ wordX A a = 1)
    (hbelow : GriddedBelow p (a * p) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p lc)⁻¹)) :
    GriddedBelow p (a * p + ω.width + 1) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p lc)⁻¹) := by
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hσ := Grid.sigma_port_ne_zero hω hper hph hR
  set c : LambdaField⟦X⟧ := PowerSeries.mk fun i => coeff (i * p + s) (diagSignal (ω.compose R)
    (xPortLabel ω.case)) / coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) with hc
  have hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) := fun i => coeff_mk _ _
  have h0 : constantCoeff c = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hHc 0, zero_mul, zero_add, div_self hσ]
  have heq : ((Finset.range (0 + 1)).filter fun j => wordY A (a + j) = 1) =
      ((Finset.range (0 + 1)).filter fun j => wordX A (a + j) = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, hy⟩
      have : j = 0 := by omega
      subst this
      exact ⟨hj, hn.1 hy⟩
    · rintro ⟨hj, hx⟩
      have : j = 0 := by omega
      subst this
      exact ⟨hj, hn.2 hx⟩
  have hsub : ((Finset.range (0 + 1)).filter fun j => wordY A (a + j) = 1) ⊆ {0} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_singleton]
    omega
  exact lem_extension_of_strip hω hper hf hph hA hR hspA hspR hMN ha (by omega) hRrow hσ hHc hlc
    (Grid.isCut_compose_end hω hper hf hA (a := a) (l := 0) (by omega) (by simpa using hh))
    (by rw [heq])
    (coarseNonsingular_of_neutral h0 hsub heq) hbelow

theorem extendsThrough_of_trial {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal) (hper : ω.period = p)
    (hf : 2 ≤ p) {A R T : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hT : IsConnectedSkew T) {M N : ℕ} (hspA : span A = M) (hspR : span R = N) (hspT : span T = M)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (large : ℕ → ℕ → Prop)
    (hlarge : ∀ a l, large a l → 0 < a ∧ a + l < M ∧ heightB A (a + l) = 1 ∧
      ((∃ (n : ℕ) (P : Profile n), Prof.span P = l ∧
        (∀ j ≤ l, wordY P.cells j = 1 ↔ wordY A (a + j) = 1) ∧
        (∀ j ≤ l, wordX P.cells j = 1 ↔ wordX A (a + j) = 1)) ∨
        (l = 0 ∧ (wordY A a = 1 ↔ wordX A a = 1)))) :
    ExtendsThrough p ω.width large (diagU (ω.compose A) * (diagU (ω.compose T))⁻¹) := by
  obtain ⟨l, l', c, h0, h0', hstrip, -⟩ := lem_strip hω hper hf hT hR hspT hspR hMN hRrow
  have hw := width_lt_of_legal hω hper
  have hlc : constantCoeff l = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
  have hg0 : constantCoeff (gridExpand p l) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [hlc] using (coeff_gridExpand_mul_left (by omega : 0 < p) l 0).trans h0
  have hS0 : constantCoeff (diagU (ω.compose R) * gridExpand p l) = 1 := by
    rw [map_mul, constantCoeff_diagU, hg0, one_mul]
  have hT0 : constantCoeff (diagU (ω.compose T)) = 1 := constantCoeff_diagU _
  have hag : AgreeBelow (M * p) (diagU (ω.compose T)) (diagU (ω.compose R) * gridExpand p l) :=
    fun k hk => hstrip k hk
  have hinv := agreeBelow_inv (by rw [hT0]; exact one_ne_zero) (by rw [hS0]; exact one_ne_zero) hag
  have hrat : AgreeBelow (M * p) (diagU (ω.compose A) * (diagU (ω.compose T))⁻¹)
      (diagU (ω.compose A) * (diagU (ω.compose R) * gridExpand p l)⁻¹) := by
    intro k hk
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 < M * p := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      omega
    rw [hinv x.2 hx2]
  intro a l' hl ha hbelow
  obtain ⟨ha0, hal, hh, hcase⟩ := hlarge a l' hl
  have hap : a * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have hb' : GriddedBelow p (a * p) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p l)⁻¹) :=
    GriddedBelow.of_agree (hbelow) (AgreeBelow.symm (hrat.mono hap))
  have hext : GriddedBelow p ((a + l') * p + ω.width + 1) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p l)⁻¹) := by
    rcases hcase with ⟨n, P, hspan, hY, hX⟩ | ⟨rfl, hn⟩
    · exact lem_extension hω hper hf hA hR hspA hspR hMN ha0 hal hRrow hlc hh P hspan hY hX hb'
    · simp only [add_zero] at hh ⊢
      exact lem_extension_free_head_long hω hper hf hA hR hspA hspR hMN ha0 hal hRrow hlc hh hn hb'
  have hle : (a + l') * p + ω.width + 1 ≤ M * p := by
    have : (a + l' + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    nlinarith
  exact GriddedBelow.of_agree hext (hrat.mono hle)

theorem p3_childFlags_fwd :
    heightB matP3A 5 = 1 ∧ ∀ j ≤ 1, (wordY cellD j = 1 ↔ wordY matP3A (4 + j) = 1) ∧
      (wordX cellD j = 1 ↔ wordX matP3A (4 + j) = 1) := by
  decide +kernel

theorem p3_childFlags_rot :
    heightB (rotate matP3A) 3 = 1 ∧
      ∀ j ≤ 1, (wordY cellD j = 1 ↔ wordY (rotate matP3A) (2 + j) = 1) ∧
        (wordX cellD j = 1 ↔ wordX (rotate matP3A) (2 + j) = 1) := by
  decide +kernel

/-- **`ExtendsThrough` for the forward ratio of the mate `p3Mate` to the trial.** -/
theorem p3_extendsThrough :
    ExtendsThrough 3 1 (trialLarge 1 p3A (fun _ => cellD))
      (trialRatio p3Mate (markP3W1.compose p3TrialOuter)) := by
  have eF : unitU (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries =
      diagU (markP3W1.compose matP3A) :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) p3Mate_cellProfile).symm
  unfold trialRatio
  rw [eF]
  have hcd : span cellD = 1 := cellD_span
  have hP : Prof.span (cellProfile cellD).2 = 1 := by
    rw [Domino.span_cellProfile cellD_connected]; exact hcd
  have := extendsThrough_of_trial (ω := markP3W1) (p := 3) (A := matP3A) (R := skewOf [8] [])
    (T := p3TrialOuter) (M := 7) (N := 8) markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.2.1 p3w1_row_words.1 (trialOuter_connected p3Layout)
    outers_span.2.2.2.1 (by decide +kernel) (trialOuter_span p3Layout) (by norm_num)
    (by decide +kernel) (trialLarge 1 p3A (fun _ => cellD)) (by
      intro a l hl
      obtain ⟨rfl, rfl⟩ := p3_large_cases hl
      refine ⟨by norm_num, by norm_num, p3_childFlags_fwd.1,
        Or.inl ⟨_, (cellProfile cellD).2, hP, ?_, ?_⟩⟩
      · intro j hj
        rw [← Domino.wordY_cellProfile cellD_connected]; exact (p3_childFlags_fwd.2 j hj).1
      · intro j hj
        rw [← Domino.wordX_cellProfile cellD_connected]; exact (p3_childFlags_fwd.2 j hj).2)
  rw [markP3W1_width] at this
  exact this

/-- **`ExtendsThrough` for the turned ratio**, with the reflected large intervals `p3Large'`. -/
theorem p3_extendsThrough' :
    ExtendsThrough 3 1 p3Large' (trialRatio' p3Mate (markP3W1.compose p3TrialOuter)) := by
  have hCA := markP3W1_legal.isConnectedSkew_compose outers_connected.2.2.2.1
  have hCT := markP3W1_legal.isConnectedSkew_compose (trialOuter_connected p3Layout)
  have eG : unitU (Prof.span p3Mate) (antiT (Prof.properPaddedInverse p3Mate)) jtSeries =
      unitU (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (antiT (bdL (markP3W1.compose matP3A))) jtSeries :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) p3Mate_cellProfile).symm
  unfold trialRatio'
  rw [eG, ← diagU_rotate_compose_gen markP3W1_legal outers_connected.2.2.2.1,
    ← diagU_rotate_compose_gen markP3W1_legal (trialOuter_connected p3Layout)]
  have hcd : span cellD = 1 := cellD_span
  have hP : Prof.span (cellProfile cellD).2 = 1 := by
    rw [Domino.span_cellProfile cellD_connected]; exact hcd
  have hωr := MarkedInner.isLegal_rotate markP3W1_legal
  have := extendsThrough_of_trial (ω := markP3W1.rotate) (p := 3) (A := rotate matP3A)
    (R := rotate (skewOf [8] [])) (T := rotate p3TrialOuter) (M := 7) (N := 8) hωr
    (by rw [MarkedInner.period_rotate]; exact markP3W1_period) (by norm_num)
    (isConnectedSkew_rotate outers_connected.2.2.2.1) (isConnectedSkew_rotate p3w1_row_words.1)
    (isConnectedSkew_rotate (trialOuter_connected p3Layout))
    (by rw [span_rotate]; exact outers_span.2.2.2.1) (by rw [span_rotate]; decide +kernel)
    (by rw [span_rotate]; exact trialOuter_span p3Layout) (by norm_num)
    (wordY_rotate_row p3w1_row_words.1 (by decide +kernel) (by decide +kernel)) p3Large' (by
      intro a l hl
      obtain ⟨rfl, rfl⟩ := p3_large'_cases hl
      refine ⟨by norm_num, by norm_num, p3_childFlags_rot.1,
        Or.inl ⟨_, (cellProfile cellD).2, hP, ?_, ?_⟩⟩
      · intro j hj
        rw [← Domino.wordY_cellProfile cellD_connected]; exact (p3_childFlags_rot.2 j hj).1
      · intro j hj
        rw [← Domino.wordX_cellProfile cellD_connected]; exact (p3_childFlags_rot.2 j hj).2)
  rw [MarkedInner.width_rotate, markP3W1_width] at this
  exact this

theorem p3_freeHeads_fwd : ∀ a, (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6) →
    heightB matP3A a = 1 ∧ (wordY matP3A a = 1 ↔ wordX matP3A a = 1) := by
  have key : ∀ a < 7, (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6) →
      heightB matP3A a = 1 ∧ (wordY matP3A a = 1 ↔ wordX matP3A a = 1) := by decide +kernel
  intro a ha
  exact key a (by omega) ha

theorem p3_freeHeads_rot : ∀ a, (a = 1 ∨ a = 4 ∨ a = 5 ∨ a = 6) →
    heightB (rotate matP3A) a = 1 ∧
      (wordY (rotate matP3A) a = 1 ↔ wordX (rotate matP3A) a = 1) := by
  have key : ∀ a < 7, (a = 1 ∨ a = 4 ∨ a = 5 ∨ a = 6) →
      heightB (rotate matP3A) a = 1 ∧
        (wordY (rotate matP3A) a = 1 ↔ wordX (rotate matP3A) a = 1) := by
    decide +kernel
  intro a ha
  exact key a (by omega) ha

/-- **`ExtendsThrough` across the free neutral heads `1, 2, 3, 6` of the mate `p3Mate`**
(`lem:extension`, second sentence). -/
theorem p3_extendsThrough_free :
    ExtendsThrough 3 1 (fun a l => l = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6))
      (trialRatio p3Mate (markP3W1.compose p3TrialOuter)) := by
  have eF : unitU (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries =
      diagU (markP3W1.compose matP3A) :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) p3Mate_cellProfile).symm
  unfold trialRatio
  rw [eF]
  have := extendsThrough_of_trial (ω := markP3W1) (p := 3) (A := matP3A) (R := skewOf [8] [])
    (T := p3TrialOuter) (M := 7) (N := 8) markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.2.1 p3w1_row_words.1 (trialOuter_connected p3Layout)
    outers_span.2.2.2.1 (by decide +kernel) (trialOuter_span p3Layout) (by norm_num)
    (by decide +kernel) (fun a l => l = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6)) (by
      rintro a l ⟨rfl, ha⟩
      have h := p3_freeHeads_fwd a ha
      refine ⟨by omega, by omega, by simpa using h.1, Or.inr ⟨rfl, h.2⟩⟩)
  rw [markP3W1_width] at this
  exact this

/-- **The turned ratio across its free neutral heads `1, 4, 5, 6`.** -/
theorem p3_extendsThrough_free' :
    ExtendsThrough 3 1 (fun a l => l = 0 ∧ (a = 1 ∨ a = 4 ∨ a = 5 ∨ a = 6))
      (trialRatio' p3Mate (markP3W1.compose p3TrialOuter)) := by
  have eG : unitU (Prof.span p3Mate) (antiT (Prof.properPaddedInverse p3Mate)) jtSeries =
      unitU (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (antiT (bdL (markP3W1.compose matP3A))) jtSeries :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) p3Mate_cellProfile).symm
  unfold trialRatio'
  rw [eG, ← diagU_rotate_compose_gen markP3W1_legal outers_connected.2.2.2.1,
    ← diagU_rotate_compose_gen markP3W1_legal (trialOuter_connected p3Layout)]
  have hωr := MarkedInner.isLegal_rotate markP3W1_legal
  have := extendsThrough_of_trial (ω := markP3W1.rotate) (p := 3) (A := rotate matP3A)
    (R := rotate (skewOf [8] [])) (T := rotate p3TrialOuter) (M := 7) (N := 8) hωr
    (by rw [MarkedInner.period_rotate]; exact markP3W1_period) (by norm_num)
    (isConnectedSkew_rotate outers_connected.2.2.2.1) (isConnectedSkew_rotate p3w1_row_words.1)
    (isConnectedSkew_rotate (trialOuter_connected p3Layout))
    (by rw [span_rotate]; exact outers_span.2.2.2.1) (by rw [span_rotate]; decide +kernel)
    (by rw [span_rotate]; exact trialOuter_span p3Layout) (by norm_num)
    (wordY_rotate_row p3w1_row_words.1 (by decide +kernel) (by decide +kernel))
    (fun a l => l = 0 ∧ (a = 1 ∨ a = 4 ∨ a = 5 ∨ a = 6)) (by
      rintro a l ⟨rfl, ha⟩
      have h := p3_freeHeads_rot a ha
      refine ⟨by omega, by omega, by simpa using h.1, Or.inr ⟨rfl, h.2⟩⟩)
  rw [MarkedInner.width_rotate, markP3W1_width] at this
  exact this

end SkewRestorationClock.Strip
