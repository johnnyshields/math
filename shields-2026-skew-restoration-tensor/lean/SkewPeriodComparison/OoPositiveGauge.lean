-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OoPositiveGauge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OoPositiveGauge.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OoPositiveGauge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Hat.Gauge
import SkewRibbonPeriod.Coincident.Entry.HatPhase
import SkewPeriodComparison.Arithmetic
import SkewPeriodComparison.OoCovariance

/-!
# The positive ordinary gauge

Formalizes `shields-2026-skew-period-comparison.tex`, «Positive ordinary comparison»
(`sec:positive-oo`, `lem:oo-positive-gauge`).

* A nonempty legal ordinary mark with `ρ ≤ 0` (`ρ = ordTheta = P - N_O`,
  `ordTheta_eq_period_sub_span`) has a legal opposite ordinary mark on the same inner, with the
  same width and period, phase `-ρ`, and the literal placement identity
  `D ∘_{ω_a} X = AT(D) ∘_{ω_b} X` for every nonempty outer `D` (`oo_positive_gauge`).  In case
  (a) the opposite mark is the full-hat dual of `shields-2026-skew-ribbon-period.tex#lem:hat-dual`
  (`ordTheta_dual` computes its phase); case (b) is its antitranspose.
* Every supplied ordinary mark, both empty readings included, therefore has a positive reading:
  phase `ρ ≥ 0`, horizontal at `ρ = 0` (`exists_positive_reading`), and through it
  `2 V_{jP} + δ_{jP}` pulls back with `Q_X = 2P`, `θ_X = 2ρ_X + σ_X`, `0 < θ_X < Q_X`
  (`oo_positive_pullback`).

Not covered: the transport of the outer interior, its component functions, discreteness and
the score under antitransposition, which the proof invokes for `thm:ordinary-probes`.

Sorry-free.
-/

namespace SkewPeriodComparison

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor
  SkewRibbonPeriod.Coincident.Hat

variable {η ω : MarkedInner} {s t : ℤ}

/-- The row-offset phases of the full-hat construction are the tail phases. -/
theorem isPhases_of_phases (hp : Phases ω s t) : ω.IsPhases s t := by
  refine ⟨hp.s_pos, by linarith [hp.s_lt], by linarith [hp.t_pos], by linarith [hp.t_lt],
    fun a h0 h1 => ?_, fun a h0 h1 => ?_⟩
  · obtain ⟨u1, u2⟩ := hp.hi_off a h0 h1
    obtain ⟨l1, l2⟩ := hp.lo_off a h0 h1
    unfold TailLower dLo dHi
    rcases lt_or_ge a t with ht | ht <;> rcases lt_or_ge a s with hs | hs
    · have := l1 ht; have := u1 hs; omega
    · have := l1 ht; have := u2 hs; omega
    · have := l2 ht; have := u1 hs; omega
    · have := l2 ht; have := u2 hs; omega
  · obtain ⟨u1, u2⟩ := hp.hi_off a h0 h1
    obtain ⟨l1, l2⟩ := hp.lo_off a h0 h1
    unfold TailUpper dLo dHi
    rcases lt_or_ge a t with ht | ht <;> rcases lt_or_ge a s with hs | hs
    · have := l1 ht; have := u1 hs; omega
    · have := l1 ht; have := u2 hs; omega
    · have := l2 ht; have := u1 hs; omega
    · have := l2 ht; have := u2 hs; omega

/-- The middle of the full-hat dual runs from the diagonal `t` to the diagonal `P + s - 1`. -/
theorem minContent_dual_middle (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    minContent (dual ω).middle = minContent ω.E + t := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have ht1 := hp.t_pos
  have ht2 := hp.t_lt
  apply minContent_eq_of (mem_contents_iff.mpr ⟨_, dual_middle_lower_cell h hc hp⟩)
  intro k hk
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨b, r, rfl⟩ := ω.exists_cell y
  have := dual_middle_ge h hc hp hy
  simp only [content_cell]
  omega

theorem maxContent_dual_middle (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    maxContent (dual ω).middle = minContent ω.E + (s - 1 + ω.period) := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hs1 := hp.s_pos
  have hs2 := hp.s_lt
  apply maxContent_eq_of (mem_contents_iff.mpr ⟨_, dual_middle_upper_cell h hc hp⟩)
  intro k hk
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨b, r, rfl⟩ := ω.exists_cell y
  have := dual_middle_le h hc hp hy
  simp only [content_cell]
  omega

/-- **The phase of the dual.**  The new middle has span `P + s - t`, so its phase is `-ρ`. -/
theorem ordTheta_dual (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    ordTheta (dual ω) = -ordTheta ω := by
  obtain ⟨s, t, hp⟩ := exists_phases_a h hc hf
  rw [ordTheta_eq_phases h (isPhases_of_phases hp)]
  unfold ordTheta
  rw [minContent_dual_middle h hc hp, maxContent_dual_middle h hc hp, dual_period]
  ring

/-- **`lem:oo-positive-gauge`, case `(H,H)`.**  A nonempty legal case-(a) mark with `ρ ≤ 0` has a
connected full-span hat, and its dual is a legal nonempty case-(b) mark on the same inner, with
the same width and period, phase `-ρ`, and `D ∘_{ω_a} X = AT(D) ∘_{ω_b} X`. -/
theorem oo_positive_gauge_a (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hρ : ordTheta ω ≤ 0) :
    FullSpanHat ω ∧ (dual ω).IsLegal ∧ (dual ω).W.Nonempty ∧ (dual ω).E = ω.E ∧
      (dual ω).case = .b ∧ (dual ω).width = ω.width ∧ (dual ω).period = ω.period ∧
      ordTheta (dual ω) = -ordTheta ω ∧
      ∀ D : Diagram, D.Nonempty → ω.compose D = (dual ω).compose (antitranspose D) := by
  obtain ⟨s, t, hph⟩ := h.exists_phases
  have hst : s ≤ t := by have := ordTheta_eq_phases h hph; omega
  have hf := fullSpanHat_of_phase_le h hc hph hst
  exact ⟨hf, dual_isLegal h hc hf, dual_W_nonempty hf, rfl, rfl, dual_width hf, dual_period ω,
    ordTheta_dual h hc hf, fun D hD => compose_dual hD hc⟩

/-- **`lem:oo-positive-gauge`.**  A nonempty legal ordinary mark with phase `ρ ≤ 0` has a legal
nonempty opposite ordinary mark on the same inner, with the same width and period, phase `-ρ`,
and the literal placement identity `D ∘_η X = AT(D) ∘_{η'} X` for every nonempty outer `D`. -/
theorem oo_positive_gauge (hη : η.IsLegal) (hW : η.W.Nonempty) (ho : η.IsOrdinary)
    (hρ : ordTheta η ≤ 0) :
    ∃ η' : MarkedInner, η'.IsLegal ∧ η'.W.Nonempty ∧ η'.E = η.E ∧ η'.case = η.case.anti ∧
      η'.width = η.width ∧ η'.period = η.period ∧ ordTheta η' = -ordTheta η ∧
      ∀ D : Diagram, D.Nonempty → η.compose D = η'.compose (antitranspose D) := by
  have hcase : η.case = .a ∨ η.case = .b := by
    cases hcc : η.case <;> simp_all [IsOrdinary, AttachCase.IsMixed]
  rcases hcase with hc | hc
  · obtain ⟨-, hl, hdW, hE, hdc, hwd, hper, hth, hcomp⟩ := oo_positive_gauge_a ⟨hη, hW⟩ hc hρ
    exact ⟨dual η, hl, hdW, hE, by rw [hdc, hc]; rfl, hwd, hper, hth, hcomp⟩
  · have hωl : η.anti.IsLegal := isLegal_anti hη hW
    have hωW : η.anti.W.Nonempty := by rw [anti_W]; exact antitranspose_nonempty_iff.mpr hW
    have hωc : η.anti.case = .a := by rw [anti_case, hc]; rfl
    have hωρ : ordTheta η.anti ≤ 0 := by rw [ordTheta_anti]; exact hρ
    obtain ⟨-, hl, hdW, hE, hdc, hwd, hper, hth, hcomp⟩ :=
      oo_positive_gauge_a ⟨hωl, hωW⟩ hωc hωρ
    refine ⟨(dual η.anti).anti, isLegal_anti hl hdW, ?_, ?_, ?_, ?_, ?_, ?_, fun D hD => ?_⟩
    · rw [anti_W]; exact antitranspose_nonempty_iff.mpr hdW
    · rw [anti_E, hE, anti_E, antitranspose_antitranspose]
    · rw [anti_case, hdc, hc]
    · rw [width_anti, hwd, width_anti]
    · rw [period_anti, hper, period_anti]
    · rw [ordTheta_anti, hth, ordTheta_anti]
    · have hnm : ¬ (dual η.anti).case.IsMixed := by rw [hdc]; simp [AttachCase.IsMixed]
      have hAD : (antitranspose D).Nonempty := antitranspose_nonempty_iff.mpr hD
      rw [← antitranspose_compose hnm hAD, ← hcomp D hD, ← antitranspose_compose ho hD,
        antitranspose_antitranspose]

/-- The attachment sign `σ`: `1` in case `(H,H)`, `-1` in case `(V,V)`. -/
def gaugeSigma (η : MarkedInner) : ℤ := if η.case = .b then -1 else 1

theorem gaugeSigma_cases (η : MarkedInner) : gaugeSigma η = 1 ∨ gaugeSigma η = -1 := by
  unfold gaugeSigma; split_ifs <;> simp

/-- **`lem:oo-positive-gauge`, the positive reading.**  Every supplied ordinary mark, in the
paper's full chart domain (both empty readings admitted), has a legal ordinary reading `η'` on
the same inner, with the same width and period, whose phase `ρ'` is nonnegative and whose reading
is horizontal when `ρ' = 0`.  The composite through `η` is the composite through `η'` of the same
outer or of its antitranspose. -/
theorem exists_positive_reading (hη : η.IsReadoutLegal) (ho : η.IsOrdinary) :
    ∃ η' : MarkedInner, η'.IsLegal ∧ η'.IsOrdinary ∧ η'.E = η.E ∧ η'.width = η.width ∧
      η'.period = η.period ∧ 0 ≤ ordTheta η' ∧ (ordTheta η' = 0 → η'.case = .a) ∧
      ∃ g : Diagram → Diagram, (g = id ∨ g = antitranspose) ∧
        ∀ D : Diagram, D.Nonempty → η.compose D = η'.compose (g D) := by
  have hord : ∀ ζ : MarkedInner, ζ.case = .a ∨ ζ.case = .b → ζ.IsOrdinary := by
    rintro ζ (h | h) <;> simp [IsOrdinary, AttachCase.IsMixed, h]
  have hcase : η.case = .a ∨ η.case = .b := by
    cases hcc : η.case <;> simp_all [IsOrdinary, AttachCase.IsMixed]
  rcases hη with hl | ⟨hE, hV⟩
  · by_cases hW : η.W = ∅
    · -- The empty mark: its horizontal reading, with phase `0`.
      have he : η.IsLegalEmpty := ⟨hl, hW⟩
      have hca : η.case = .a := by
        rcases hl.1.2 with hm | hm
        · exact hm.2.2
        · exact absurd hW (Finset.nonempty_iff_ne_empty.mp hm.1)
      refine ⟨η, hl, ho, rfl, rfl, rfl, by rw [ordTheta_eq_zero_empty he], fun _ => hca,
        id, Or.inl rfl, fun D _ => rfl⟩
    have hWn : η.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    by_cases hρ : 0 < ordTheta η ∨ (ordTheta η = 0 ∧ η.case = .a)
    · refine ⟨η, hl, ho, rfl, rfl, rfl, by omega, fun h0 => ?_, id, Or.inl rfl,
        fun D _ => rfl⟩
      rcases hρ with h | h
      · omega
      · exact h.2
    · obtain ⟨η', hl', -, hE', hc', hw', hp', hth', hcomp⟩ :=
        oo_positive_gauge hl hWn ho (by omega)
      refine ⟨η', hl', hord η' ?_, hE', hw', hp', by omega, fun h0 => ?_, antitranspose,
        Or.inr rfl, hcomp⟩
      · rcases hcase with h | h <;> rw [hc', h] <;> simp [AttachCase.anti]
      · rcases hcase with h | h
        · exact absurd ⟨by omega, h⟩ (fun hh => hρ (Or.inr hh))
        · rw [hc', h]; rfl
  · -- The vertical empty reading: replace it by the horizontal one.
    obtain ⟨E, rfl⟩ : ∃ E, η = emptyMarkV E := ⟨_, hV⟩
    have hl : (emptyMarkH E).IsLegal := emptyMarkH_isLegal hE
    refine ⟨emptyMarkH E, hl, hord _ (Or.inl rfl), rfl, ?_, ?_,
      by rw [ordTheta_eq_zero_empty ⟨hl, rfl⟩], fun _ => rfl, antitranspose, Or.inr rfl,
      fun D hD => ?_⟩
    · simp [MarkedInner.width, emptyMarkH, emptyMarkV]
    · exact (SkewMarkedFactor.empty_period_eq E).symm
    · rw [compose_emptyMarks_antitranspose (antitranspose_nonempty_iff.mpr hD),
        antitranspose_antitranspose]

/-- **The pulled-back operator.**  If a map `Φ` obeys the Hall law `δ_{kp} Φ = σ χ^k Φ δ_k` and
the weighted law `V_{kp} Φ = χ^k Φ (P V_k + ρ δ_k)`, then
`(2 V_{kp} + δ_{kp}) Φ = χ^k Φ (2P V_k + (2ρ + σ) δ_k)`. -/
theorem two_wDeriv_add_pDeriv (Φ : Lambda →ₐ[ℚ] Lambda) (χ : Lambda) (σ P ρ : ℚ) (p k : ℕ)
    (f : Lambda)
    (hH : pDeriv (k * p) (Φ f) = MvPolynomial.C σ * χ ^ k * Φ (pDeriv k f))
    (hW : wDeriv (k * p) (Φ f) = χ ^ k * Φ (mixedOp P ρ k f)) :
    2 * wDeriv (k * p) (Φ f) + pDeriv (k * p) (Φ f) =
      χ ^ k * Φ (mixedOp (2 * P) (2 * ρ + σ) k f) := by
  have hC : ∀ a : ℚ, Φ (MvPolynomial.C a) = MvPolynomial.C a := fun a => by
    rw [← MvPolynomial.algebraMap_eq]; exact AlgHom.commutes _ _
  rw [hH, hW, mixedOp_apply, mixedOp_apply]
  simp only [map_add, map_mul, hC]
  rw [show (MvPolynomial.C 2 : Lambda) = 2 from rfl]
  ring

theorem ooSigma_eq_C (η : MarkedInner) :
    ooSigma η = MvPolynomial.C ((gaugeSigma η : ℤ) : ℚ) := by
  unfold ooSigma gaugeSigma
  split_ifs <;> simp

/-- **`lem:oo-positive-gauge`, the positive pullback.**  Every supplied ordinary mark has a legal
ordinary reading `η'` on the same inner, with the same width and period, composing the same
diagrams up to antitransposing the outer, for which `2 V_{kP} + δ_{kP}` pulls back through the
modified map with `Q_X = 2P` and `θ_X = 2ρ_X + σ_X`, `0 < θ_X < Q_X`:
`(2 V_{kP} + δ_{kP}) Φ(f) = χ^k Φ((Q_X V_k + θ_X δ_k) f)`. -/
theorem oo_positive_pullback (hη : η.IsReadoutLegal) (ho : η.IsOrdinary) :
    ∃ η' : MarkedInner, η'.IsLegal ∧ η'.IsOrdinary ∧ η'.E = η.E ∧ η'.width = η.width ∧
      η'.period = η.period ∧
      (∃ g : Diagram → Diagram, (g = id ∨ g = antitranspose) ∧
        ∀ D : Diagram, D.Nonempty → η.compose D = η'.compose (g D)) ∧
      0 ≤ ordTheta η' ∧
      0 < 2 * ordTheta η' + gaugeSigma η' ∧ 2 * ordTheta η' + gaugeSigma η' < 2 * η'.period ∧
      ∀ k : ℕ, 1 ≤ k → ∀ f : Lambda,
        2 * wDeriv (k * η'.period.toNat) (compositionMap η' f) +
            pDeriv (k * η'.period.toNat) (compositionMap η' f) =
          ooChi η' ^ k * compositionMap η'
            (mixedOp ((2 * η'.period : ℤ) : ℚ)
              ((2 * ordTheta η' + gaugeSigma η' : ℤ) : ℚ) k f) := by
  obtain ⟨η', hl, ho', hE, hw, hp, hρ, h0, hg⟩ := exists_positive_reading hη ho
  have hσ0 : ordTheta η' = 0 → gaugeSigma η' = 1 := fun hz => by simp [gaugeSigma, h0 hz]
  have hb := positive_gauge_phase hρ (ordTheta_bound hl).2 (gaugeSigma_cases η') hσ0
  refine ⟨η', hl, ho', hE, hw, hp, hg, hρ, hb.1, hb.2, fun k hk f => ?_⟩
  have hH := oo_hall_covariance hl ho' hk f
  rw [ooSigma_eq_C] at hH
  rw [two_wDeriv_add_pDeriv (compositionMap η') (ooChi η') _ _ _ _ k f hH
    (oo_weighted_covariance hl ho' hk f)]
  push_cast
  rfl

end SkewPeriodComparison
