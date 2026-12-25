/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellsSec.Cycle
import SkewExistenceAyb.CellsSec.Periods
import SkewExistenceAyb.Cited.Unconditional
import SkewExistenceAyb.Cited.PortQuotient
import SkewExistenceAyb.Clocks.CapPeriod
import SkewExistenceAyb.Clocks.CapWords
import SkewExistenceAyb.Clocks.CapStatic
import SkewExistenceAyb.Clocks.StripRows
import SkewExistenceAyb.Classification.Products
import SkewExistenceAyb.Boundary.Half

/-!
# The largest pitch of a nonliteral cap pair

The case `P ≠ Z` of `lem:narrow-reference` (`sec:cells`), with the paragraph on the largest pitch
and on the positive grades of `subsec:inner-comparison`.

For a coequal pair `P`, `Z` of span `M` which is not a translate, with the inputs agreeing below
`b` and the opposed lag below `g`, the largest pitch `f` is direct, `M = J f + w` with
`2 τ + f ≤ J f` for the direct lag `τ` (`largest_pitch`), and the measured lists on the opposed
reading give first `g ∣ f` and then `b ∣ f` (`pitch_dvd_step`).  `narrow_nonliteral` closes the
case: a common template at `b`, directly if `f = b`, and from the ordered bounds of
`lem:center-reading`, a hypothesis, if `b < f`.
-/

namespace SkewExistenceAyb.CellComp

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction

variable {P Z : Diagram}

/-- **The largest pitch**, with `eq:center-lag`.  `τ` is the direct lag and `J` the span of the
outer diagrams. -/
structure LargestPitch (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z) (f τ J w : ℕ) :
    Prop where
  two_le : 2 ≤ f
  half : f ≤ span P / 2
  template : CommonTemplate f P Z
  opposed : LagLt hP (isConnectedSkew_rotate hZ) f
  below : ∀ i < τ, uA hP i = uA hZ i
  differ : uA hP τ ≠ uA hZ τ
  dvd : f ∣ τ
  span_eq : span P = J * f + w
  width : w < f
  room : 2 * τ + f ≤ J * f
  outer : 3 ≤ J
  chart : ∃ χ χ' : Chart, χ.IsProperLegal ∧ χ'.IsProperLegal ∧ χ'.ω = χ.ω ∧ χ.IsChartOf P ∧
    χ'.IsChartOf Z ∧ χ.period = f ∧ span χ.D = J ∧ span χ'.D = J
  /-- **The opposed log is neutral at the multiples of the pitch** below the direct lag
  (`eq:static-log`): the outer term vanishes by maximality and the neutral row has no derivative
  from the input `i + w` on. -/
  coarse : ∀ i, 0 < i → f ∣ i → i < τ → ∀ j : ℕ+, i + w ≤ (j : ℕ) →
    dh j (logRow hP (isConnectedSkew_rotate hZ) i) = 0

/-- **The maximum is direct, and `eq:center-lag`.**  A nonliteral coequal pair below the
induction span, whose inputs agree below `g` while the opposed inputs differ below `g`, has a
largest pitch `f` with a common template of `P` and `Z` themselves, direct lag `τ` a multiple of
`f`, and `2 τ + f ≤ J f`. -/
theorem largest_pitch (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (co : cellSchur P = cellSchur Z) (ne : ¬ IsTranslate P Z) {N : ℕ} (hN : span P < N)
    (first : FirstMarkBelow N) {g : ℕ} (agree : ∀ i < g, uA hP i = uA hZ i)
    (opposed : ∃ i < g, uA (isConnectedSkew_rotate hZ) i ≠ uA hP i) :
    ∃ f τ J w, g ≤ τ ∧ LargestPitch hP hZ f τ J w := by
  classical
  have spanPZ : span P = span Z := (coequal_invariants hP hZ co).1
  have notTurn : ¬ IsTranslate (rotate P) Z := by
    intro c
    have c' : IsTranslate P (rotate Z) := by
      obtain ⟨v, hv⟩ := c
      refine ⟨-v, ?_⟩
      rw [hv, rotate_translate_eq, SkewGluing.rotate_rotate]
    obtain ⟨i, -, hi⟩ := opposed
    have e : uA (isConnectedSkew_rotate hZ) = uA hP := by
      refine SkewExistenceAyb.uA_congr (isConnectedSkew_rotate hZ) hP
        (span_rotate.trans spanPZ.symm) fun k hk => ?_
      obtain ⟨t, ht⟩ := c'
      rw [span_rotate, ← spanPZ] at hk
      have w := words_of_isTranslate hP ⟨t, ht⟩ hk
      exact ⟨w.1.symm, w.2.symm⟩
    exact hi (congrFun e i)
  have pair : IsNonrotationPair P Z := ⟨hP, hZ, co, ne, notTurn⟩
  obtain ⟨χ₀, chart₀⟩ := first (span P) hN P Z pair rfl
  obtain ⟨T, hT, f, mem, f2, fle, template, -, lag, dv, -, noOuter⟩ :=
    Cited.maximal pair le_rfl (fun n hn => first n (lt_trans hn hN)) ⟨χ₀, chart₀⟩
  obtain rfl : T = Z := direct_of_lags hP hZ hT agree opposed lag dv mem
  obtain ⟨τ, m, Q, τ0, tau_below, tau_ne, -⟩ :=
    Coequal.pivot_unconditional (F := P) (G := T) (N := span P) ⟨hP, hZ, co, rfl⟩ ne
  have gτ : g ≤ τ := by
    by_contra h
    exact tau_ne (agree τ (by omega))
  have half : 2 * τ < span P := eq_half hP hZ co ne τ0 tau_below tau_ne
  have fτ : f ∣ τ := dv τ (Ne.symm tau_ne) fun j hj => (tau_below j hj).symm
  have fle' : f ≤ τ := Nat.le_of_dvd τ0 fτ
  obtain ⟨χ, E, hχ, hχ', chP, chZ, per, outerco, S, S0, -, signal, lagS, -⟩ :=
    Cited.portQuotientTemplate hP hZ co f2 fle template
  obtain ⟨sP, J2, -, width⟩ := chart_numbers hχ chP per
  have spanE : span E = span χ.D := (coequal_invariants hχ.1 hχ'.1 outerco).1.symm
  have notE : ¬ IsTranslate χ.D E := by
    intro c
    have c' := SkewExistenceAyb.Classification.IsTranslate.compose c
      (show χ.D.Nonempty from hχ.1.2.1) χ.ω
    obtain ⟨t, ht⟩ := chP
    obtain ⟨t', ht'⟩ := chZ
    exact ne (Classification.IsTranslate.trans
      (Classification.IsTranslate.trans (Classification.IsTranslate.symm ⟨t, ht⟩) c') ⟨t', ht'⟩)
  obtain ⟨σ, -, -, σ0, sig_below, sig_ne, -⟩ :=
    Coequal.pivot_unconditional (F := χ.D) (G := E) (N := span χ.D)
      ⟨hχ.1, hχ'.1, outerco, rfl⟩ notE
  have σhalf : 2 * σ < span χ.D := eq_half hχ.1 hχ'.1 outerco notE σ0 sig_below sig_ne
  obtain ⟨Slow, Sne⟩ := lagS σ sig_below sig_ne
  obtain ⟨q, hq⟩ := fτ
  have f0 : 0 < f := by omega
  -- the first difference of `P` and `Z` is `f` times that of the outers
  have qσ : q ≤ σ := by
    have pos : 0 < f * σ := Nat.mul_pos f0 σ0
    have fit : f * σ ≤ span P := by
      have : f * σ ≤ f * span χ.D := Nat.mul_le_mul_left f (by omega)
      rw [sP, Nat.mul_comm (span χ.D)]
      omega
    have value : uA hZ (f * σ) = uA hP (f * σ) + PowerSeries.coeff σ S := by
      rw [signal _ fit, PowerSeries.coeff_mul,
        Finset.sum_eq_add (0, f * σ) (f * σ, 0)]
      · rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, uA_zero,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          show PowerSeries.expand f f0.ne' S = PowerSeries.expand f _ S from rfl,
          PowerSeries.constantCoeff_expand, S0, one_mul, mul_one]
      · simp [Prod.ext_iff]
        omega
      · rintro ⟨i, j⟩ hij ⟨h0, h1⟩
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        have i0 : i ≠ 0 := fun c => h0 (by simp [c] at hij ⊢; omega)
        have iN : i < f * σ := by
          have : i ≠ f * σ := fun c => h1 (by simp [c] at hij ⊢; omega)
          omega
        have zero : PowerSeries.coeff i (PowerSeries.expand f (by omega) S) = 0 := by
          by_cases d : f ∣ i
          · obtain ⟨k, rfl⟩ := d
            have k0 : 0 < k := Nat.pos_of_ne_zero fun c => i0 (by rw [c, mul_zero])
            rw [PowerSeries.coeff_expand_mul]
            exact Slow k k0 (Nat.lt_of_mul_lt_mul_left iN)
          · exact PowerSeries.coeff_expand_of_not_dvd _ _ _ d
        rw [zero, zero_mul]
      · exact fun h => absurd (by simp) h
      · exact fun h => absurd (by simp) h
    have : τ ≤ f * σ := by
      by_contra h
      push Not at h
      rw [← tau_below _ h] at value
      exact Sne (left_eq_add.1 value)
    rw [hq] at this
    exact Nat.le_of_mul_le_mul_left this f0
  have room : 2 * τ + f ≤ span χ.D * f := by
    have : 2 * q + 1 ≤ span χ.D := by omega
    calc 2 * τ + f = (2 * q + 1) * f := by rw [hq]; ring
      _ ≤ span χ.D * f := Nat.mul_le_mul_right f this
  refine ⟨f, τ, span χ.D, χ.ω.width, gτ, f2, fle, template, lag, tau_below, tau_ne, ⟨q, hq⟩, sP,
    width, room, ?_, ⟨χ, ⟨E, χ.ω⟩, hχ, hχ', rfl, chP, chZ, per, rfl, spanE⟩, ?_⟩
  · by_contra h
    have : span χ.D * f ≤ 2 * f := Nat.mul_le_mul_right f (by omega)
    omega
  -- the coarse rows
  intro i i0 fi iτ j hj
  obtain ⟨m, rfl⟩ := fi
  have m0 : 0 < m := Nat.pos_of_ne_zero fun c => by rw [c, mul_zero] at i0; omega
  have mq : m < q := by
    rw [hq] at iτ
    exact Nat.lt_of_mul_lt_mul_left iτ
  have ET : IsConnectedSkew E := hχ'.1
  -- the outers agree with the turned outer through `m`
  have outers : ∀ k ≤ m, uA (isConnectedSkew_rotate ET) k = uA hχ.1 k := by
    by_contra hcon
    push Not at hcon
    obtain ⟨k, km, kne⟩ := hcon
    have agreeD : ∀ l < q, uA hχ.1 l = uA ET l := fun l hl => sig_below l (by omega)
    have oppD : ∃ l < q, uA (isConnectedSkew_rotate ET) l ≠ uA hχ.1 l := ⟨k, by omega, kne⟩
    have notTurnD : ¬ IsTranslate (rotate χ.D) E := by
      intro c
      have c' : IsTranslate χ.D (rotate E) := by
        obtain ⟨v, hv⟩ := c
        refine ⟨-v, ?_⟩
        rw [hv, rotate_translate_eq, SkewGluing.rotate_rotate]
      have e : uA (isConnectedSkew_rotate ET) = uA hχ.1 := by
        refine SkewExistenceAyb.uA_congr (isConnectedSkew_rotate ET) hχ.1
          (span_rotate.trans spanE) fun l hl => ?_
        obtain ⟨t, ht⟩ := c'
        rw [span_rotate, spanE] at hl
        have w := words_of_isTranslate hχ.1 ⟨t, ht⟩ hl
        exact ⟨w.1.symm, w.2.symm⟩
      exact kne (congrFun e k)
    have pairD : IsNonrotationPair χ.D E := ⟨hχ.1, ET, outerco, notE, notTurnD⟩
    have JN : span χ.D < span P := by
      have : span χ.D * 2 ≤ span χ.D * f := Nat.mul_le_mul_left _ f2
      omega
    have chartD := first (span χ.D) (lt_trans JN hN) χ.D E pairD rfl
    obtain ⟨T₂, hT₂, f₂, mem₂, g2, ghalf, temp₂, -, lag₂, dv₂, -, -⟩ :=
      Cited.maximal pairD le_rfl (fun n hn => first n (by omega)) chartD
    have e := direct_of_lags hχ.1 ET hT₂ agreeD oppD lag₂ dv₂ mem₂
    rw [e] at temp₂
    exact noOuter χ ⟨E, χ.ω⟩ hχ hχ' rfl chP chZ per f₂ g2 ghalf temp₂
  have mJ : m < span χ.D := by omega
  have hC : IsConnectedSkew (χ.ω.compose (SkewGluing.rotate E)) :=
    hχ.2.2.2.isConnectedSkew_compose (isConnectedSkew_rotate ET)
  have small : m * f < span P := by
    have : (m + 1) * f ≤ span χ.D * f := Nat.mul_le_mul_right f mJ
    rw [add_mul, one_mul] at this
    omega
  have ag := inputs_agree_of_outers hP hχ hχ' outerco chP per hC small outers
  have zero := logRow_eq_zero hP hC (i := m * f) fun l hl => ag l hl
  have split : logRow hP (isConnectedSkew_rotate hZ) (m * f)
      = logRow hC (isConnectedSkew_rotate hZ) (m * f) := by
    unfold logRow at zero ⊢
    linear_combination zero
  rw [mul_comm f m] at hj ⊢
  rw [split]
  -- the turn of `Z` is the composite through the turned inner
  set R := SkewGluing.rotate E with hRd
  have hR : IsConnectedSkew R := isConnectedSkew_rotate ET
  have hg' : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hχ.2.2.2
  have hC' := hg'.isConnectedSkew_compose hR
  obtain ⟨v, hv⟩ := chZ
  have eB : IsTranslate (χ.ω.rotate.compose R) (SkewGluing.rotate T) := by
    refine ⟨-v, ?_⟩
    rw [hv, Chart.parent, hRd, MarkedInner.rotate_compose ET.2.1 χ.ω,
      SkewGluing.rotate_translate_eq]
  have eu : uA (isConnectedSkew_rotate hZ) = uA hC' := by
    have sp : span (χ.ω.rotate.compose R) = span (SkewGluing.rotate T) := by
      obtain ⟨w, hw⟩ := eB
      rw [hw, SkewGluing.span_translate]
    exact (SkewExistenceAyb.uA_congr hC' (isConnectedSkew_rotate hZ) sp
      fun _ h => words_of_isTranslate hC' eB h).symm
  have ez : logRow hC (isConnectedSkew_rotate hZ) (m * f) = logRow hC hC' (m * f) := by
    have : uS (isConnectedSkew_rotate hZ) = uS hC' := by unfold uS; rw [eu]
    unfold logRow
    rw [Clocks.StripRows.zlog_eq_zl (isConnectedSkew_rotate hZ),
      Clocks.StripRows.zlog_eq_zl hC', this]
  rw [ez]
  have mR : m < span R := by
    rw [hRd, span_rotate, spanE]
    exact mJ
  exact Clocks.StripRows.neutral hχ.2.2.2 per f2 hR m0 mR hC hC' j hj

end SkewExistenceAyb.CellComp
