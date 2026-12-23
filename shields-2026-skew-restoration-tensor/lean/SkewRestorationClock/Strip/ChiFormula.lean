/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/ChiFormula.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Chi
import SkewRestorationClock.Strip.Formula

/-!
# `χ_{A ∘ L} = α_L χ_A(c)` and the correction on the final head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`, `eq:strip`): "`χ_{A∘L} = α_L χ_A(c)`, where `α_L ≠ 0`" and "The correction to the
displayed trial input on the final head is `z^{mp} χ_A(c)` times a low vector."

The setting is that of `Strip.Chi`.  Let `S₁ = ω ∘ cell` and `D = U_{S₁} - γ`, supported on
`[p, p + w]` by `strip_formula`.  The coarse series satisfies `c_1 ≠ 0` (`coeff_one_c_ne_zero`:
otherwise the trial of the cell is its signal, and `χ_{S₁} = 0`).  With
`κ = χ_A(c) / c_1`, `χ_A(c) = [z^M] c l`:

* `strip_last_head`: `U_{A∘L} = γ l(z^p) + κ z^{(M-1)p} D` through the span;
* `chi_formula`: `χ_{A∘L} = (χ_{S₁} / c_1) χ_A(c)`, with `χ_{S₁} / c_1 ≠ 0` the same for every
  outer `A`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino PowerSeries

variable {ω : MarkedInner} {s t p : ℕ} {R : Diagram} {N : ℕ} {c : LambdaField⟦X⟧}

theorem coeff_mul_congr_right {a b : LambdaField⟦X⟧} (H : LambdaField⟦X⟧) {n : ℕ}
    (h : ∀ i, i ≤ n → coeff i a = coeff i b) : coeff n (H * a) = coeff n (H * b) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.2 (by omega)]

/-- The data of the one-cell outer: `l = 1`. -/
theorem cell1_data (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hN : 1 < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) :
    (∀ n, n < p → coeff n (diagU (ω.compose cell1)) = coeff n (diagU (ω.compose R))) := by
  have hp0 : 0 < p := by omega
  have := strip_formula hω hp hf hph cell1_connected hR (m := 1) span_cell1 hspR hN.le hRrow
    (l := 1) (Hc := c) hσ hHc (by simp) (fun j hj1 hj => by omega)
    (fun j hj hx => by
      have : j = 0 := by omega
      subst this
      simp [cell1, wordX_zero] at hx)
  intro n hn
  have := this n (by omega)
  rw [gridExpand_one hp0, mul_one] at this
  exact this

variable {A : Diagram} {M : ℕ} {l : LambdaField⟦X⟧}

/-- **`c_1 ≠ 0`, `χ_{S₁} ≠ 0` and the correction.**  See the module header. -/
theorem coeff_one_c_ne_zero (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hR : IsConnectedSkew R) (hspR : span R = N) (hN : 1 < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) :
    coeff 1 c ≠ 0 := by
  intro hc1
  have hp0 : 0 < p := by omega
  have hC1 := hω.isConnectedSkew_compose cell1_connected
  have hs1 := span_compose_nat hω hp cell1_connected
  rw [span_cell1] at hs1
  have hw : ω.width < p := by
    obtain ⟨-, -, -, -, -, hwp⟩ := MarkedInner.HasPhases.facts hω hph
    have : (ω.width : ℤ) < p := by rw [← hp]; exact hwp
    exact_mod_cast this
  have hcc : coeff 1 (c * (1 : LambdaField⟦X⟧)) = 0 := by rw [mul_one]; exact hc1
  have key := signal_of_correction hω hp hf hph cell1_connected hR span_cell1 hspR hN hRrow hσ hHc
    (l := 1) (by simp) (fun j hj1 hj => by omega)
    (fun j hj hx => by
      have : j = 0 := by omega
      subst this
      simp [cell1, wordX_zero] at hx) 0 (fun n hn => by simp)
    (fun n hn => by simp)
    (fun r hr h => by
      rw [map_zero] at *
      have := trial_last hω hp hf hph cell1_connected hR (M := 1) (N := N) span_cell1 hspR hN hRrow
        hσ hHc (l := 1) (by simp) hr .Y (by omega) h
      simp only [diagSignal] at this
      rw [this, hcc]; simp)
    (fun r hr h => by
      have := trial_last hω hp hf hph cell1_connected hR (M := 1) (N := N) span_cell1 hspR hN hRrow
        hσ hHc (l := 1) (by simp) hr.le .X (by omega) h
      simp only [diagSignal] at this
      rw [mul_zero, map_zero]
      rw [show jtSeries * (diagU (ω.compose R) * gridExpand p 1) =
        jtSeries * diagU (ω.compose R) * gridExpand p 1 by ring, this, hcc]
      simp)
  have hχ := chi_ne_zero hC1
  apply hχ
  rw [span_compose_nat hω hp cell1_connected, span_cell1] at *
  have h2 : coeff (1 * p + ω.width) (jtSeries * diagU (ω.compose cell1)) =
      coeff (1 * p + ω.width) (jtSeries * (diagU (ω.compose R) * gridExpand p 1 + 0)) :=
    coeff_mul_congr_right jtSeries (fun i hi => key i (by omega))
  rw [add_zero] at h2
  rw [h2, coeff_HT_last hω hp hf hph hR hspR hN hRrow hσ hHc (l := 1) (by simp)]
  rw [hcc]
  simp


/-- **The correction on the final head.**  `U_{A∘L} = γ l(z^p) + κ z^{(M-1)p} D` through the span,
`κ = χ_A(c) / c_1`, `D = U_{ω ∘ cell} - γ`. -/
theorem strip_last_head (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (hlM : coeff M l = 0) :
    ∀ k, k ≤ span (ω.compose A) →
      coeff k (diagU (ω.compose A)) = coeff k (diagU (ω.compose R) * gridExpand p l +
        PowerSeries.C (coeff M (c * l) / coeff 1 c) * (X ^ ((M - 1) * p) *
          (diagU (ω.compose cell1) - diagU (ω.compose R)))) := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hC1 := hω.isConnectedSkew_compose cell1_connected
  have hsA := span_compose_nat hω hp hA
  have hs1 := span_compose_nat hω hp cell1_connected
  rw [hspA] at hsA
  rw [span_cell1] at hs1
  have hM : 1 ≤ M := by rw [← hspA]; exact Words.span_pos hA
  have hN1 : 1 < N := by omega
  have hw : ω.width < p := by
    obtain ⟨-, -, -, -, -, hwp⟩ := MarkedInner.HasPhases.facts hω hph
    have : (ω.width : ℤ) < p := by rw [← hp]; exact hwp
    exact_mod_cast this
  have hc1 := coeff_one_c_ne_zero hω hp hf hph hR hspR hN1 hRrow hσ hHc
  have hD := cell1_data hω hp hf hph hR hspR hN1 hRrow hσ hHc
  set κ : LambdaField := coeff M (c * l) / coeff 1 c with hκ
  have hκc : κ * coeff 1 c = coeff M (c * l) := by rw [hκ]; field_simp
  set D1 : LambdaField⟦X⟧ := diagU (ω.compose cell1) - diagU (ω.compose R) with hD1
  have hD1z : ∀ n, n < p → coeff n D1 = 0 := fun n hn => by
    rw [hD1, map_sub, hD n hn, sub_self]
  have hHD1 : ∀ n, n < p → coeff n (jtSeries * D1) = 0 := fun n hn => by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hD1z x.2 (by omega), mul_zero]
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hMm : (M' + 1 - 1) * p = M' * p := by simp
  rw [hMm]
  have hMp : (M' + 1) * p = M' * p + p := by rw [Nat.add_mul, Nat.one_mul]
  have hεc : ∀ n, coeff n (PowerSeries.C κ * (X ^ (M' * p) * D1)) =
      κ * (if M' * p ≤ n then coeff (n - M' * p) D1 else 0) := fun n => by
    rw [coeff_C_mul, coeff_X_pow_mul']
  have hεH : ∀ n, coeff n (jtSeries * (PowerSeries.C κ * (X ^ (M' * p) * D1))) =
      κ * (if M' * p ≤ n then coeff (n - M' * p) (jtSeries * D1) else 0) := fun n => by
    rw [show jtSeries * (PowerSeries.C κ * (X ^ (M' * p) * D1)) =
      PowerSeries.C κ * (X ^ (M' * p) * (jtSeries * D1)) by ring, coeff_C_mul, coeff_X_pow_mul']
  refine signal_of_correction hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX
    (PowerSeries.C κ * (X ^ (M' * p) * D1)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [hεc]
    split_ifs with h
    · rw [hD1z _ (by omega), mul_zero]
    · rw [mul_zero]
  · intro n hn
    rw [hεH]
    split_ifs with h
    · rw [hHD1 _ (by omega), mul_zero]
    · rw [mul_zero]
  · intro r hr hhole
    have hsup := support_last_eq hω hp hf hph hA hspA hr .Y
    rw [hhole] at hsup
    have hy1 : wordY (ω.compose cell1) (p + r) = 0 := by simpa [support] using hsup.symm
    have hD1r : coeff (p + r) D1 = - coeff (p + r) (diagU (ω.compose R)) := by
      rw [hD1, map_sub, diagU_eq_zero_of_wordY hC1 (by omega) (by omega) hy1, zero_sub]
    have hA' := trial_last hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hlM hr .Y (by nlinarith)
      hhole
    have hB' := trial_last hω hp hf hph cell1_connected hR (M := 1) (N := N) span_cell1 hspR hN1
      hRrow hσ hHc (l := 1) (by simp) hr .Y (by nlinarith) (by rw [one_mul]; exact hsup.symm)
    simp only [diagSignal] at hA' hB'
    rw [gridExpand_one hp0, mul_one, one_mul] at hB'
    rw [hεc, if_pos (by omega), hA']
    rw [show (M' + 1) * p + r - M' * p = p + r by rw [hMp]; omega, hD1r, hB']
    split_ifs with hcond
    · rw [mul_one] at *
      rw [← hκc]; ring
    · simp
  · intro r hr hhole
    have hsup := support_last_eq hω hp hf hph hA hspA hr.le .X
    rw [hhole] at hsup
    have hx1 : wordX (ω.compose cell1) (p + r) = 1 := by simp [support] at hsup; omega
    have hD1r : coeff (p + r) (jtSeries * D1) =
        - coeff (p + r) (jtSeries * diagU (ω.compose R)) := by
      rw [hD1, mul_sub, map_sub]
      have := diagSignal_eq_zero hC1 .X (k := p + r) (by omega) (by omega)
        (by simp [support, hx1])
      simp only [diagSignal] at this
      rw [this, zero_sub]
    have hA' := trial_last hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hlM hr.le .X (by nlinarith)
      hhole
    have hB' := trial_last hω hp hf hph cell1_connected hR (M := 1) (N := N) span_cell1 hspR hN1
      hRrow hσ hHc (l := 1) (by simp) hr.le .X (by nlinarith) (by rw [one_mul]; exact hsup.symm)
    simp only [diagSignal] at hA' hB'
    rw [gridExpand_one hp0, mul_one, one_mul] at hB'
    rw [hMp] at hA'
    rw [hεH, if_pos (by omega)]
    rw [show (M' + 1) * p + r - M' * p = p + r by rw [hMp]; omega, hD1r]
    rw [show jtSeries * (diagU (ω.compose R) * gridExpand p l) =
      jtSeries * diagU (ω.compose R) * gridExpand p l by ring, hMp, hA', hB']
    split_ifs with hcond
    · rw [mul_one] at *
      rw [← hκc]; ring
    · simp


/-- **`eq:strip`, second display: `χ_{A∘L} = α_L χ_A(c)`.**  With `χ_{S₁} = [z^{p+w}] V_{ω ∘ cell}`
the terminal value of the single cell, `α_L = χ_{S₁} / c_1` is nonzero and the same for every
outer `A`. -/
theorem chi_formula (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (hlM : coeff M l = 0) :
    coeff 1 c ≠ 0 ∧
      coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) ≠ 0 ∧
      coeff (M * p + ω.width) (jtSeries * diagU (ω.compose A)) =
        (coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c) *
          coeff M (c * l) := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hC1 := hω.isConnectedSkew_compose cell1_connected
  have hsA := span_compose_nat hω hp hA
  have hs1 := span_compose_nat hω hp cell1_connected
  rw [hspA] at hsA
  rw [span_cell1] at hs1
  have hM : 1 ≤ M := by rw [← hspA]; exact Words.span_pos hA
  have hN1 : 1 < N := by omega
  have hc1 := coeff_one_c_ne_zero hω hp hf hph hR hspR hN1 hRrow hσ hHc
  have hχ1 : coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) ≠ 0 := by
    have := chi_ne_zero hC1
    rwa [hs1, one_mul] at this
  refine ⟨hc1, hχ1, ?_⟩
  have key := strip_last_head hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX hlM
  set κ : LambdaField := coeff M (c * l) / coeff 1 c with hκ
  have hκc : κ * coeff 1 c = coeff M (c * l) := by rw [hκ]; field_simp
  set D1 : LambdaField⟦X⟧ := diagU (ω.compose cell1) - diagU (ω.compose R) with hD1
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hMm : (M' + 1 - 1) * p = M' * p := by simp
  have hMp : (M' + 1) * p = M' * p + p := by rw [Nat.add_mul, Nat.one_mul]
  rw [hMm] at key
  have h1 : coeff ((M' + 1) * p + ω.width) (jtSeries * diagU (ω.compose A)) =
      coeff ((M' + 1) * p + ω.width) (jtSeries * (diagU (ω.compose R) * gridExpand p l +
        PowerSeries.C κ * (X ^ (M' * p) * D1))) :=
    coeff_mul_congr_right jtSeries (fun i hi => key i (by omega))
  rw [h1, mul_add, map_add]
  have hT := coeff_HT_last hω hp hf hph hR hspR hMN hRrow hσ hHc hlM
  have hT1 := coeff_HT_last hω hp hf hph hR hspR hN1 hRrow hσ hHc (M := 1) (l := 1) (by simp)
  have hE : coeff ((M' + 1) * p + ω.width)
      (jtSeries * (PowerSeries.C κ * (X ^ (M' * p) * D1))) =
      κ * (coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) -
        coeff (1 * p + ω.width) (jtSeries * (diagU (ω.compose R) * gridExpand p 1))) := by
    rw [show jtSeries * (PowerSeries.C κ * (X ^ (M' * p) * D1)) =
      PowerSeries.C κ * (X ^ (M' * p) * (jtSeries * D1)) by ring, coeff_C_mul, coeff_X_pow_mul',
      if_pos (by rw [hMp]; omega), show (M' + 1) * p + ω.width - M' * p = p + ω.width by
        rw [hMp]; omega, hD1, mul_sub, map_sub, gridExpand_one hp0, mul_one, one_mul]
  rw [hE, hT, hT1]
  split_ifs with hcond
  · rw [mul_one, ← hκc]
    field_simp
    ring
  · rw [← hκc]
    field_simp
    ring

end SkewRestorationClock.Strip
