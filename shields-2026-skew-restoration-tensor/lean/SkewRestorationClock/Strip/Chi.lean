/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Chi.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.LastHead
import SkewRestorationClock.Operators.Diagram

/-!
# The value `χ_{A ∘ L} = α_L χ_A(c)` and the correction on the last head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`, `eq:strip`): `χ_{A∘L} = α_L χ_A(c)`, "The correction to the displayed trial input on
the final head is `z^{mp} χ_A(c)` times a low vector."

Setting of `Strip.Formula`: a legal mark `ω` of pitch `p`, a connected outer `A` of span `M`, a
row outer `R` of span `N > M`, the coarse letters `c_i = σ_i / σ_0` from the second port of the row
strip, and a coarse input `l` (`l(0) = 1`, `l_M = 0`, supported on the column flags of `A`, `c l`
vanishing on the row flags).  Write `T_A = γ l(z^p)`, `γ = U_{R ∘ L}`, and `χ_A(c) = [z^M] c l`.

* `signal_of_correction`: `T_A + ε` is the signal `U_{A∘L}` through the span as soon as the
  correction `ε` vanishes below `M p` and cancels the values of `T_A` at the holes of the last head;
* `trial_last` (`Strip.LastHead`): those values are `σ_0 χ_A(c)` at the second port and zero at
  every other hole, for every outer `A`;
* `coeff_HT_last`: the terminal value `[z^m] H T_A` is `σ_0 χ_A(c)` or `0`, by the same cases.

`Strip.ChiFormula` compares `A` with the single cell: the correction is
`(χ_A(c) / c_1) z^{(M-1)p} D` with `D = U_{ω ∘ cell} - γ` (`strip_last_head`), and
`χ_{A ∘ L} = (χ_{cell ∘ L} / c_1) χ_A(c)` (`chi_formula`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

theorem gridExpand_one {p : ℕ} (hp : 0 < p) : gridExpand p (1 : LambdaField⟦X⟧) = 1 := by
  ext n
  by_cases h : n = 0
  · subst h; simp [gridExpand]
  · rw [coeff_one, if_neg h]
    simp only [gridExpand, coeff_mk]
    split_ifs with hd
    · obtain ⟨q, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ hp, coeff_one, if_neg]
      rintro rfl
      simp at h
    · rfl

/-- The terminal coefficient of the strip of a connected diagram is nonzero: `χ_B ≠ 0`. -/
theorem chi_ne_zero {B : Diagram} (hB : IsConnectedSkew B) :
    coeff (span B) (jtSeries * diagU B) ≠ 0 := by
  have h := Prof.borderChi_properPaddedInverse_ne_zero (cellProfile B).2
  rw [borderChi_eq_coeff] at h
  have hsp : Prof.span (cellProfile B).2 = span B := span_cellProfile hB
  intro h0
  apply h
  have : coeff (Prof.span (cellProfile B).2) (jtSeries * diagU B) = 0 := by rw [hsp]; exact h0
  exact this

/-- The terminal row position of the row strip carries `σ_j` or a hole: `[z^{jp+w}] V_R`. -/
theorem nu_formula (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) :
    coeff (j * p + ω.width) (jtSeries * diagU (ω.compose R)) =
      if xPortLabel ω.case = .X ∧ s = ω.width then
        coeff (j * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) else 0 := by
  have hp0 : 0 < p := by omega
  have hC' := hω.isConnectedSkew_compose hR
  have hsR := span_compose_nat hω hp hR
  rw [hspR] at hsR
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -, -, hmix, hw0, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  have hw : ω.width < p := by
    have : (ω.width : ℤ) < p := by rw [← hp]; exact hwp
    exact_mod_cast this
  by_cases hc : xPortLabel ω.case = .X ∧ s = ω.width
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := hc
    rw [h1, h2]
    rfl
  · rw [if_neg hc]
    have hjp : (j + 1) * p ≤ N * p := Nat.mul_le_mul_right p hjN
    rw [Nat.add_mul, Nat.one_mul] at hjp
    have hjpos : 1 ≤ j * p := Nat.mul_pos hj1 hp0
    have hsup : support (wordX (ω.compose R)) (wordY (ω.compose R)) .X (j * p + ω.width) = 0 := by
      by_cases hy : yPortLabel ω.case = .X ∧ t = ω.width
      · have := (compose_signals hω hp hph hR (j := j) (by omega)).1
        obtain ⟨h1, h2⟩ := hy
        rw [h1, h2] at this
        rw [this]
        exact hRrow j hj1 (by omega)
      · have hport : (Label.X, ω.width) ∉ portSlots ω.case s t := by
          rw [portSlots_eq_labels]
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
          exact ⟨fun hh => hy ⟨hh.1.symm, hh.2.symm⟩, fun hh => hc ⟨hh.1.symm, hh.2.symm⟩⟩
        have hmod : (j * p + ω.width) % p = ω.width := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
        have hmod' : (N * p + ω.width) % p = ω.width := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
        have hcls := support_compose_class hω hp hf hph hR (k := j * p + ω.width)
          (k' := span (ω.compose R)) (by omega) le_rfl (by rw [hsR, hmod, hmod'])
          .X (by rw [hmod]; exact hport)
        rw [hcls]
        simp only [support]
        rw [wordX_span hC']
        norm_num
    exact diagSignal_eq_zero hC' .X (by omega) (by omega) hsup


/-- **`[z^m] (H T_A)` for the trial `T_A = γ l(z^p)`**: `σ_0 χ_A(c)` when the second port is the
terminal row of the heads (`xPortLabel = X`, `s = w`), and `0` otherwise. -/
theorem coeff_HT_last (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {R : Diagram} (hR : IsConnectedSkew R) {M N : ℕ} (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l c : LambdaField⟦X⟧}
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hlM : coeff M l = 0) :
    coeff (M * p + ω.width) (jtSeries * (diagU (ω.compose R) * gridExpand p l)) =
      if xPortLabel ω.case = .X ∧ s = ω.width then
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) * coeff M (c * l) else 0 := by
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := by
    obtain ⟨-, -, -, -, -, hwp⟩ := MarkedInner.HasPhases.facts hω hph
    have : (ω.width : ℤ) < p := by rw [← hp]; exact hwp
    exact_mod_cast this
  have e : jtSeries * (diagU (ω.compose R) * gridExpand p l) =
      (jtSeries * diagU (ω.compose R)) * gridExpand p l := by ring
  rw [e, coeff_mul_gridExpand hp0 _ l M ω.width hw]
  have hcl : coeff M (c * l) = ∑ i ∈ Finset.range (M + 1), coeff i l * coeff (M - i) c := by
    rw [mul_comm c l, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a l * coeff b c) M]
  rw [hcl]
  by_cases hc : xPortLabel ω.case = .X ∧ s = ω.width
  · rw [if_pos hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiM : i ≤ M := by have := Finset.mem_range.mp hi; omega
    rcases hiM.eq_or_lt with rfl | hlt
    · rw [hlM]; simp
    · have hν := nu_formula hω hp hf hph hR hspR hRrow (j := M - i) (by omega) (by omega)
      rw [if_pos hc] at hν
      have hj : (M - i) * p + ω.width = (M - i) * p + ω.width := rfl
      rw [hν]
      have := hHc (M - i)
      have hσ' : coeff ((M - i) * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) =
          coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) * coeff (M - i) c := by
        rw [this]; field_simp
      rw [hσ']; ring
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiM : i ≤ M := by have := Finset.mem_range.mp hi; omega
    rcases hiM.eq_or_lt with rfl | hlt
    · rw [hlM]; simp
    · have hν := nu_formula hω hp hf hph hR hspR hRrow (j := M - i) (by omega) (by omega)
      rw [if_neg hc] at hν
      rw [hν, mul_zero]


/-- The one-cell diagram, the outer of span `1`. -/
def cell1 : Diagram := skewOf [1] []

theorem cell1_connected : IsConnectedSkew cell1 := by unfold cell1; decide +kernel

theorem span_cell1 : span cell1 = 1 := by unfold cell1; decide +kernel

/-- **The last head of `A ∘_ω E` and that of the single cell have the same support labels**:
`support (A ∘ E) ℓ (M p + r) = support (cell ∘ E) ℓ (p + r)` for `r ≤ w`. -/
theorem support_last_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M) {r : ℕ}
    (hr : r ≤ ω.width) (ℓ : Label) :
    support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ (M * p + r) =
      support (wordX (ω.compose cell1)) (wordY (ω.compose cell1)) ℓ (p + r) := by
  have hp0 : 0 < p := by omega
  have hsA := span_compose_nat hω hp hA
  have hs1 := span_compose_nat hω hp cell1_connected
  rw [hspA] at hsA
  rw [span_cell1] at hs1
  have hM : 1 ≤ M := by rw [← hspA]; exact Words.span_pos hA
  obtain ⟨⟨hs0, hs1', ht0, ht1⟩, -, -, hmix, hw0, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  have hw : ω.width < p := by
    have : (ω.width : ℤ) < p := by rw [← hp]; exact hwp
    exact_mod_cast this
  have hMp : 1 * p ≤ M * p := Nat.mul_le_mul_right p hM
  by_cases hy : ℓ = yPortLabel ω.case ∧ r = t
  · obtain ⟨rfl, rfl⟩ := hy
    rw [(compose_signals hω hp hph hA (j := M) (by omega)).1,
      show p + r = 1 * p + r by ring,
      (compose_signals hω hp hph cell1_connected (j := 1) (by rw [span_cell1])).1,
      ← hspA, wordY_span hA, ← span_cell1, wordY_span cell1_connected]
  · by_cases hx : ℓ = xPortLabel ω.case ∧ r = s
    · obtain ⟨rfl, rfl⟩ := hx
      rw [(compose_signals hω hp hph hA (j := M) (by omega)).2,
        show p + r = 1 * p + r by ring,
        (compose_signals hω hp hph cell1_connected (j := 1) (by rw [span_cell1])).2,
        ← hspA, wordX_span hA, ← span_cell1, wordX_span cell1_connected]
    · have hport : (ℓ, r) ∉ portSlots ω.case s t := by
        rw [portSlots_eq_labels]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun hh => hy hh, fun hh => hx hh⟩
      have hmod1 : (p + r) % p = r := by
        rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (M * p + r) % p = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hfix := support_compose_fixed_last hω hp hf hph cell1_connected hA
        (by rw [span_cell1, hspA]; exact hM) (k := p + r) (by omega) ℓ (by rw [hmod1]; exact hport)
      have hcls := support_compose_class hω hp hf hph hA (k := M * p + r) (k' := p + r) (by omega)
        (by omega) (hmod2.trans hmod1.symm) ℓ (by rw [hmod2]; exact hport)
      rw [hcls, hfix]


section Correction

variable {A R : Diagram} {M N : ℕ} {l c : LambdaField⟦X⟧}

/-- **A corrected trial is the signal.**  Let `ε` vanish below `M p` together with `H ε`, and cancel
the values of the trial `T_A = γ l(z^p)` at the holes of the last head of `A ∘_ω E`.  Then
`T_A + ε` has the coefficients of `U_{A ∘ L}` through the span. -/
theorem signal_of_correction (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (ε : LambdaField⟦X⟧)
    (hE0 : ∀ n, n < M * p → coeff n ε = 0)
    (hE1 : ∀ n, n < M * p → coeff n (jtSeries * ε) = 0)
    (hEY : ∀ r, r ≤ ω.width →
      support (wordX (ω.compose A)) (wordY (ω.compose A)) .Y (M * p + r) = 0 →
      coeff (M * p + r) ε = -coeff (M * p + r) (diagU (ω.compose R) * gridExpand p l))
    (hEX : ∀ r, r < ω.width →
      support (wordX (ω.compose A)) (wordY (ω.compose A)) .X (M * p + r) = 0 →
      coeff (M * p + r) (jtSeries * ε) =
        -coeff (M * p + r) (jtSeries * (diagU (ω.compose R) * gridExpand p l))) :
    ∀ k, k ≤ span (ω.compose A) →
      coeff k (diagU (ω.compose A)) = coeff k (diagU (ω.compose R) * gridExpand p l + ε) := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hM : 1 ≤ M := by rw [← hspA]; exact Words.span_pos hA
  have hMp : 1 ≤ M * p := Nat.mul_pos hM hp0
  have trial0 := fun (ℓ : Label) (k : ℕ) (hk : k < M * p)
      (h : support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ k = 0) =>
    trial_zero hω hp hf hph hA hR hspA hspR hMN.le hRrow hσ hHc hlY hlX ℓ hk h
  refine diagU_unique hC (v := diagU (ω.compose R) * gridExpand p l + ε) ?_ ?_ ?_
  · have hg : constantCoeff (gridExpand p l) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [gridExpand, hl0]
    rw [map_add, hE0 0 hMp, add_zero, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_diagU, hg, one_mul]
  · intro k hk1 hk hy
    rw [hsA] at hk
    rw [map_add]
    by_cases hkM : k < M * p
    · have := trial0 .Y k hkM (by simpa [support] using hy)
      simp only [diagSignal] at this
      rw [this, hE0 k hkM, add_zero]
    · obtain ⟨r, rfl⟩ : ∃ r, k = M * p + r := ⟨k - M * p, by omega⟩
      rw [hEY r (by omega) (by simpa [support] using hy)]
      ring
  · intro i hi hx
    rw [hsA] at hi
    rw [mul_add, map_add]
    by_cases hiM : i < M * p
    · have := trial0 .X i hiM (by simp [support, hx])
      simp only [diagSignal] at this
      rw [show jtSeries * (diagU (ω.compose R) * gridExpand p l) =
        jtSeries * diagU (ω.compose R) * gridExpand p l by ring, this, hE1 i hiM, add_zero]
    · obtain ⟨r, rfl⟩ : ∃ r, i = M * p + r := ⟨i - M * p, by omega⟩
      rw [hEX r (by omega) (by simp [support, hx])]
      ring

end Correction

end SkewRestorationClock.Strip
