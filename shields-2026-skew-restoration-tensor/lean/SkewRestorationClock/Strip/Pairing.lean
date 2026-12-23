/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Pairing.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.ChiFormula
import SkewRestorationClock.Strip.Turned
import SkewRestorationClock.Strip.Deriv
import SkewRestorationClock.Ribbon.Paired

/-!
# The value `α_L` from the reflected strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`): "For a second `V`-port, pair the trial output with the reflected true input.  It gives
`α_L = b_0 [z^{w-s}] U_{(A∘L)^*}`.  For a second `U`-port pair the trial input with the reflected
true output ... `α_L = -b_0 [z^{w-s}] V_{(A∘L)^*}`.  In each case complementary supports kill all
other terms apart from the terminal residual."

With `S = A ∘_ω E`, `U^* = U_{S^*}`, `V^* = H U^*` (`S^*` the half-turn), `σ_0 = b_0`, and `T` the
trial: `chi_pairing` proves `χ_S = σ_0 χ_A(c) ρ_S`, `ρ_S = U^*_{w-s}` if the second port is a
`V`-port and `-V^*_{w-s}` if it is a `U`-port.  Then `α_L = σ_0 ρ_{ω∘cell}` (`chiRatio_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries

theorem coeff_mul_sum_range {K : Type*} [Field K] (f g : K⟦X⟧) (n : ℕ) :
    coeff n (f * g) = ∑ k ∈ Finset.range (n + 1), coeff k f * coeff (n - k) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- `[z^m] (H U^* U) = [z^m] (H U)` for the half-turn: `χ_B = χ_{B^*}` as a pairing. -/
theorem chi_pair {B : Diagram} (hB : IsConnectedSkew B) :
    coeff (span B) (jtSeries * (diagU (rotate B) * diagU B)) =
      coeff (span B) (jtSeries * diagU B) := by
  obtain ⟨hL, h0, hlast⟩ := bdL_facts B
  have := coeff_W_eq_chi hL hlast
  rw [← diagU_rotate hB] at this
  have hsp : Prof.span (cellProfile B).2 = span B := span_cellProfile hB
  have e1 : coeff (span B) (jtSeries * (diagU (rotate B) * diagU B)) =
      coeff (Prof.span (cellProfile B).2) (jtSeries * (diagU (rotate B) * diagU B)) := by
    rw [hsp]
  rw [e1]
  rw [← hsp]
  exact this


theorem mul_aux1 {K : Type*} [Field K] (U Ur H : K⟦X⟧) : U * (H * Ur) = H * (Ur * U) := by ring

theorem mul_aux2 {K : Type*} [Field K] (T Ur H : K⟦X⟧) : T * (H * Ur) = H * T * Ur := by ring

theorem sub_mul_aux {K : Type*} [Field K] (a b c : K) : a * c = b * c - (b - a) * c := by ring

variable {ω : MarkedInner} {s t p : ℕ} {A R : Diagram} {M N : ℕ} {l c : LambdaField⟦X⟧}

/-- The reflected value `ρ_S`: `U^*_{w-s}` for a `V`-port, `-V^*_{w-s}` for a `U`-port. -/
noncomputable def rhoRefl (ω : MarkedInner) (s : ℕ) (S : Diagram) : LambdaField :=
  if xPortLabel ω.case = .X then coeff (ω.width - s) (diagU (rotate S))
  else -coeff (ω.width - s) (jtSeries * diagU (rotate S))

/-- **`χ_{A∘L} = σ_0 χ_A(c) ρ_{A∘L}`** (the pairing of the trial with the reflected strip). -/
theorem chi_pairing (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (hlM : coeff M l = 0) :
    coeff (M * p + ω.width) (jtSeries * diagU (ω.compose A)) =
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) * coeff M (c * l) *
        rhoRefl ω s (ω.compose A) := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hM : 1 ≤ M := by rw [← hspA]; exact Words.span_pos hA
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -, -, hmix, hw0, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨hsp, htp⟩ := phases_lt hω hp hph
  have hw : ω.width < p := by
    have : (ω.width : ℤ) < p := by rw [← hp]; exact hwp
    exact_mod_cast this
  have hsw : s ≤ ω.width := by
    have : (s : ℤ) ≤ ω.width := hs1
    omega
  set S := ω.compose A with hS
  set m := M * p + ω.width with hm
  have hmS : span S = m := hsA
  have hrot : IsConnectedSkew (rotate S) := isConnectedSkew_rotate hC
  have hrotsp : span (rotate S) = m := by rw [span_rotate, hmS]
  have hcw := closedWord_wordX_wordY hC
  rw [hmS] at hcw
  set σ0 := coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) with hσ0
  set χA := coeff M (c * l) with hχA
  set U := diagU S with hU
  set Ur := diagU (rotate S) with hUr
  set T := diagU (ω.compose R) * gridExpand p l with hT
  have hstrip := strip_formula hω hp hf hph hA hR hspA hspR hMN.le hRrow hσ hHc hl0 hlY hlX
  have hMp : M * p ≤ m := by omega
  -- F1, F2: the reflected strip
  have F1 : ∀ k, 1 ≤ k → k ≤ m → wordX S (m - k) = 0 → coeff k Ur = 0 := by
    intro k hk1 hk hx
    refine diagU_eq_zero_of_wordY hrot hk1 (by omega) ?_
    rw [wordY_rotate hC (by omega), hmS]; exact hx
  have F2 : ∀ i, 1 ≤ i → i < m → wordY S (m - i) = 1 → coeff i (jtSeries * Ur) = 0 := by
    intro i hi1 him hy
    have := diagSignal_eq_zero hrot .X (k := i) hi1 (by omega) (by
      simp only [support]
      rw [wordX_rotate hC (by omega), hmS, hy]; norm_num)
    simpa [diagSignal] using this
  have hTe : ∀ i, coeff i (jtSeries * T) =
      coeff i (diagSignal (ω.compose R) .X * gridExpand p l) := by
    intro i; simp only [hT, diagSignal]; ring_nf
  -- F3: values of the trial output at the rows
  have F3 : ∀ i, i ≤ m → (i = m ∨ wordX S i = 1) →
      coeff i (jtSeries * T) = if xPortLabel ω.case = .X ∧ i = M * p + s then σ0 * χA else 0 := by
    intro i hi hx
    by_cases hiM : i < M * p
    · have hx1 : wordX S i = 1 := by
        rcases hx with h | h
        · omega
        · exact h
      rw [hTe, trial_zero hω hp hf hph hA hR hspA hspR hMN.le hRrow hσ hHc hlY hlX .X hiM
        (by simp only [support]; rw [hx1]; norm_num), if_neg (by omega)]
    · obtain ⟨r, rfl⟩ : ∃ r, i = M * p + r := ⟨i - M * p, by omega⟩
      by_cases him : M * p + r = m
      · have hr : r = ω.width := by omega
        subst hr
        have := coeff_HT_last hω hp hf hph hR hspR hMN hRrow hσ hHc hlM
        rw [him] at *
        rw [show jtSeries * T = jtSeries * (diagU (ω.compose R) * gridExpand p l) from rfl, this]
        by_cases hc : xPortLabel ω.case = .X ∧ s = ω.width
        · rw [if_pos hc, if_pos ⟨hc.1, by omega⟩]
        · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, by omega⟩)]
      · have hx1 : wordX S (M * p + r) = 1 := by
          rcases hx with h | h
          · exact absurd h him
          · exact h
        have hr : r < ω.width := by omega
        have := trial_last hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hlM hr.le .X
          (by have := Nat.mul_pos hM hp0; omega) (by simp only [support]; rw [hx1]; norm_num)
        rw [hTe, this]
        have hiff : (Label.X = xPortLabel ω.case ∧ r = s) ↔
            (xPortLabel ω.case = .X ∧ M * p + r = M * p + s) := by
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, by omega⟩
        by_cases hc : Label.X = xPortLabel ω.case ∧ r = s
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
  -- F4: values of the trial input at the holes of the last head
  have F4 : ∀ k, M * p ≤ k → k ≤ m → wordY S k = 0 →
      coeff k T = if xPortLabel ω.case = .Y ∧ k = M * p + s then σ0 * χA else 0 := by
    intro k hk hkm hy
    obtain ⟨r, rfl⟩ : ∃ r, k = M * p + r := ⟨k - M * p, by omega⟩
    have := trial_last hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hlM (r := r) (by omega) .Y
      (by have := Nat.mul_pos hM hp0; omega) (by simpa [support] using hy)
    rw [show diagSignal (ω.compose R) .Y = diagU (ω.compose R) from rfl] at this
    rw [hT, this]
    have hiff : (Label.Y = xPortLabel ω.case ∧ r = s) ↔
        (xPortLabel ω.case = .Y ∧ M * p + r = M * p + s) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, by omega⟩
    by_cases hc : Label.Y = xPortLabel ω.case ∧ r = s
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
  -- the port bit
  have hbit : support (wordX S) (wordY S) (xPortLabel ω.case) (M * p + s) = 0 := by
    have := (compose_signals hω hp hph hA (j := M) (by omega)).2
    rw [this, ← hspA, wordX_span hA]; norm_num
  have hbin : ∀ i, i ≤ m → (wordX S i = 0 ∨ wordX S i = 1) ∧ (wordY S i = 0 ∨ wordY S i = 1) :=
    fun i hi => hcw.binary_le (k := i) hi
  have hmY : wordY S m = 0 := by rw [← hmS]; exact wordY_span hC
  -- (b) the trial output against the reflected input
  have hb : coeff m (jtSeries * T * Ur) =
      if xPortLabel ω.case = .X then σ0 * χA * coeff (ω.width - s) Ur else 0 := by
    rw [coeff_mul_sum_range]
    have hterm : ∀ i ∈ Finset.range (m + 1), ¬ (xPortLabel ω.case = .X ∧ i = M * p + s) →
        coeff i (jtSeries * T) * coeff (m - i) Ur = 0 := by
      intro i hi hcond
      have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
      by_cases hxi : i = m ∨ wordX S i = 1
      · rw [F3 i him hxi, if_neg hcond, zero_mul]
      · push_neg at hxi
        have h0 : wordX S i = 0 := by
          rcases (hbin i him).1 with h | h
          · exact h
          · exact absurd h hxi.2
        rw [F1 (m - i) (by omega) (by omega) (by rw [show m - (m - i) = i by omega]; exact h0),
          mul_zero]
    by_cases hX : xPortLabel ω.case = .X
    · rw [if_pos hX, Finset.sum_eq_single (M * p + s)]
      · have hx0 : (M * p + s = m ∨ wordX S (M * p + s) = 1) := by
          right
          have := hbit
          rw [hX] at this
          simp only [support] at this
          omega
        rw [F3 _ (by omega) hx0, if_pos ⟨hX, rfl⟩, show m - (M * p + s) = ω.width - s by omega]
      · intro i hi hne
        exact hterm i hi (fun h => hne h.2)
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hX]
      exact Finset.sum_eq_zero fun i hi => hterm i hi (fun h => hX h.1)
  -- (e) the difference of the true and trial inputs against the reflected output
  have he : ∑ k ∈ Finset.range (m + 1), (coeff k U - coeff k T) * coeff (m - k) (jtSeries * Ur) =
      if xPortLabel ω.case = .X then 0 else -(σ0 * χA * coeff (ω.width - s) (jtSeries * Ur)) := by
    have hterm : ∀ k ∈ Finset.range (m + 1), ¬ (xPortLabel ω.case = .Y ∧ k = M * p + s) →
        (coeff k U - coeff k T) * coeff (m - k) (jtSeries * Ur) = 0 := by
      intro k hk hcond
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      by_cases hkM : k < M * p
      · rw [hstrip k hkM, sub_self, zero_mul]
      · have hk1 : 1 ≤ k := by have := Nat.mul_pos hM hp0; omega
        by_cases hy : wordY S k = 1
        · have hkne : k ≠ m := fun h => by rw [h] at hy; omega
          rw [F2 (m - k) (by omega) (by omega) (by rw [show m - (m - k) = k by omega]; exact hy),
            mul_zero]
        · have hy0 : wordY S k = 0 := by
            rcases (hbin k hkm).2 with h | h
            · exact h
            · exact absurd h hy
          rw [diagU_eq_zero_of_wordY hC hk1 (by omega) hy0, F4 k (by omega) hkm hy0,
            if_neg hcond]
          simp
    cases hxl : xPortLabel ω.case
    · rw [if_pos rfl]
      exact Finset.sum_eq_zero fun k hk => hterm k hk (fun h => by
        rw [hxl] at h; exact absurd h.1 (by simp))
    · -- the second port is a `Y` port
      rw [if_neg (by simp)]
      rw [Finset.sum_eq_single (M * p + s)]
      · have hy0 : wordY S (M * p + s) = 0 := by
          have := hbit
          rw [hxl] at this
          simpa [support] using this
        have hkm : M * p + s ≤ m := by omega
        rw [diagU_eq_zero_of_wordY hC (by have := Nat.mul_pos hM hp0; omega) (by omega) hy0,
          F4 _ (by omega) hkm hy0, if_pos ⟨hxl, rfl⟩, show m - (M * p + s) = ω.width - s by omega]
        ring
      · intro k hk hne
        exact hterm k hk (fun h => hne h.2)
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
  -- assembly
  have hchi : coeff m (jtSeries * U) = coeff m (jtSeries * (Ur * U)) := by
    have := chi_pair hC
    rw [hmS] at this
    exact this.symm
  have hUV : ∑ k ∈ Finset.range (m + 1), coeff k U * coeff (m - k) (jtSeries * Ur) =
      coeff m (jtSeries * U) := by
    rw [← coeff_mul_sum_range, mul_aux1]
    exact hchi.symm
  have hTV : ∑ k ∈ Finset.range (m + 1), coeff k T * coeff (m - k) (jtSeries * Ur) =
      coeff m (jtSeries * T * Ur) := by
    rw [← coeff_mul_sum_range, mul_aux2]
  have hsplit : ∑ k ∈ Finset.range (m + 1), coeff k T * coeff (m - k) (jtSeries * Ur) =
      ∑ k ∈ Finset.range (m + 1), coeff k U * coeff (m - k) (jtSeries * Ur) -
      ∑ k ∈ Finset.range (m + 1), (coeff k U - coeff k T) * coeff (m - k) (jtSeries * Ur) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => sub_mul_aux _ _ _
  rw [hTV, hUV, he, hb] at hsplit
  unfold rhoRefl
  by_cases hX : xPortLabel ω.case = .X
  · rw [if_pos hX] at hsplit ⊢
    rw [if_pos hX] at hsplit
    linear_combination (-1 : LambdaField) * hsplit
  · rw [if_neg hX] at hsplit ⊢
    rw [if_neg hX] at hsplit
    linear_combination (-1 : LambdaField) * hsplit


/-- **`α_L = σ_0 ρ_{ω ∘ cell}`**: the ratio of `chi_formula` is the reflected pairing of the single
cell. -/
theorem chiRatio_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hN : 1 < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) :
    coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c =
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) * rhoRefl ω s (ω.compose cell1) := by
  have hc1 := coeff_one_c_ne_zero hω hp hf hph hR hspR hN hRrow hσ hHc
  have := chi_pairing hω hp hf hph cell1_connected hR span_cell1 hspR hN hRrow hσ hHc
    (l := 1) (c := c) (by simp) (fun j hj1 hj => by omega)
    (fun j hj hx => by
      have : j = 0 := by omega
      subst this
      simp [cell1, wordX_zero] at hx) (by simp)
  rw [one_mul, mul_one] at this
  rw [div_eq_iff hc1, this]
  ring

end SkewRestorationClock.Strip
