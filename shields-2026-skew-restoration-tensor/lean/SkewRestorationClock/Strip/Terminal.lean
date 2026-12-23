/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Terminal.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.DirC
import SkewRestorationClock.Strip.Pairing

/-!
# The derivative of the signal on the last head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two lifts of the same local input»
(`lem:free-action`): "an incident child has strip derivative by `eq:strip`, even at its terminal by
the vanishing correction and fixed monic."

For a derivation `D` with `D H = H f` through the span, `f` starting at `p`, that fixes `σ_0` and
`χ_A(c)`, the signal `U_{A∘L}` and the trial `T = γ l(z^p)` have the same derivative through the
span (`deriv_signal_eq_trial`): the difference `δ = ∂U - ∂T` satisfies the homogeneous strip
conditions (the values of `T` at the holes are the constants `σ_0 χ_A(c)` or `0`, so `D` kills them;
`(∂H)(U - T)` vanishes through the span because `U - T` starts at `M p` and `∂H` at `p`).
Hence the correction `κ z^{(M-1)p} D_1` of `strip_last_head` is fixed by `D`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries

variable {ω : MarkedInner} {s t p : ℕ} {A R : Diagram} {M N : ℕ} {l c : LambdaField⟦X⟧}

/-- **`D U_{A∘L} = D T` through the span.** -/
theorem derOn_map_zero' {K : Type*} [Field K] (D : DerOn K) : D 0 = 0 := map_zero D

theorem deriv_signal_eq_trial (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (hlM : coeff M l = 0)
    (D : DerOn LambdaField) {f : LambdaField⟦X⟧}
    (hDσ : D (coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) = 0)
    (hDχ : D (coeff M (c * l)) = 0)
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f))
    (hfs : ∀ n, n < p → coeff n f = 0) :
    ∀ k, k ≤ M * p + ω.width →
      coeff k (serD D (diagU (ω.compose A))) =
        coeff k (serD D (diagU (ω.compose R) * gridExpand p l)) := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hM : 1 ≤ M := by rw [← hspA]; exact Words.span_pos hA
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -, -, hmix, hw0, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  have hw : ω.width < p := by
    have : (ω.width : ℤ) < p := by rw [← hp]; exact hwp
    exact_mod_cast this
  set S := ω.compose A with hS
  set m := M * p + ω.width with hm
  have hmS : span S = m := hsA
  have hcw := closedWord_wordX_wordY hC
  rw [hmS] at hcw
  set σ0 := coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) with hσ0
  set χA := coeff M (c * l) with hχA
  set U := diagU S with hU
  set T := diagU (ω.compose R) * gridExpand p l with hT
  have hstrip := strip_formula hω hp hf hph hA hR hspA hspR hMN.le hRrow hσ hHc hl0 hlY hlX
  have hDσχ : D (σ0 * χA) = 0 := by rw [derOn_mul, hDσ, hDχ]; simp
  have hTe : ∀ i, coeff i (jtSeries * T) =
      coeff i (diagSignal (ω.compose R) .X * gridExpand p l) := by
    intro i; simp only [hT, diagSignal]; ring_nf
  have hMp : M * p ≤ m := by omega
  -- values of the trial at the holes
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
  have F3 : ∀ i, i < m → wordX S i = 1 →
      coeff i (jtSeries * T) = if xPortLabel ω.case = .X ∧ i = M * p + s then σ0 * χA else 0 := by
    intro i hi hx1
    by_cases hiM : i < M * p
    · rw [hTe, trial_zero hω hp hf hph hA hR hspA hspR hMN.le hRrow hσ hHc hlY hlX .X hiM
        (by simp only [support]; rw [hx1]; norm_num), if_neg (by omega)]
    · obtain ⟨r, rfl⟩ : ∃ r, i = M * p + r := ⟨i - M * p, by omega⟩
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
  have hDite : ∀ (P : Prop) [Decidable P], D (if P then σ0 * χA else 0) = 0 := by
    intro P _
    split_ifs
    · exact hDσχ
    · exact derOn_map_zero' D
  -- the homogeneous system for `δ`
  set δ := serD D U - serD D T with hδ
  have hT0 : coeff 0 T = 1 := by
    have : constantCoeff (gridExpand p l) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [gridExpand, hl0]
    rw [coeff_zero_eq_constantCoeff_apply, hT, map_mul, constantCoeff_diagU, this, one_mul]
  have hsub : ∀ b, b < M * p → coeff b (U - T) = 0 := fun b hb => by
    rw [map_sub, hstrip b hb, sub_self]
  have hHfU : ∀ i, i ≤ m → coeff i (serD D jtSeries * (U - T)) = 0 := by
    intro i hi
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hxa : x.1 < p
    · rw [hDH x.1 (by omega), coeff_mul]
      rw [Finset.sum_eq_zero, zero_mul]
      intro y hy
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
      rw [hfs y.2 (by omega), mul_zero]
    · rw [hsub x.2 (by omega), mul_zero]
  have key := diagU_unique hC (v := U + δ) ?_ ?_ ?_
  · intro k hk
    have := key k (by omega)
    rw [map_add] at this
    have h2 : coeff k δ = 0 := by linear_combination -this
    rw [hδ, map_sub] at h2
    exact sub_eq_zero.mp h2
  · rw [map_add, hδ, map_sub, coeff_serD, coeff_serD, coeff_zero_diagU, hT0]; simp
  · intro k hk1 hk hy
    rw [map_add, hδ, map_sub, coeff_serD, coeff_serD,
      diagU_eq_zero_of_wordY hC hk1 (by omega) hy, map_zero, zero_add, zero_sub, neg_eq_zero]
    by_cases hkM : k < M * p
    · have h := trial_zero hω hp hf hph hA hR hspA hspR hMN.le hRrow hσ hHc hlY hlX .Y hkM
        (by simpa [support] using hy)
      have h' : coeff k T = 0 := by simpa [diagSignal, hT] using h
      rw [h']
      exact derOn_map_zero' D
    · rw [F4 k (by omega) (by omega) hy]
      exact hDite _
  · intro i hi hx
    have hx1 := hx
    have hrow : coeff i (jtSeries * U) = 0 := by
      have := diagSignal_eq_zero hC .X (k := i)
        (by
          rcases Nat.eq_zero_or_pos i with rfl | h
          · exact absurd hx (by simp [wordX_zero])
          · exact h) (by omega) (by simp [support, hx])
      simpa [diagSignal] using this
    have e1 : coeff i (jtSeries * (U + δ)) = coeff i (jtSeries * U) + coeff i (jtSeries * δ) := by
      rw [mul_add, map_add]
    have hDU : coeff i (jtSeries * serD D U) = - coeff i (serD D jtSeries * U) := by
      have := congrArg (coeff i) (serD_mul D jtSeries U)
      rw [map_add, coeff_serD, hrow, derOn_map_zero' D] at this
      linear_combination (-1 : LambdaField) * this
    have hDT : coeff i (jtSeries * serD D T) = - coeff i (serD D jtSeries * T) := by
      have := congrArg (coeff i) (serD_mul D jtSeries T)
      rw [map_add, coeff_serD, F3 i (by omega) hx1] at this
      rw [hDite] at this
      linear_combination (-1 : LambdaField) * this
    rw [e1, hrow, zero_add, hδ, mul_sub, map_sub, hDU, hDT]
    have := hHfU i (by omega)
    rw [mul_sub, map_sub] at this
    linear_combination -this


/-- **The logarithmic derivative of the signal on the last head.**  Through the span,
`U⁻¹ ∂U = T⁻¹ ∂T - κ E U'⁻¹ (T⁻¹ ∂T)` with `T = γ l(z^p)`, `E = z^{(M-1)p} (U_{ω∘cell} - γ)`,
`κ = χ_A(c)/c_1` and `U' = T + κ E`: the trial's logarithmic derivative plus a term proportional
to `κ = χ_A(c) / c_1`, which vanishes with the monic `χ_A(c)`. -/
theorem dlog_terminal (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (hlM : coeff M l = 0)
    (D : DerOn LambdaField) {f : LambdaField⟦X⟧}
    (hDσ : D (coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) = 0)
    (hDχ : D (coeff M (c * l)) = 0)
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f))
    (hfs : ∀ n, n < p → coeff n f = 0) :
    ∀ n, n ≤ M * p + ω.width →
      coeff n ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) =
        coeff n ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
            serD D (diagU (ω.compose R) * gridExpand p l)) -
          (coeff M (c * l) / coeff 1 c) * coeff n
            (((X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R))) *
              (diagU (ω.compose R) * gridExpand p l +
                PowerSeries.C (coeff M (c * l) / coeff 1 c) *
                  (X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R))))⁻¹) *
              ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
                serD D (diagU (ω.compose R) * gridExpand p l))) := by
  intro n hn
  have hC := hω.isConnectedSkew_compose hA
  have hlast := strip_last_head hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX hlM
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hdT := deriv_signal_eq_trial hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX hlM
    D hDσ hDχ hDH hfs
  set T := diagU (ω.compose R) * gridExpand p l with hT
  set E := X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R)) with hE
  set κ := coeff M (c * l) / coeff 1 c with hκ
  set U' := T + PowerSeries.C κ * E with hU'
  have hU0 : constantCoeff (diagU (ω.compose A)) = 1 := constantCoeff_diagU _
  have hU'0 : constantCoeff U' ≠ 0 := by
    have := hlast 0 (by omega)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hU0] at this
    rw [← this]; exact one_ne_zero
  have hT0 : constantCoeff T ≠ 0 := by
    have : constantCoeff (gridExpand p l) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [gridExpand, hl0]
    rw [hT, map_mul, constantCoeff_diagU, this]; simp
  have hUU' : ∀ k, k ≤ M * p + ω.width → coeff k (diagU (ω.compose A)) = coeff k U' :=
    fun k hk => hlast k (by omega)
  have step1 : coeff n ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) =
      coeff n (U'⁻¹ * serD D T) :=
    coeff_mul_agree_below (N := M * p + ω.width + 1)
      (fun k hk => coeff_inv_congr (m := M * p + ω.width) (by rw [hU0]; exact one_ne_zero) hU'0
        (fun j hj => hUU' j hj) k (by omega))
      (fun k hk => hdT k (by omega)) n (by omega)
  rw [step1]
  have h1 : U' * U'⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hU'0
  have h2 : T * T⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hT0
  have hid : U'⁻¹ * serD D T = T⁻¹ * serD D T -
      PowerSeries.C κ * (E * U'⁻¹ * (T⁻¹ * serD D T)) := by
    have hCE : PowerSeries.C κ * E = U' - T := by rw [hU']; ring
    linear_combination (T⁻¹ * serD D T) * h1 - (U'⁻¹ * serD D T) * h2 -
      (T⁻¹ * serD D T * U'⁻¹) * hCE
  rw [hid, map_sub, coeff_C_mul]

end SkewRestorationClock.Strip
