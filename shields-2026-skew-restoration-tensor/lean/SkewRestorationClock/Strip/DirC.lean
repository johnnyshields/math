/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/DirC.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.RowOuter
import SkewRestorationClock.Strip.DlogEnd

/-!
# The coarse letters are fixed by the lifts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two lifts of the same local input»
(`eq:lifts`): "These directions therefore fix the monic of every corresponding chart through `E` by
`eq:strip`.  ... The low scalar `α_E` is fixed."

For the direction `f° = z^{ap} b / (H Γ_E)` (`b_w = 0`) every derivation `D` with `D H = H f°`
kills `α_L` (`alpha_low`: `D h_i = 0` for `i ≤ w`) and the terminal value `χ_{ω ∘ row_j}` of the
row of `j` cells (`deriv_chi_lift`).  Since `χ_{ω ∘ row_j} = α_L c_j` (`chi_formula`),
`D c_j = 0` for `1 ≤ j < N` (`deriv_c_zero`).  Then `D` kills the coarse signal `l` of any outer
and `(l⁻¹ ∂l)_a = 0` (`coeff_dlog_zero_of_coeff`), the missing first-row condition of
`dlog_source_end`; `dlog_source_end_dir` assembles the source-end derivative.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries Matrix

/-- A direction starting at `a p` has `D h_i = 0` below `a p`. -/
theorem deriv_low_of_direction {p a w N : ℕ} (hw : w < p) (ha : 1 ≤ a) (hN : 0 < N * p)
    (D : DerOn LambdaField) (f : LambdaField⟦X⟧) (hf : ∀ n, n < a * p → coeff n f = 0)
    (hDH : ∀ n, n < N * p + w → coeff n (serD D jtSeries) = coeff n (jtSeries * f)) :
    ∀ i ≤ w, D (coeff i jtSeries) = 0 := by
  intro i hi
  have h := hDH i (by omega)
  rw [coeff_serD] at h
  rw [h, coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have : p ≤ a * p := Nat.le_mul_of_pos_left p ha
  rw [hf x.2 (by omega), mul_zero]

variable {ω : MarkedInner} {s t s' t' p : ℕ} {R : Diagram} {N : ℕ} {c c' : LambdaField⟦X⟧}

/-- **The coarse letters are fixed by the lifts.** -/
theorem deriv_c_zero (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) (hph : ω.HasPhases s t)
    (hph' : ω.rotate.HasPhases s' t')
    (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hσ' : coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i c' = coeff (i * p + s')
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    (D : DerOn LambdaField) {a : ℕ} (ha : 1 ≤ a) {b f ρ : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0) (hbw : coeff ω.width b = 0)
    (hf : ∀ n, n < a * p → coeff n f = 0)
    (hDH : ∀ n, n < N * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f))
    (hΓ : ∀ n, n < N * p + ω.width → coeff n (gammaPair (ω.compose R) * (jtSeries * f)) =
      coeff n (X ^ (a * p) * b * gridExpand p ρ)) :
    ∀ j, 1 ≤ j → j < N → D (coeff j c) = 0 := by
  intro j hj1 hjN
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hjpos : 0 < j := hj1
  set A := rowOuter j hjpos with hAdef
  have hA := rowOuter_connected j hjpos
  have hspA := span_rowOuter j hjpos
  have hAY := wordY_rowOuter j hjpos
  have hAX := wordX_rowOuter j hjpos
  have hN1 : 1 < N := by omega
  -- the strip formulas with `l = l' = 1`
  have hstrip := strip_formula hω hp hf2 hph hA hR hspA hspR hjN.le hRrow (l := 1) (Hc := c) hσ hHc
    (by simp) (fun i hi1 hi hy => by rw [coeff_one, if_neg (by omega)])
    (fun i hi hx => by rw [hAX i hi] at hx; omega)
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have hAr : IsConnectedSkew (rotate A) := isConnectedSkew_rotate hA
  have hstrip' := strip_formula_turned hω hp hf2 hph' hA hR hspA hspR hjN.le hRrow (l := 1)
    (Hc := c') hσ' hHc' (by simp)
    (fun i hi1 hi hy => by rw [coeff_one, if_neg (by omega)])
    (fun i hi hx => by
      rw [wordX_rotate hA (by omega), hspA, hAY _ (by omega)] at hx
      omega)
  have hNp : 0 < N * p := Nat.mul_pos (by omega) hp0
  have hD0 := deriv_low_of_direction hw ha hNp D f hf hDH
  -- `D χ = 0`
  have hjb : j * p + ω.width < N * p + ω.width := by
    have : (j + 1) * p ≤ N * p := Nat.mul_le_mul_right p hjN
    rw [Nat.add_mul] at this
    omega
  have hf1 : ∀ n, n < p → coeff n f = 0 := fun n hn => hf n (by
    have : p ≤ a * p := Nat.le_mul_of_pos_left p ha
    omega)
  have hdchi := deriv_chi_lift_gen hω hp hf2 hA hspA (R := R) D hb hbw
    hstrip hstrip' (fun n hn => hDH n (by omega)) hf1 (ρ := ρ) (a := a)
    (fun n hn => hΓ n (by omega))
  -- `χ = α c_j`
  obtain ⟨hc1, hχ1, hchi⟩ := chi_formula hω hp hf2 hph hA hR hspA hspR hjN hRrow hσ hHc
    (l := 1) (by simp) (fun i hi1 hi hy => by rw [coeff_one, if_neg (by omega)])
    (fun i hi hx => by rw [hAX i hi] at hx; omega) (by rw [coeff_one, if_neg (by omega)])
  rw [mul_one] at hchi
  have hα0 := alpha_low hω hp hf2 hph hR hspR hN1 hRrow hσ hHc D hD0
  rw [hchi, derOn_mul, hα0] at hdchi
  set α := coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c with hα
  have hαne : α ≠ 0 := div_ne_zero hχ1 hc1
  have : α * D (coeff j c) = 0 := by simpa using hdchi
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hαne
  · exact h


/-- `(l⁻¹ ∂l)_a = 0` when `D` kills the coefficients of `l` through `a`. -/
theorem coeff_dlog_zero_of_coeff {l : LambdaField⟦X⟧} (D : DerOn LambdaField) {a : ℕ}
    (h : ∀ k ≤ a, D (coeff k l) = 0) : coeff a (l⁻¹ * serD D l) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [coeff_serD, h x.2 (by omega), mul_zero]

variable {A : Diagram} {M : ℕ}

/-- **The source ends on a head** (`lem:free-action`, `hL`, `hR`).  For the direction
`f° = z^{ap} b / (H Γ_E)` and the source end `A ∘_ω E` (`a < M < N`, strip formula with the coarse
input `l = 1 - L_c H_c`), the logarithmic derivative of `U_{A∘L}` on the head degrees `a p + j` is
`-(P_R[J, J] x)_j`: the head block of the row strip applied to the head of `f°`. -/
theorem dlog_source_end_dir (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p)
    (hph : ω.HasPhases s t) (hph' : ω.rotate.HasPhases s' t')
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hσ' : coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i c' = coeff (i * p + s')
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    {Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
      (Finset.univ.image (Prof.properCol (cellProfile A).2))
      (Finset.univ.image (Prof.properRow (cellProfile A).2)))
    (D : DerOn LambdaField) {a : ℕ} (ha : 1 ≤ a) (haM : a < M) {b f ρ : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0) (hbw : coeff ω.width b = 0)
    (hf : ∀ n, n < a * p → coeff n f = 0)
    (hD : IsVariation D (Prof.span (cellProfile (ω.compose R)).2) jtSeries f)
    (hΓ : ∀ n, n < N * p + ω.width → coeff n (gammaPair (ω.compose R) * (jtSeries * f)) =
      coeff n (X ^ (a * p) * b * gridExpand p ρ))
    (j : Fin (ω.width + 1)) :
    coeff (a * p + (j : ℕ)) ((unitU (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
        jtSeries)⁻¹ * serD D (unitU (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
        jtSeries)) =
      -(Operators.blk (projOp (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
          jtSeries) (a * p) (a * p) (ω.width + 1) *ᵥ
        fun i : Fin (ω.width + 1) => coeff (a * p + (i : ℕ)) f) j := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hC' := hω.isConnectedSkew_compose hR
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  rw [hspA] at hsA
  rw [hspR] at hsR
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hm₂ : Prof.span (cellProfile (ω.compose R)).2 = N * p + ω.width := by
    rw [span_bd hC', hsR]
  have hDH : ∀ n, n < N * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f) :=
    fun n hn => hD n (by rw [hm₂]; exact hn)
  have hdc := deriv_c_zero hω hp hf2 hph hph' hR hspR hRrow hσ hHc hσ' hHc' D ha hb hbw hf hDH hΓ
  have hc0 : coeff 0 c = 1 := by
    rw [hHc 0, zero_mul, zero_add]; exact div_self hσ
  have hDc : ∀ k ≤ M, D (coeff k c) = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hc0, derOn_map_one D]
    · exact hdc k hk1 (by omega)
  have hspP : Prof.span (cellProfile A).2 = M := by rw [span_cellProfile hA, hspA]
  have hlD := deriv_unitU_coarse (cellProfile A).2 hLc D (fun i hi => hDc i (by omega))
  have hl0 : coeff 0 (unitU (Prof.span (cellProfile A).2) Lc c) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_unitU _ _ (hLc.row_eq_zero 0 (Prof.properPadded_zero_notMem _))
  have hstrip := strip_formula_unitU hω hp hf2 hph hA hR hspA hspR hMN.le hRrow hσ hHc hLc
  obtain ⟨hL₁, h₀₁, hlast₁⟩ := bdL_facts (ω.compose A)
  obtain ⟨hL₂, h₀₂, hlast₂⟩ := bdL_facts (ω.compose R)
  have hcut := isCut_row_head hω hp hf2 hR hspR hRrow (j := a) (by omega)
  have hMp : (a + 1) * p ≤ M * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt haM)
  rw [Nat.add_mul, Nat.one_mul] at hMp
  have hNa : a * p + ω.width < M * p := by omega
  have hwin : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    have : a * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
    rw [hm₂]; omega
  refine dlog_source_end h₀₁ h₀₂ hL₁ hL₂ hlast₂ hp0 hl0 (N := M * p) (a := a) (w := ω.width)
    (fun n hn => hstrip n hn) hD hw hNa hwin ?_ hf j ?_
  · rw [← Nat.add_assoc]; exact hcut
  · intro _
    refine coeff_dlog_zero_of_coeff D fun k hk => hlD k (by omega)


/-- **`D χ_A(c) = 0` for every outer.**  If `D` kills the coarse letters `c_0, …, c_M` (`M` the span
of the outer `A`), it kills `χ_A(c) = [z^M] (c · l)`, `l = U_A(c)` the coarse input.  (Here `l`
is built from a padded inverse of the proper coarse square; `χ_A(c)` is a rational function of
`c_1, …, c_M`.) -/
theorem deriv_chi_coarse {n : ℕ} (P : Profile n) {Hc : LambdaField⟦X⟧}
    {Lc : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span P) Hc) Lc (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P)))
    (D : DerOn LambdaField) (hD : ∀ i ≤ Prof.span P, D (coeff i Hc) = 0) :
    D (coeff (Prof.span P) (Hc * unitU (Prof.span P) Lc Hc)) = 0 :=
  deriv_coeff_mul_low D hD (deriv_unitU_coarse P hLc D hD) (Prof.span P) le_rfl

end SkewRestorationClock.Strip
