/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Deriv.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Bounds
import SkewRestorationClock.Strip.Turned
import SkewRestorationClock.Strip.Chi
import SkewRestorationClock.Strip.ChiFormula
import SkewRestorationClock.Operators.Chi

/-!
# The derivative of the terminal value along a direction starting at the pitch

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two lifts of the same local input»
(`sec:compensation`, `eq:lifts`): "For a direction `f` starting at or after `p`, the derivative of
the source row monic at `jp + w` is `[z^{jp+w}] 𝓗 Γ_E f`: the gradient needs the row product through
at most `(j-1)p + w < jp`, where `lem:strip` applies."

For a composite `B = A ∘_ω E` of span `m = M p + w` and a derivation `D` with `D H = H f` through
degree `m`, `D χ_B = [z^m] (G_B · H f)` with `G_B = U_B^* U_B` (`derivation_chi_toeplitz`).  If `f`
starts at `p`, only the coefficients of `G_B` below `m - p + 1 ≤ M p` enter, where the strip
formula of the board and of its turn give `G_B ≡ Γ (l' l)(z^p)`, `Γ = γ^* γ` the paired input of
the row strip (`deriv_chi_strip`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries

theorem coeff_mul_agree_below {K : Type*} [Field K] {a a' b b' : K⟦X⟧} {N : ℕ}
    (ha : ∀ n, n < N → coeff n a = coeff n a') (hb : ∀ n, n < N → coeff n b = coeff n b') :
    ∀ n, n < N → coeff n (a * b) = coeff n (a' * b') := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [ha x.1 (by omega), hb x.2 (by omega)]

theorem gridExpand_mul {p : ℕ} (hp : 0 < p) {K : Type*} [Field K] (a b : K⟦X⟧) :
    gridExpand p (a * b) = gridExpand p a * gridExpand p b := by
  rw [gridExpand_eq_expand hp.ne', gridExpand_eq_expand hp.ne', gridExpand_eq_expand hp.ne',
    map_mul]

/-- A series starting at `p` times anything: the coefficient at `m` sees the other factor only
through the degrees `≤ m - p`. -/
theorem coeff_mul_start {K : Type*} [Field K] {a a' f : K⟦X⟧} {p m N : ℕ}
    (hf : ∀ n, n < p → coeff n f = 0) (hm : m < N + p)
    (ha : ∀ n, n < N → coeff n a = coeff n a') : coeff m (a * f) = coeff m (a' * f) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h : x.2 < p
  · rw [hf x.2 h, mul_zero, mul_zero]
  · rw [ha x.1 (by omega)]

/-- The series computation behind `deriv_chi_strip`. -/
theorem deriv_core {p M w m : ℕ} (hp : 0 < p) (hw : w < p) (hm : m = M * p + w)
    {Um Up gm gp Hs f l l' : LambdaField⟦X⟧}
    (hUp : ∀ n, n < M * p → coeff n Up = coeff n (gp * gridExpand p l))
    (hUm : ∀ n, n < M * p → coeff n Um = coeff n (gm * gridExpand p l'))
    (hHs : ∀ n, n ≤ m → coeff n Hs = coeff n (jtSeries * f))
    (hf : ∀ n, n < p → coeff n f = 0) :
    coeff m (Um * Up * Hs) = coeff m (gm * gp * gridExpand p (l' * l) * (jtSeries * f)) := by
  have hHf : ∀ n, n < p → coeff n (jtSeries * f) = 0 := fun n hn => by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hf x.2 (by omega), mul_zero]
  have e1 : coeff m (Um * Up * Hs) = coeff m (Um * Up * (jtSeries * f)) := by
    rw [mul_comm (Um * Up) Hs, mul_comm (Um * Up) (jtSeries * f)]
    exact coeff_mul_agree_below (N := m + 1) (fun n hn => hHs n (by omega)) (fun n _ => rfl) m
      (by omega)
  have e2 : ∀ n, n < M * p → coeff n (Um * Up) =
      coeff n (gm * gridExpand p l' * (gp * gridExpand p l)) :=
    coeff_mul_agree_below hUm hUp
  rw [e1, coeff_mul_start hHf (N := M * p) (by omega) e2]
  congr 1
  rw [gridExpand_mul hp]
  ring

variable {ω : MarkedInner} {p : ℕ}

/-- **`D χ_B = [z^m] (Γ (l' l)(z^p) H f)`.**  `D` is a derivation of `Λ`'s fraction field with
`D H = H f` through the degree `m = M p + w`, and `f` has no terms below `p`; the board and the
turned board of `B = A ∘_ω E` satisfy the strip formulas with `l`, `l'`. -/
theorem deriv_chi_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    {l l' f : LambdaField⟦X⟧} (D : DerOn LambdaField)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l'))
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f))
    (hf : ∀ n, n < p → coeff n f = 0) :
    D (coeff (M * p + ω.width) (jtSeries * diagU (ω.compose A))) =
      coeff (M * p + ω.width)
        (unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R))) jtSeries *
          diagU (ω.compose R) * gridExpand p (l' * l) * (jtSeries * f)) := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hm : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_bd hC, hsA]
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  obtain ⟨hLB, h0, hlast⟩ := bdL_facts (ω.compose A)
  have key := derivation_chi_toeplitz D hLB
  have hD2 : D (coeff (M * p + ω.width) (jtSeries * diagU (ω.compose A))) =
      D (coeff (Prof.span (cellProfile (ω.compose A)).2)
        (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)) := by
    rw [← hm]; rfl
  rw [hD2, key]
  have core := deriv_core (m := Prof.span (cellProfile (ω.compose A)).2) hp0 hw hm hstrip
    hstrip' (fun n hn => hDH n (by omega)) hf
  refine core.trans ?_
  rw [hm]


/-- The paired input `Γ = γ^* γ` of the board `B`. -/
noncomputable def gammaPair (B : Diagram) : LambdaField⟦X⟧ :=
  unitU (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries * diagU B

theorem constantCoeff_gammaPair (B : Diagram) : constantCoeff (gammaPair B) = 1 := by
  obtain ⟨hL, h0, hlast⟩ := bdL_facts B
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  unfold gammaPair
  rw [map_mul, constantCoeff_diagU, constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0'), one_mul]

/-- The terms of `[z^{Mp+w}] (z^{ap} b · L(z^p))` read `b` at `(M - i - a) p + w`: all zero when `b`
has degree at most `w` and `b_w = 0`. -/
theorem coeff_lift_zero {p M a w : ℕ} (hp : 0 < p) (hw : w < p) {b L : LambdaField⟦X⟧}
    (hb : ∀ n, w < n → coeff n b = 0) (hbw : coeff w b = 0) :
    coeff (M * p + w) ((X ^ (a * p) * b) * gridExpand p L) = 0 := by
  rw [coeff_mul_gridExpand hp _ _ M w hw]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hiM : i ≤ M := by have := Finset.mem_range.mp hi; omega
  rw [coeff_X_pow_mul']
  split_ifs with h
  · by_cases hj : (M - i) * p + w - a * p = w
    · rw [hj, hbw, mul_zero]
    · rw [hb _ (by
        have hAM : a ≤ M - i := by
          by_contra hno
          have : (M - i + 1) * p ≤ a * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        have : a * p ≤ (M - i) * p := Nat.mul_le_mul_right p hAM
        omega), mul_zero]
  · rw [mul_zero]

/-- **The strip derivative along a direction with `Γ H f = z^{ap} b ρ(z^p)`.**  For any `f`
with no terms below `p` and `Γ (H f) = z^{ap} b ρ(z^p)` through the degree `M p + w`
(`b` of degree at most `w`, `b_w = 0`, `ρ` arbitrary), every derivation with `D H = H f` through
that degree kills `χ_{A∘L}`. -/
theorem deriv_chi_lift_gen (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    {l l' f ρ : LambdaField⟦X⟧} (D : DerOn LambdaField) {a : ℕ} {b : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0) (hbw : coeff ω.width b = 0)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l'))
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f))
    (hfst : ∀ n, n < p → coeff n f = 0)
    (hΓ : ∀ n, n ≤ M * p + ω.width → coeff n (gammaPair (ω.compose R) * (jtSeries * f)) =
      coeff n (X ^ (a * p) * b * gridExpand p ρ)) :
    D (coeff (M * p + ω.width) (jtSeries * diagU (ω.compose A))) = 0 := by
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  rw [deriv_chi_strip hω hp hf2 (R := R) hA hspA (l := l) (l' := l') (f := f) D hstrip hstrip' hDH
    hfst]
  have e : unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R))) jtSeries *
      diagU (ω.compose R) * gridExpand p (l' * l) * (jtSeries * f) =
      gridExpand p (l' * l) * (gammaPair (ω.compose R) * (jtSeries * f)) := by
    unfold gammaPair; ring
  rw [e, coeff_mul_congr_right (gridExpand p (l' * l)) (b := X ^ (a * p) * b * gridExpand p ρ)
    (fun i hi => hΓ i hi)]
  rw [show gridExpand p (l' * l) * (X ^ (a * p) * b * gridExpand p ρ) =
    (X ^ (a * p) * b) * gridExpand p (ρ * (l' * l)) by simp only [gridExpand_mul hp0]; ring]
  exact coeff_lift_zero hp0 hw hb hbw

/-- **The strip derivative along a direction `f° = z^{ap} b / (H Γ)`** (`eq:lifts`).  Let
`A` be any connected outer of span `M ≥ 1`, with the strip formulas of the board and of its turn
(`l`, `l'`), and let `b` have degree at most `w` with `b_w = 0`.  For every derivation with
`D H = H f°` through the degree `M p + w`, `D χ_{A ∘ L} = 0`: the direction fixes the monic of every
chart through `E`.  The terms of `[z^{Mp+w}] (z^{ap} b (l' l)(z^p))` read `b` at
`(M - i - a) p + w`, which is outside `[0, w)` unless it is `w`, and `b_w = 0`. -/
theorem deriv_chi_lift (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    {l l' : LambdaField⟦X⟧} (D : DerOn LambdaField) {a : ℕ} (ha : 1 ≤ a) {b : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0) (hbw : coeff ω.width b = 0)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l'))
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries *
      (X ^ (a * p) * b * (jtSeries * gammaPair (ω.compose R))⁻¹))) :
    D (coeff (M * p + ω.width) (jtSeries * diagU (ω.compose A))) = 0 := by
  have hp0 : 0 < p := by omega
  set Γ := gammaPair (ω.compose R) with hΓ
  have hΓ0 : constantCoeff (jtSeries * Γ) ≠ 0 := by
    rw [map_mul, constantCoeff_jtSeries, hΓ, constantCoeff_gammaPair]; simp
  set f : LambdaField⟦X⟧ := X ^ (a * p) * b * (jtSeries * Γ)⁻¹ with hf
  have hfst : ∀ n, n < p → coeff n f = 0 := by
    intro n hn
    rw [hf, mul_assoc, coeff_X_pow_mul', if_neg]
    have : p ≤ a * p := Nat.le_mul_of_pos_left p ha
    omega
  refine deriv_chi_lift_gen hω hp hf2 hA hspA D hb hbw hstrip hstrip' hDH hfst
    (ρ := 1) (a := a) (fun n _ => ?_)
  rw [gridExpand_one hp0, mul_one, hf]
  have hinv : (jtSeries * Γ) * (jtSeries * Γ)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hΓ0
  congr 1
  calc Γ * (jtSeries * (X ^ (a * p) * b * (jtSeries * Γ)⁻¹))
      = (X ^ (a * p) * b) * ((jtSeries * Γ) * (jtSeries * Γ)⁻¹) := by ring
    _ = X ^ (a * p) * b := by rw [hinv, mul_one]


/-- **The derivative of the monic of a whole of span `p + w` along `z^p b`.**  For a connected
outer `A` of span `M` and a direction `f = z^p b` with `b` of degree at most `w`,
`D χ_{A ∘ L} = ∑_{i ≤ M} (l' l)_i [z^{(M - 1 - i) p + w}] (H Γ b)` (the strip shapes `l`, `l'` of
the board and its turn).  For `M = 1` (a whole of span `p + w`, the cell of `sec:cell`) the sum
is the single term `[z^w] (H Γ b) = ρ(b)`, so `D χ = 0` for `b ∈ R_0` (`deriv_chi_cell`). -/
theorem deriv_chi_cell (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hspA : span A = 1)
    {l l' : LambdaField⟦X⟧} (D : DerOn LambdaField) {b : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0) (hl0 : coeff 0 l = 1) (hl'0 : coeff 0 l' = 1)
    (hstrip : ∀ n, n < p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l'))
    (hDH : ∀ n, n ≤ p + ω.width →
      coeff n (serD D jtSeries) = coeff n (jtSeries * (X ^ p * b))) :
    D (coeff (1 * p + ω.width) (jtSeries * diagU (ω.compose A))) =
      coeff ω.width (jtSeries * gammaPair (ω.compose R) * b) := by
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have key := deriv_chi_strip hω hp hf2 (R := R) hA (M := 1) hspA (l := l) (l' := l')
    (f := X ^ p * b) D (by simpa using hstrip) (by simpa using hstrip') (by simpa using hDH)
    (fun n hn => by rw [coeff_X_pow_mul', if_neg (by omega)])
  rw [key]
  have e : unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R))) jtSeries *
      diagU (ω.compose R) * gridExpand p (l' * l) * (jtSeries * (X ^ p * b)) =
      X ^ p * (jtSeries * gammaPair (ω.compose R) * b) * gridExpand p (l' * l) := by
    unfold gammaPair; ring
  rw [e, coeff_mul_gridExpand hp0 _ _ 1 ω.width hw, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : coeff ((1 - 0) * p + ω.width) (X ^ p * (jtSeries * gammaPair (ω.compose R) * b)) =
      coeff ω.width (jtSeries * gammaPair (ω.compose R) * b) := by
    have e0 : (1 - 0) * p + ω.width - p = ω.width := by simp
    rw [coeff_X_pow_mul', if_pos (by simp), e0]
  have h2 : coeff ((1 - 1) * p + ω.width)
      (X ^ p * (jtSeries * gammaPair (ω.compose R) * b)) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by simp; omega)]
  have hl : coeff 0 (l' * l) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, hl0, hl'0, one_mul]
  rw [h1, h2, hl]
  ring

end SkewRestorationClock.Strip
