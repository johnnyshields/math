/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Rows.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Formula
import SkewRestorationClock.Ribbon.Paired
import SkewRestorationClock.Ribbon.Letters
import SkewRestorationClock.Domino.PeriodMotion

/-!
# Rows of the projection of a composite strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`, second paragraph): "Every nongrid row of `P` below `mp` agrees with the corresponding
strip row", from "logarithmic differentiation of `eq:strip` gives the row agreement since the
coarse term contributes only at multiples of `p`".

For a connected diagram `B`, `diagP B = M_{1/U} L M_V` is the projection of its proper padded
inverse.  A derivation `D` with `D H = H f` through degree `span B` gives
`(P f)_n = -[z^n] (U⁻¹ ∂_D U)` (`diagP_apply_variation`).  If `U_{A ∘ L}` agrees with `γ l(z^p)`
below `m p` (`strip_formula`), then below `m p` the logarithmic derivatives of the composite and of
the row strip differ by that of `l(z^p)`, a series in `z^p` (`coeff_logDeriv_gridExpand`).  Hence
the rows `n < m p` with `p ∤ n` of `P_{A ∘ L}` and `P_{R ∘ L}` agree on every positive-order
direction (`row_agreement_variation`, `row_entry_agreement`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries

/-- The projection `P = M_{1/U} L M_V` of the strip of a connected diagram. -/
noncomputable def diagP (B : Diagram) :
    Matrix (Fin (Prof.span (cellProfile B).2 + 1)) (Fin (Prof.span (cellProfile B).2 + 1))
      LambdaField :=
  projOp (Prof.span (cellProfile B).2) (Prof.properPaddedInverse (cellProfile B).2) jtSeries

section Expand

variable {K : Type*} [Field K]

theorem derOn_map_one (D : DerOn K) : D 1 = 0 := Derivation.map_one_eq_zero D

/-- The logarithmic derivative of `l(z^p)` is a series in `z^p`: its coefficient at `n` vanishes
unless `p ∣ n`. -/
theorem coeff_logDeriv_gridExpand {p : ℕ} (hp : 0 < p) (D : DerOn K) {l : K⟦X⟧}
    (hl : constantCoeff l ≠ 0) {n : ℕ} (hn : ¬ p ∣ n) :
    coeff n ((gridExpand p l)⁻¹ * serD D (gridExpand p l)) = 0 := by
  have hp' : p ≠ 0 := hp.ne'
  have hE : gridExpand p l = PowerSeries.expand p hp' l := gridExpand_eq_expand hp' l
  rw [hE]
  have hinv : (PowerSeries.expand p hp' l)⁻¹ = PowerSeries.expand p hp' l⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simpa using hl), ← map_mul,
      PowerSeries.inv_mul_cancel l hl, map_one]
  have hD : serD D (PowerSeries.expand p hp' l) = PowerSeries.expand p hp' (serD D l) := by
    ext k
    rw [coeff_serD, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs with h
    · rw [coeff_serD]
    · exact map_zero D
  rw [hinv, hD, ← map_mul, PowerSeries.coeff_expand_of_not_dvd p hp' _ hn]

end Expand

section LogDeriv

variable {K : Type*} [Field K]

/-- The logarithmic derivative of `U` agrees below `N` with that of `γ` at the degrees not divisible
by `p`, when `U` agrees with `γ l(z^p)` below `N`. -/
theorem coeff_logDeriv_of_gridExpand {p : ℕ} (hp : 0 < p) (D : DerOn K) {U γ l : K⟦X⟧} {N : ℕ}
    (hU : constantCoeff U ≠ 0) (hγ : constantCoeff γ ≠ 0) (hl : constantCoeff l ≠ 0)
    (hstrip : ∀ n, n < N → coeff n U = coeff n (γ * gridExpand p l)) {i : ℕ} (hi : i < N)
    (hnp : ¬ p ∣ i) : coeff i (U⁻¹ * serD D U) = coeff i (γ⁻¹ * serD D γ) := by
  have hlp : constantCoeff (gridExpand p l) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [gridExpand] using hl
  have hcong := coeff_logDeriv_congr (m := N - 1) D (G := U) (G' := γ * gridExpand p l) hU
    (by rw [map_mul]; exact mul_ne_zero hγ hlp) (fun j hj => hstrip j (by omega)) i (by omega)
  rw [hcong, logDeriv_mul D hγ hlp, map_add, coeff_logDeriv_gridExpand hp D hl hnp, add_zero]

end LogDeriv

variable {B : Diagram}

/-- **`(P f)_n = -[z^n] (U⁻¹ ∂_D U)`** for the strip of a connected diagram and a variation `D` of
`H` along `f` through degree `span B`. -/
theorem diagP_apply_variation (hB : IsConnectedSkew B) (D : DerOn LambdaField)
    {f : LambdaField⟦X⟧} (hD : IsVariation D (span B) jtSeries f) {n : ℕ} (hn : n ≤ span B) :
    coeff n (stripPf (Prof.span (cellProfile B).2) (Prof.properPaddedInverse (cellProfile B).2)
      jtSeries (diagU B) f) = -coeff n ((diagU B)⁻¹ * serD D (diagU B)) := by
  have hspan : Prof.span (cellProfile B).2 = span B := span_cellProfile hB
  have hL := Prof.isPaddedInverse_properPaddedInverse (cellProfile B).2
  have hS := isStripSignal_smul_unitU hL (Prof.properPadded_zero_notMem (cellProfile B).2)
    (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  have hD' : IsVariation D (Prof.span (cellProfile B).2) jtSeries f := by
    rw [hspan]; exact hD
  have key := strip_log_derivative D hL (Prof.properPadded_last_notMem (cellProfile B).2) hD' hS n
    (by omega)
  have h1 : constantCoeff (unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries) = 1 := constantCoeff_diagU B
  rw [h1, derOn_map_one D, zero_div, map_zero, sub_zero] at key
  have := congrArg Neg.neg key
  rw [neg_neg] at this
  exact this.symm


/-- The entry `(i, k)` of the projection of the strip of `B`, zero outside the matrix. -/
noncomputable def entryP (B : Diagram) (i k : ℕ) : LambdaField :=
  if h : i < Prof.span (cellProfile B).2 + 1 ∧ k < Prof.span (cellProfile B).2 + 1 then
    diagP B ⟨i, h.1⟩ ⟨k, h.2⟩ else 0

theorem coeff_stripPf_X_pow {K : Type*} [Field K] {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H u : K⟦X⟧) (i k : Fin (m + 1)) :
    coeff (i : ℕ) (stripPf m L H u ((X : K⟦X⟧) ^ (k : ℕ))) = projOpOf L H u i k := by
  rw [stripPf, coeff_ofVec_fin, coeffVec_X_pow]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

variable {ω : MarkedInner} {s t p : ℕ}

/-- **Row agreement, on a variation.**  Suppose `U_{A ∘ L}` agrees with `γ l(z^p)` below `m p`,
where `γ = U_{R ∘ L}`, `R` a connected outer of span `N ≥ m`, and `l(0) = 1`.  For a derivation
`D` with `D H = H f` through the span of the row strip, the rows `i < m p` with `p ∤ i` of `P f`
agree for `A ∘_ω E` and for `R ∘_ω E`. -/
theorem row_agreement_variation (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {m N : ℕ}
    (hspA : span A = m) (hspR : span R = N) (hmN : m ≤ N) {l : LambdaField⟦X⟧}
    (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < m * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (D : DerOn LambdaField) {f : LambdaField⟦X⟧}
    (hD : IsVariation D (span (ω.compose R)) jtSeries f) {i : ℕ} (hi : i < m * p)
    (hnp : ¬ p ∣ i) :
    coeff i (stripPf (Prof.span (cellProfile (ω.compose A)).2)
        (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) jtSeries
        (diagU (ω.compose A)) f) =
      coeff i (stripPf (Prof.span (cellProfile (ω.compose R)).2)
        (Prof.properPaddedInverse (cellProfile (ω.compose R)).2) jtSeries
        (diagU (ω.compose R)) f) := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hC' := hω.isConnectedSkew_compose hR
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  have hNm := Nat.mul_le_mul_right p hmN
  rw [hspA] at hsA
  rw [hspR] at hsR
  have hDS : IsVariation D (span (ω.compose A)) jtSeries f := fun n hn =>
    hD n (by omega)
  have h1 := diagP_apply_variation hC D hDS (n := i) (by omega)
  have h2 := diagP_apply_variation hC' D hD (n := i) (by omega)
  have hl : constantCoeff l ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hl0]; exact one_ne_zero
  have key := coeff_logDeriv_of_gridExpand hp0 D (N := m * p)
    (U := diagU (ω.compose A)) (γ := diagU (ω.compose R))
    (by rw [constantCoeff_diagU]; exact one_ne_zero)
    (by rw [constantCoeff_diagU]; exact one_ne_zero) hl hstrip hi hnp
  rw [h1, h2, key]

/-- **Row agreement of the entries.**  Under the hypotheses of `row_agreement_variation`, the
entries `(i, k)` of `P_{A ∘ L}` and `P_{R ∘ L}` agree for every row `i < m p` with `p ∤ i` and every
column `1 ≤ k ≤ span (A ∘_ω E)`. -/
theorem row_entry_agreement (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {m N : ℕ}
    (hspA : span A = m) (hspR : span R = N) (hmN : m ≤ N) {l : LambdaField⟦X⟧}
    (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < m * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    {i k : ℕ} (hi : i < m * p) (hnp : ¬ p ∣ i) (hk1 : 1 ≤ k)
    (hk : k ≤ span (ω.compose A)) :
    entryP (ω.compose A) i k = entryP (ω.compose R) i k := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hC' := hω.isConnectedSkew_compose hR
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  have hNm := Nat.mul_le_mul_right p hmN
  rw [hspA] at hsA
  rw [hspR] at hsR
  have hspS : Prof.span (cellProfile (ω.compose A)).2 = span (ω.compose A) := span_cellProfile hC
  have hspR' : Prof.span (cellProfile (ω.compose R)).2 = span (ω.compose R) := span_cellProfile hC'
  have hkR : k ≤ span (ω.compose R) := by omega
  obtain ⟨D, hD⟩ := exists_variation (span (ω.compose R)) k hk1 hkR
  have key := row_agreement_variation hω hp hf hA hR hspA hspR hmN hl0 hstrip D hD hi hnp
  have hiS : i < Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have hkS : k < Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have hiR : i < Prof.span (cellProfile (ω.compose R)).2 + 1 := by omega
  have hkR' : k < Prof.span (cellProfile (ω.compose R)).2 + 1 := by omega
  have e1 := coeff_stripPf_X_pow (Prof.properPaddedInverse (cellProfile (ω.compose A)).2)
    jtSeries (diagU (ω.compose A)) ⟨i, hiS⟩ ⟨k, hkS⟩
  have e2 := coeff_stripPf_X_pow (Prof.properPaddedInverse (cellProfile (ω.compose R)).2)
    jtSeries (diagU (ω.compose R)) ⟨i, hiR⟩ ⟨k, hkR'⟩
  simp only at e1 e2
  rw [e1, e2] at key
  simp only [entryP, hiS, hkS, hiR, hkR', and_self, dite_true]
  exact key

end SkewRestorationClock.Strip
