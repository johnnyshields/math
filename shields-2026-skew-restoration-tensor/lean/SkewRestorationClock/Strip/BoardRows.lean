/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/BoardRows.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Rows
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# Rows of a projection from a strip formula, for any board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`): "Logarithmic differentiation of `eq:strip` gives the row agreement since the coarse
term contributes only at multiples of `p`."

For a padded inverse `L₁` of `M_H` (`H = jtSeries`, size `m₁ + 1`) omitting column `0` and row
`m₁`, and a second one `L₂` of size `m₂ + 1 ≥ m₁ + 1`, suppose the signals agree through degree `N`
as `U₁ = U₂ l(z^p)`, `l(0) = 1`.  Then for every row `i < N` with `p ∤ i` the entries of
`P₁ = projOp m₁ L₁ H` agree with those of `P₂` (`ext_proj_row_agree`), and `P₁` has no entry in the
row `i` at or beyond a position `d ≥ 1` at which `P₂` has none (`ext_proj_row_zero`).  The
statement is for every board, so it applies to the turned board `antiT L`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewRestorationClock.Operators SkewRestorationClock.Domino SkewRestorationClock.Ribbon
  PowerSeries Matrix

section Generic

variable {m₁ m₂ : ℕ} {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField}
  {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField}
  {C₁ I₁ : Finset (Fin (m₁ + 1))} {C₂ I₂ : Finset (Fin (m₂ + 1))}

/-- `(P f)_n = -[z^n] (U⁻¹ ∂_D U)` for the projection of any board, `f = z^k`, `n ≤ m`. -/
theorem proj_entry_variation {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : 0 ∉ C) (hlast : Fin.last m ∉ I) (D : DerOn LambdaField) {f : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries f) {n : ℕ} (hn : n ≤ m) :
    coeff n (stripPf m L jtSeries (unitU m L jtSeries) f) =
      -coeff n ((unitU m L jtSeries)⁻¹ * serD D (unitU m L jtSeries)) := by
  have hS := isStripSignal_smul_unitU hL h0 (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  have key := strip_log_derivative D hL hlast hD hS n hn
  have h1 : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  rw [h1, derOn_map_one D, zero_div, map_zero, sub_zero] at key
  have := congrArg Neg.neg key
  rw [neg_neg] at this
  exact this.symm

/-- **Row agreement of two boards whose signals differ by a series in `z^p`.** -/
theorem ext_proj_row_agree (h₀₁ : 0 ∉ C₁) (h₀₂ : 0 ∉ C₂)
    (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂)
    (hlast₁ : Fin.last m₁ ∉ I₁) (hlast₂ : Fin.last m₂ ∉ I₂) (hm : m₁ ≤ m₂)
    {p N : ℕ} (hp : 0 < p) {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < N → coeff n (unitU m₁ L₁ jtSeries) =
      coeff n (unitU m₂ L₂ jtSeries * gridExpand p l))
    {i k : ℕ} (hi : i < N) (hiM : i ≤ m₁) (hnp : ¬ p ∣ i) (hk1 : 1 ≤ k) (hk : k ≤ m₁) :
    Operators.ext (projOp m₁ L₁ jtSeries) i k = Operators.ext (projOp m₂ L₂ jtSeries) i k := by
  obtain ⟨D, hD⟩ := exists_variation m₂ k hk1 (by omega)
  have hD₁ : IsVariation D m₁ jtSeries ((X : LambdaField⟦X⟧) ^ k) := fun n hn => hD n (by omega)
  have e1 := proj_entry_variation hL₁ h₀₁ hlast₁ D hD₁ hiM
  have e2 := proj_entry_variation hL₂ h₀₂ hlast₂ D hD (by omega : i ≤ m₂)
  have hl : constantCoeff l ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hl0]; exact one_ne_zero
  have hc1 : constantCoeff (unitU m₁ L₁ jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL₁.row_eq_zero 0 h₀₁)]; exact one_ne_zero
  have hc2 : constantCoeff (unitU m₂ L₂ jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL₂.row_eq_zero 0 h₀₂)]; exact one_ne_zero
  have key := coeff_logDeriv_of_gridExpand hp D (N := N) hc1 hc2 hl hstrip hi hnp
  have hk₁ : k < m₁ + 1 := by omega
  have hk₂ : k < m₂ + 1 := by omega
  have hi₁ : i < m₁ + 1 := by omega
  have hi₂ : i < m₂ + 1 := by omega
  have f1 := coeff_stripPf_X_pow L₁ jtSeries (unitU m₁ L₁ jtSeries) ⟨i, hi₁⟩ ⟨k, hk₁⟩
  have f2 := coeff_stripPf_X_pow L₂ jtSeries (unitU m₂ L₂ jtSeries) ⟨i, hi₂⟩ ⟨k, hk₂⟩
  simp only at f1 f2
  have : projOp m₁ L₁ jtSeries ⟨i, hi₁⟩ ⟨k, hk₁⟩ = projOp m₂ L₂ jtSeries ⟨i, hi₂⟩ ⟨k, hk₂⟩ := by
    have g1 : projOpOf L₁ jtSeries (unitU m₁ L₁ jtSeries) ⟨i, hi₁⟩ ⟨k, hk₁⟩ =
        coeff i (stripPf m₁ L₁ jtSeries (unitU m₁ L₁ jtSeries) ((X : LambdaField⟦X⟧) ^ k)) :=
      f1.symm
    have g2 : projOpOf L₂ jtSeries (unitU m₂ L₂ jtSeries) ⟨i, hi₂⟩ ⟨k, hk₂⟩ =
        coeff i (stripPf m₂ L₂ jtSeries (unitU m₂ L₂ jtSeries) ((X : LambdaField⟦X⟧) ^ k)) :=
      f2.symm
    change projOpOf L₁ _ _ _ _ = projOpOf L₂ _ _ _ _
    rw [g1, g2, e1, e2, key]
  have e₁ : Operators.ext (projOp m₁ L₁ jtSeries) i k = projOp m₁ L₁ jtSeries ⟨i, hi₁⟩ ⟨k, hk₁⟩ :=
    Operators.ext_fin _ ⟨i, hi₁⟩ ⟨k, hk₁⟩
  have e₂ : Operators.ext (projOp m₂ L₂ jtSeries) i k = projOp m₂ L₂ jtSeries ⟨i, hi₂⟩ ⟨k, hk₂⟩ :=
    Operators.ext_fin _ ⟨i, hi₂⟩ ⟨k, hk₂⟩
  rw [e₁, e₂]
  exact this

/-- **A row of `P₁` vanishes where the same row of `P₂` does.** -/
theorem ext_proj_row_zero (h₀₁ : 0 ∉ C₁) (h₀₂ : 0 ∉ C₂)
    (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂)
    (hlast₁ : Fin.last m₁ ∉ I₁) (hlast₂ : Fin.last m₂ ∉ I₂) (hm : m₁ ≤ m₂)
    {p N : ℕ} (hp : 0 < p) {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < N → coeff n (unitU m₁ L₁ jtSeries) =
      coeff n (unitU m₂ L₂ jtSeries * gridExpand p l))
    {i d : ℕ} (hi : i < N) (hiM : i ≤ m₁) (hnp : ¬ p ∣ i) (hd : 1 ≤ d)
    (hcut : ∀ k, d ≤ k → Operators.ext (projOp m₂ L₂ jtSeries) i k = 0) :
    ∀ k, d ≤ k → Operators.ext (projOp m₁ L₁ jtSeries) i k = 0 := by
  intro k hk
  by_cases hkm : k ≤ m₁
  · rw [ext_proj_row_agree h₀₁ h₀₂ hL₁ hL₂ hlast₁ hlast₂ hm hp hl0 hstrip hi hiM hnp (by omega) hkm]
    exact hcut k hk
  · exact Operators.ext_of_ge_right _ (by omega) i

end Generic

end SkewRestorationClock.Strip
