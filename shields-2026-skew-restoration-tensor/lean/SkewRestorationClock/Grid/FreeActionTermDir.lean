/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermDir.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsTerm

/-!
# The directions of the three signals along a reference strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): the strip hypotheses of a signal on the direction
`f° = z^{ap} b_x / (𝓗 Γ_E)` of a reference strip `ω_E ∘ R_E`.

`endDir_child_gen` and `hY_inr_gen` are `endDir_child` and `hY_inr` with the reference strip an
arbitrary marked inner and row outer (the left source end uses only its `ω` and `R`), so that the
reference may itself be a terminal end.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

variable {p : ℕ}

/-- **The direction along any reference strip `ωE ∘ RE` of a non-terminal child.** -/
theorem endDir_child_gen {a : ℕ} (E : EndData p a) (ωE : MarkedInner) (RE : Diagram) {W : LambdaField⟦X⟧}
    (x : Fin (ωE.width + 1) → LambdaField) (hx : rhoRow ωE.width W ⬝ᵥ x = 0)
    (hwK : E.ω.width = ωE.width)
    (hgrid : GriddedBelow p (E.N * p + E.ω.width + 1)
      (gammaPair (E.ω.compose E.R) * (gammaPair (ωE.compose RE))⁻¹))
    {D : DerOn LambdaField}
    (hvar : IsVariation D (Prof.span (cellProfile (E.ω.compose E.R)).2) jtSeries
      (fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x)) :
    E.Dir D (fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x) := by
  have hp0 : p ≠ 0 := by have := E.hf2; omega
  obtain ⟨ρ, hρ⟩ := (griddedBelow_iff hp0).1 hgrid
  have hE0 : constantCoeff (gammaPair (ωE.compose RE)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  refine ⟨bSeries W ωE.width x, ρ,
    fun n hn => coeff_bSeries_of_gt W _ x (by rw [← hwK] at *; omega),
    by rw [hwK]; exact coeff_bSeries_w_zero W _ x hx,
    fun n hn => coeff_fcirc_lt _ W _ a p x hn, hvar, ?_⟩
  intro n hn
  have hf : jtSeries * fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x =
      (X : LambdaField⟦X⟧) ^ (a * p) * bSeries W ωE.width x *
        (gammaPair (ωE.compose RE))⁻¹ := by
    have h1 := mul_fcirc (constantCoeff_HG (ωE.compose RE)) W ωE.width a p x
    have h2 := PowerSeries.mul_inv_cancel _ hE0
    calc jtSeries * fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x
        = (jtSeries * gammaPair (ωE.compose RE) *
            fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x) *
          (gammaPair (ωE.compose RE))⁻¹ := by
          linear_combination (-(jtSeries * fcirc (jtSeries * gammaPair (ωE.compose RE)) W
            ωE.width a p x)) * h2
      _ = _ := by rw [h1]
  rw [hf, gridExpand_eq_expand hp0]
  have key : AgreeBelow (E.N * p + E.ω.width + 1)
      (gammaPair (E.ω.compose E.R) * (gammaPair (ωE.compose RE))⁻¹ *
        ((X : LambdaField⟦X⟧) ^ (a * p) * bSeries W ωE.width x))
      (expand p hp0 ρ * ((X : LambdaField⟦X⟧) ^ (a * p) * bSeries W ωE.width x)) :=
    AgreeBelow.mul hρ (AgreeBelow.refl _ _)
  have e1 : gammaPair (E.ω.compose E.R) * ((X : LambdaField⟦X⟧) ^ (a * p) *
      bSeries W ωE.width x * (gammaPair (ωE.compose RE))⁻¹) =
      gammaPair (E.ω.compose E.R) * (gammaPair (ωE.compose RE))⁻¹ *
        ((X : LambdaField⟦X⟧) ^ (a * p) * bSeries W ωE.width x) := by ring
  rw [e1, key n (by omega)]
  ring_nf

/-- **`hY` for the terminal child with its coarse input, over the fraction field.**  Along
`f° = z^{ap} b_x / (𝓗 Γ_E)` the derivation `D` with the variation of `f°` kills `σ_s`
(`deriv_sigma0`), the coarse letters `c_1, …, c_M` (`deriv_c_zero`, from the gridded ratio
`Γ_K / Γ_E` and the half-turned phase data), hence `χ_A(c)` (`deriv_chi_coarse`) and the coarse
input (`deriv_unitU_coarse`, `(l⁻¹ ∂_D l)_a = 0`).  Named input: `Reg` of the terminal factor. -/
theorem hY_inr_gen {fpr : Lambda} {a m : ℕ} (hf : Prime fpr) (T : TermDataStrip fpr p a)
    (ωE : MarkedInner) (RE : Diagram) {W : LambdaField⟦X⟧} (hwK : T.ω.width = ωE.width)
    (P : (Fin (ωE.width + 1) → LambdaField) → Prop) (hm : T.N * p + T.ω.width ≤ m)
    (hgrid : GriddedBelow p (T.N * p + T.ω.width + 1)
      (gammaPair (T.ω.compose T.R) * (gammaPair (ωE.compose RE))⁻¹))
    (hreg : ∀ x : Fin (ωE.width + 1) → LambdaField, P x → rhoRow ωE.width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x) →
        ∀ n, Reg fpr (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D))) :
    ∀ x : Fin (ωE.width + 1) → LambdaField, P x → rhoRow ωE.width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x) →
        (childOf hf (Sum.inr T.toTermData)).Dir D
          (fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x) := by
  intro x hP hx D hlocD hv
  have hw := width_lt_of_legal T.hω T.hp
  have hp0 : p ≠ 0 := by have := T.hf2; omega
  have hspT := strip_span T.hω T.hp T.hR
  rw [T.hspR] at hspT
  have hNp : 0 < T.N * p := Nat.mul_pos (by have := T.hMN; omega) (by have := T.hf2; omega)
  have hlow : ∀ n, n < a * p → coeff n (fcirc (jtSeries * gammaPair (ωE.compose RE)) W
      ωE.width a p x) = 0 := fun n hn => coeff_fcirc_lt _ W _ a p x hn
  have hDH : ∀ n, n < T.N * p + T.ω.width → coeff n (serD D jtSeries) =
      coeff n (jtSeries * fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x) :=
    fun n hn => hv n (by omega)
  have hD0 := deriv_low_of_direction hw T.ha hNp D _ hlow hDH
  have hE0 : constantCoeff (gammaPair (ωE.compose RE)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  obtain ⟨ρ, hρ⟩ := gammaDir_of_gridded hp0
    (jt_mul_fcirc_eq (p := p) hE0 ωE.width a x) hgrid
  have hdc := deriv_c_zero T.hω T.hp T.hf2 T.hph T.hph' T.hR T.hspR T.hRrow T.hσ T.hHc T.hσ'
    T.hHc' D T.ha (b := bSeries W ωE.width x) (ρ := ρ)
    (fun n hn => coeff_bSeries_of_gt W _ x (by rw [← hwK]; exact hn))
    (by rw [hwK]; exact coeff_bSeries_w_zero W _ x hx) hlow hDH (fun n hn => hρ n (by omega))
  have hc0 : coeff 0 T.c = 1 := by
    rw [T.hHc 0, zero_mul, zero_add]; exact div_self T.hσ
  have hDc : ∀ k ≤ Prof.span (cellProfile T.A).2, D (coeff k T.c) = 0 := by
    intro k hk
    rw [T.span_eq] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hc0, derOn_map_one D]
    · exact hdc k hk1 (by have := T.hMN; omega)
  have hlD := deriv_unitU_coarse (cellProfile T.A).2 T.hLc D hDc
  have hDχ := deriv_chi_coarse (cellProfile T.A).2 T.hLc D hDc
  have hMp : T.M * p + T.ω.width < T.N * p + T.ω.width := by
    have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt T.hMN)
    rw [Nat.succ_mul] at this
    have := T.hf2
    omega
  have haM : a ≤ T.M := by
    have h1 : a * p ≤ T.M * p := by have := T.hhead; omega
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pos_of_ne_zero hp0)
  refine ⟨deriv_sigma0 T.hω T.hp T.hf2 T.hph T.hR T.hspR (by have := T.hMN; omega) _ hD0, ?_,
    fun n (hn : n ≤ T.M * p + T.ω.width) => hDH n (by omega),
    fun n (hn : n < p) => hlow n (by
      have : p ≤ a * p := Nat.le_mul_of_pos_left p T.ha
      omega), hreg x hP hx D hlocD hv, ?_, hlow, ?_⟩
  · change D (coeff T.M (T.c * T.l)) = 0
    have h2 : coeff T.M (T.c * T.l) = coeff (Prof.span (cellProfile T.A).2) (T.c * T.l) := by
      rw [T.span_eq]
    rw [h2]; exact hDχ
  · intro n (hn : n < Prof.span (cellProfile (T.ω.compose T.R)).2)
    exact hv n (by omega)
  · change coeff a (T.l⁻¹ * serD D T.l) = 0
    refine coeff_dlog_zero_of_coeff D fun k hk => hlD k (by rw [T.span_eq]; omega)


end SkewRestorationClock.Grid
