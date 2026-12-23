/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsTerm.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsChild

/-!
# The opposite child along the direction, and the terminal child with its coarse input

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two lifts of the same local input»
(`eq:lifts`) and «Compensated inputs and the last column» (`lem:free-action`): "an incident child has
strip derivative by `eq:strip`, even at its terminal by the vanishing correction and fixed monic."

* `hY_inl`: for a non-terminal child the strip hypotheses `EndData.Dir` along the direction
  `f° = z^{ap} b_x / (𝓗 Γ_E)` hold when `Γ_K / Γ_E` is gridded (`endDir_child`); derivations are
  those of the fraction field, `D : DerOn LambdaField`.
* `TermDataStrip`: the data of the terminal child with its coarse input `l = U_A(c)` given by a
  padded inverse `Lc` of the coarse square and the half-turned phase data;
  `TermDataStrip.toTermData` is the corresponding `TermData` (the flags of `l` come from
  `unitU_flags`).
* `hY_inr`: for the terminal child, `D σ_s = 0`, `D χ_A(c) = 0` (`deriv_c_zero`,
  `deriv_chi_coarse`) and `(l⁻¹ ∂_D l)_a = 0` along `f°` are proved from the variation of `f°` and
  the gridded ratio `Γ_K / Γ_E`; the `Reg` of the terminal factor remains a named input.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Grid PowerSeries Matrix

variable {p : ℕ}

/-- **`hY` for a non-terminal child.** -/
theorem hY_inl {fpr : Lambda} {a m : ℕ} (hf : Prime fpr) (E EL : EndData p a)
    {W : LambdaField⟦X⟧} (hwK : E.ω.width = EL.ω.width)
    (hgrid : GriddedBelow p (E.N * p + E.ω.width + 1)
      (gammaPair (E.ω.compose E.R) * (gammaPair (EL.ω.compose EL.R))⁻¹))
    (hspanK : Prof.span (cellProfile (E.ω.compose E.R)).2 ≤ m) :
    ∀ x : Fin (EL.ω.width + 1) → LambdaField, rhoRow EL.ω.width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) →
        (childOf hf (Sum.inl E)).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) :=
  fun x hx _ hv => endDir_child E EL x hx hwK hgrid (isVariation_mono hv hspanK)

/-- **The `Γ`-shape of the direction from a gridded ratio.** -/
theorem gammaDir_of_gridded (hp0 : p ≠ 0) {ΓK ΓE b f : LambdaField⟦X⟧} {n0 a : ℕ}
    (hf : jtSeries * f = (X : LambdaField⟦X⟧) ^ (a * p) * b * ΓE⁻¹)
    (hgrid : GriddedBelow p n0 (ΓK * ΓE⁻¹)) :
    ∃ ρ : LambdaField⟦X⟧, ∀ n, n < n0 →
      coeff n (ΓK * (jtSeries * f)) =
        coeff n ((X : LambdaField⟦X⟧) ^ (a * p) * b * gridExpand p ρ) := by
  obtain ⟨ρ, hρ⟩ := (griddedBelow_iff hp0).1 hgrid
  refine ⟨ρ, fun n hn => ?_⟩
  have key : AgreeBelow n0 (ΓK * ΓE⁻¹ * ((X : LambdaField⟦X⟧) ^ (a * p) * b))
      (expand p hp0 ρ * ((X : LambdaField⟦X⟧) ^ (a * p) * b)) :=
    AgreeBelow.mul hρ (AgreeBelow.refl _ _)
  rw [hf, gridExpand_eq_expand hp0]
  have e1 : ΓK * ((X : LambdaField⟦X⟧) ^ (a * p) * b * ΓE⁻¹) =
      ΓK * ΓE⁻¹ * ((X : LambdaField⟦X⟧) ^ (a * p) * b) := by ring
  rw [e1, key n hn]
  ring_nf

/-- The terminal child with its coarse input `l = U_A(c)` from a padded inverse of the coarse
square, and the half-turned phase data (`ω.rotate.HasPhases`, `σ'`, `c'`). -/
structure TermDataStrip (fpr : Lambda) (p a : ℕ) where
  ω : MarkedInner
  s : ℕ
  t : ℕ
  s' : ℕ
  t' : ℕ
  A : Diagram
  R : Diagram
  M : ℕ
  N : ℕ
  c : LambdaField⟦X⟧
  c' : LambdaField⟦X⟧
  hω : ω.IsLegal
  hp : ω.period = p
  hf2 : 2 ≤ p
  hph : ω.HasPhases s t
  hph' : ω.rotate.HasPhases s' t'
  hA : IsConnectedSkew A
  hR : IsConnectedSkew R
  hspA : span A = M
  hspR : span R = N
  hMN : M < N
  hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0
  hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0
  hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
    coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))
  hσ' : coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0
  hHc' : ∀ i, coeff i c' = coeff (i * p + s')
      (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
    coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case))
  Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
    LambdaField
  hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
    (Finset.univ.image (Prof.properCol (cellProfile A).2))
    (Finset.univ.image (Prof.properRow (cellProfile A).2))
  hfpr : Prime fpr
  hκ : FSmall fpr (algebraMap Lambda LambdaField 1 *
    (coeff M (c * unitU (Prof.span (cellProfile A).2) Lc c) / coeff 1 c))
  ha : 1 ≤ a
  hhead : a * p + ω.width ≤ M * p + ω.width
  hwin : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1
  hcut : IsCut (bdL (ω.compose R)) (a * p + (ω.width + 1))

/-- The coarse input of a terminal child. -/
noncomputable def TermDataStrip.l {fpr : Lambda} {a : ℕ} (T : TermDataStrip fpr p a) :
    LambdaField⟦X⟧ :=
  unitU (Prof.span (cellProfile T.A).2) T.Lc T.c

theorem TermDataStrip.span_eq {fpr : Lambda} {a : ℕ} (T : TermDataStrip fpr p a) :
    Prof.span (cellProfile T.A).2 = T.M := by
  rw [span_cellProfile T.hA, T.hspA]

/-- The `TermData` of a `TermDataStrip`. -/
noncomputable def TermDataStrip.toTermData {fpr : Lambda} {a : ℕ} (T : TermDataStrip fpr p a) :
    TermData fpr p a where
  ω := T.ω
  s := T.s
  t := T.t
  A := T.A
  R := T.R
  M := T.M
  N := T.N
  c := T.c
  l := T.l
  hω := T.hω
  hp := T.hp
  hf2 := T.hf2
  hph := T.hph
  hA := T.hA
  hR := T.hR
  hspA := T.hspA
  hspR := T.hspR
  hMN := T.hMN
  hRrow := T.hRrow
  hσ := T.hσ
  hHc := T.hHc
  hl0 := (unitU_flags (cellProfile T.A).2 T.hLc).1
  hlY := fun j h1 h2 hy => (unitU_flags (cellProfile T.A).2 T.hLc).2.1 j h1
    (by rw [T.span_eq]; omega) (by rw [← wordY_cellProfile T.hA j]; exact hy)
  hlX := fun j hj hx => by
    have := (unitU_flags (cellProfile T.A).2 T.hLc).2.2 j (by rw [T.span_eq]; exact hj)
      (by rw [← wordX_cellProfile T.hA j]; exact hx)
    simpa [TermDataStrip.l] using this
  hlM := by
    have hpos := Words.span_pos T.hA
    have := (unitU_flags (cellProfile T.A).2 T.hLc).2.1 T.M (by rw [← T.hspA]; exact hpos)
      (by rw [T.span_eq])
      (by rw [← wordY_cellProfile T.hA, ← T.hspA]; exact wordY_span T.hA)
    exact this
  hfpr := T.hfpr
  hκ := T.hκ
  ha := T.ha
  hhead := T.hhead
  hwin := T.hwin
  hcut := T.hcut

theorem jt_mul_fcirc_eq {ΓE W : LambdaField⟦X⟧} (hE0 : constantCoeff ΓE ≠ 0) (w a : ℕ)
    (x : Fin (w + 1) → LambdaField) :
    jtSeries * fcirc (jtSeries * ΓE) W w a p x =
      (X : LambdaField⟦X⟧) ^ (a * p) * bSeries W w x * ΓE⁻¹ := by
  have h0 : constantCoeff (jtSeries * ΓE) ≠ 0 := by
    rw [map_mul, constantCoeff_jtSeries]; simpa using hE0
  have h1 := mul_fcirc h0 W w a p x
  have h2 := PowerSeries.mul_inv_cancel _ hE0
  calc jtSeries * fcirc (jtSeries * ΓE) W w a p x
      = (jtSeries * ΓE * fcirc (jtSeries * ΓE) W w a p x) * ΓE⁻¹ := by
        linear_combination (-(jtSeries * fcirc (jtSeries * ΓE) W w a p x)) * h2
    _ = _ := by rw [h1]

/-- **`hY` for the terminal child with its coarse input, over the fraction field.**  Along
`f° = z^{ap} b_x / (𝓗 Γ_E)` the derivation `D` with the variation of `f°` kills `σ_s`
(`deriv_sigma0`), the coarse letters `c_1, …, c_M` (`deriv_c_zero`, from the gridded ratio
`Γ_K / Γ_E` and the half-turned phase data), hence `χ_A(c)` (`deriv_chi_coarse`) and the coarse
input (`deriv_unitU_coarse`, `(l⁻¹ ∂_D l)_a = 0`).  Named input: `Reg` of the terminal factor. -/
theorem hY_inr {fpr : Lambda} {a m : ℕ} (hf : Prime fpr) (T : TermDataStrip fpr p a)
    (EL : EndData p a) {W : LambdaField⟦X⟧} (hwK : T.ω.width = EL.ω.width)
    (hm : T.N * p + T.ω.width ≤ m)
    (hgrid : GriddedBelow p (T.N * p + T.ω.width + 1)
      (gammaPair (T.ω.compose T.R) * (gammaPair (EL.ω.compose EL.R))⁻¹))
    (hreg : ∀ x : Fin (EL.ω.width + 1) → LambdaField, rhoRow EL.ω.width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) →
        ∀ n, Reg fpr (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D))) :
    ∀ x : Fin (EL.ω.width + 1) → LambdaField, rhoRow EL.ω.width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) →
        (childOf hf (Sum.inr T.toTermData)).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) := by
  intro x hx D hv
  have hw := width_lt_of_legal T.hω T.hp
  have hp0 : p ≠ 0 := by have := T.hf2; omega
  have hspT := strip_span T.hω T.hp T.hR
  rw [T.hspR] at hspT
  have hNp : 0 < T.N * p := Nat.mul_pos (by have := T.hMN; omega) (by have := T.hf2; omega)
  have hlow : ∀ n, n < a * p → coeff n (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W
      EL.ω.width a p x) = 0 := fun n hn => coeff_fcirc_lt _ W _ a p x hn
  have hDH : ∀ n, n < T.N * p + T.ω.width → coeff n (serD D jtSeries) =
      coeff n (jtSeries * fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) :=
    fun n hn => hv n (by omega)
  have hD0 := deriv_low_of_direction hw T.ha hNp D _ hlow hDH
  have hE0 : constantCoeff (gammaPair (EL.ω.compose EL.R)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  obtain ⟨ρ, hρ⟩ := gammaDir_of_gridded hp0
    (jt_mul_fcirc_eq (p := p) hE0 EL.ω.width a x) hgrid
  have hdc := deriv_c_zero T.hω T.hp T.hf2 T.hph T.hph' T.hR T.hspR T.hRrow T.hσ T.hHc T.hσ'
    T.hHc' D T.ha (b := bSeries W EL.ω.width x) (ρ := ρ)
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
      omega), hreg x hx D hv, ?_, hlow, ?_⟩
  · change D (coeff T.M (T.c * T.l)) = 0
    have h2 : coeff T.M (T.c * T.l) = coeff (Prof.span (cellProfile T.A).2) (T.c * T.l) := by
      rw [T.span_eq]
    rw [h2]; exact hDχ
  · intro n (hn : n < Prof.span (cellProfile (T.ω.compose T.R)).2)
    exact hv n (by omega)
  · change coeff a (T.l⁻¹ * serD D T.l) = 0
    refine coeff_dlog_zero_of_coeff D fun k hk => hlD k (by rw [T.span_eq]; omega)

end SkewRestorationClock.Strip
