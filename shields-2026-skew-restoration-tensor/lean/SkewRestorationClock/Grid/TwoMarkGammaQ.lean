/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkGammaQ.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.BorderDataAssembly
import SkewRestorationClock.Grid.CalibrationCharts
import SkewRestorationClock.Grid.FreeActionMarkChoice
import SkewRestorationClock.Grid.FreeActionTermDir
import SkewRestorationClock.Grid.FreeActionStripEnd
import SkewRestorationClock.Strip.WordsStripBelow

/-!
# Two-mark `eq:strict-product` gridding and bounded-degree child strip derivatives

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(\eqref{eq:strict-product}) and «Two lifts of the same local input» (\eqref{eq:lifts},
\Cref{lem:free-action}):

* `twoMark_gammaRatio_and_gOf`: comparing a mate occurrence `ωK ∘ DY` and a source occurrence
  `ωE ∘ DZ` of equal span `s` (`t p ≤ s`) and Schur functions `± f` gives both
  `GriddedBelow p (t * p) (gammaPair (ωK^* ∘ R^*) * (gammaPair (ωE ∘ R))⁻¹)` (`eq:strict-product`)
  and `GriddedBelow p (t * p) (gOf Q * (gammaPair (ωE ∘ R))⁻¹)` for any profile `Q` of span `s` and
  Schur function `f`, uniformly for all `t ≥ 1`.
* `gammaDir_of_gridded_shift`: the factor `X ^ (a * p)` in `f°_{a, v}` shifts the degree bound of
  `gammaDir_of_gridded` from `n₀` to `a * p + n₀`, so `GriddedBelow p (t * p)` suffices through
  degree `t * p + w < a * p + t * p` for every `a ≥ 1`.
* `deriv_c_zero_le`, `dlog_end_neutral_le`, `endData_toStripEnd_le`, `endDir_child_le`,
  `hY_inr_gen_le`: bounded-degree versions of `Strip.deriv_c_zero`, `Strip.dlog_end_neutral`,
  `endDir_child_gen` and `hY_inr_gen` that consume `hΓ` only through `M * p + w` (hence only
  `GriddedBelow p (M * p)` on `Γ_K / Γ_E`, matching \eqref{eq:strict-product}).
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

set_option maxHeartbeats 3200000

/-- **`eq:strict-product` for two independent marks, and the gridded ratio `G_Q / Γ_E` for the
board of the prime.**  Holds uniformly for all `t ≥ 1` (`t = 1` and `t ≥ 2`). -/
theorem twoMark_gammaRatio_and_gOf {p N t s : ℕ} (hp : p ≠ 0) (hf2 : 2 ≤ p)
    {ωE ωK : MarkedInner} (hωE : ωE.IsLegal) (hωK : ωK.IsLegal)
    (hperE : ωE.period = p) (hperK : ωK.period = p)
    {R DY DZ : Diagram} (hR : IsConnectedSkew R) (hDY : IsConnectedSkew DY)
    (hDZ : IsConnectedSkew DZ) (hspR : span R = N) (hsY : span DY = t) (hsZ : span DZ = t)
    (htN : t < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hts : t * p ≤ s) (hs0 : 0 < s) {f : Lambda}
    (hsm : Prof.span (cellProfile (ωK.compose DY)).2 = s)
    (hss : Prof.span (cellProfile (ωE.compose DZ)).2 = s)
    (h1 : ∃ ε : ℤˣ, (cellProfile (ωE.compose DZ)).2.schur = ((ε : ℤ) : Lambda) * f)
    (h2 : ∃ ε : ℤˣ, (cellProfile (ωK.compose DY)).2.schur = ((ε : ℤ) : Lambda) * f)
    {q : ℕ} (Q : Profile q) (hQsp : Prof.span Q = s) (hQschur : Q.schur = f) :
    GriddedBelow p (t * p)
        (gammaPair (ωK.rotate.compose (rotate R)) * (gammaPair (ωE.compose R))⁻¹) ∧
      GriddedBelow p (t * p)
        (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) *
          (gammaPair (ωE.compose R))⁻¹) := by
  have hRCE := hωE.isConnectedSkew_compose hR
  have hRCK := hωK.isConnectedSkew_compose hR
  obtain ⟨lY, lY', -, hlY, hlY', sY, sY', -⟩ :=
    lem_strip hωK hperK hf2 hDY hR hsY hspR htN hRrow
  obtain ⟨lZ, lZ', -, hlZ, hlZ', sZ, sZ', -⟩ :=
    lem_strip hωE hperE hf2 hDZ hR hsZ hspR htN hRrow
  have hG : AgreeBelow (t * p) (pairedG (ωK.compose DY)) (pairedG (ωE.compose DZ)) :=
    agreeBelow_pairedG_of_schur (f := f) (hsm.trans hss.symm) (by rw [hss]; exact hs0) h1 h2
      (by omega)
  have hratioE : GriddedBelow p (t * p) (pairedG (ωE.compose R) * (pairedG (ωK.compose R))⁻¹) :=
    gammaRatio_gridded hp hRCE hRCK hlY hlY' hlZ hlZ' sY sY' sZ sZ' hG
  have hratioK : GriddedBelow p (t * p)
      (gammaPair (ωK.compose R) * (gammaPair (ωE.compose R))⁻¹) :=
    gammaPair_ratio_inv hp hratioE
  have hratioKrot : GriddedBelow p (t * p)
      (gammaPair (ωK.rotate.compose (rotate R)) * (gammaPair (ωE.compose R))⁻¹) := by
    rwa [gammaPair_rotate_compose hωK hR]
  have hZ := strip_G_agree hp sZ sZ'
  have hχQ := Windows.chi_eq_of_occ Q (cellProfile (ωE.compose DZ)).2 (hQsp.trans hss.symm)
    (by rw [hss]; exact hs0) h1 ⟨1, by simp [hQschur]⟩
  have hGQ : AgreeBelow (t * p) (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q))
      (gOf (Prof.span (cellProfile (ωE.compose DZ)).2) jtSeries (bdL (ωE.compose DZ))) :=
    fun k hk => Windows.gOf_profile_eq Q (cellProfile (ωE.compose DZ)).2 (hQsp.trans hss.symm)
      hχQ k (by rw [hss]; omega)
  have hGQZ : AgreeBelow (t * p) (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q))
      (gammaPair (ωE.compose R) * expand p hp (lZ' * lZ)) :=
    fun k hk => (hGQ k hk).trans (hZ k hk)
  have hΓE : constantCoeff (gammaPair (ωE.compose R)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hmul : AgreeBelow (t * p)
      (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) * (gammaPair (ωE.compose R))⁻¹)
      (expand p hp (lZ' * lZ)) := by
    have h' := hGQZ.mul (AgreeBelow.refl (t * p) (gammaPair (ωE.compose R))⁻¹)
    have e : gammaPair (ωE.compose R) * expand p hp (lZ' * lZ) * (gammaPair (ωE.compose R))⁻¹ =
        expand p hp (lZ' * lZ) := by
      rw [mul_assoc, mul_comm (expand p hp (lZ' * lZ)), ← mul_assoc,
        PowerSeries.mul_inv_cancel _ hΓE, one_mul]
    rwa [e] at h'
  exact ⟨hratioKrot, (griddedBelow_iff hp).2 ⟨lZ' * lZ, hmul⟩⟩

/-- **Shifted `gammaDir_of_gridded`**: the factor `X ^ (a * p)` lifts gridding below `n₀` to
agreement below `a * p + n₀`. -/
theorem gammaDir_of_gridded_shift {p : ℕ} (hp0 : p ≠ 0) {ΓK ΓE b f : LambdaField⟦X⟧} {n0 a : ℕ}
    (hf : jtSeries * f = (X : LambdaField⟦X⟧) ^ (a * p) * b * ΓE⁻¹)
    (hgrid : GriddedBelow p n0 (ΓK * ΓE⁻¹)) :
    ∃ ρ : LambdaField⟦X⟧, ∀ n, n < a * p + n0 →
      coeff n (ΓK * (jtSeries * f)) =
        coeff n ((X : LambdaField⟦X⟧) ^ (a * p) * b * gridExpand p ρ) := by
  obtain ⟨ρ, hρ⟩ := (griddedBelow_iff hp0).1 hgrid
  have key : AgreeBelow n0 (ΓK * ΓE⁻¹ * b) (expand p hp0 ρ * b) :=
    AgreeBelow.mul hρ (AgreeBelow.refl _ _)
  refine ⟨ρ, fun n hn => ?_⟩
  rw [hf, gridExpand_eq_expand hp0]
  have e1 : ΓK * ((X : LambdaField⟦X⟧) ^ (a * p) * b * ΓE⁻¹) =
      (X : LambdaField⟦X⟧) ^ (a * p) * (ΓK * ΓE⁻¹ * b) := by ring
  have e2 : (X : LambdaField⟦X⟧) ^ (a * p) * b * expand p hp0 ρ =
      (X : LambdaField⟦X⟧) ^ (a * p) * (expand p hp0 ρ * b) := by ring
  rw [e1, e2, coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with h
  · exact key (n - a * p) (by omega)
  · rfl

/-- **Bounded-degree `deriv_c_zero`**: kills `c_j` for `1 ≤ j ≤ M` using `hΓ` only through
degree `M * p + ω.width`. -/
theorem deriv_c_zero_le {ω : MarkedInner} {s t s' t' p M N : ℕ} {R : Diagram}
    {c c' : LambdaField⟦X⟧} (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p)
    (hph : ω.HasPhases s t) (hph' : ω.rotate.HasPhases s' t')
    (hR : IsConnectedSkew R) (hspR : span R = N) (hMN : M < N)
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
    (hΓ : ∀ n, n ≤ M * p + ω.width → coeff n (gammaPair (ω.compose R) * (jtSeries * f)) =
      coeff n (X ^ (a * p) * b * gridExpand p ρ)) :
    ∀ j, 1 ≤ j → j ≤ M → D (coeff j c) = 0 := by
  intro j hj1 hjM
  have hjN : j < N := by omega
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := width_lt_of_legal hω hp
  set A := rowOuter j hj1 with hAdef
  have hA := rowOuter_connected j hj1
  have hspA := span_rowOuter j hj1
  have hAY := wordY_rowOuter j hj1
  have hAX := wordX_rowOuter j hj1
  have hN1 : 1 < N := by omega
  have hstrip := strip_formula hω hp hf2 hph hA hR hspA hspR hjN.le hRrow (l := 1) (Hc := c) hσ hHc
    (by simp) (fun i hi1 hi hy => by rw [coeff_one, if_neg (by omega)])
    (fun i hi hx => by rw [hAX i hi] at hx; omega)
  have hstrip' := strip_formula_turned hω hp hf2 hph' hA hR hspA hspR hjN.le hRrow (l := 1)
    (Hc := c') hσ' hHc' (by simp)
    (fun i hi1 hi hy => by rw [coeff_one, if_neg (by omega)])
    (fun i hi hx => by
      rw [wordX_rotate hA (by omega), hspA, hAY _ (by omega)] at hx
      omega)
  have hNp : 0 < N * p := Nat.mul_pos (by omega) hp0
  have hD0 := deriv_low_of_direction hw ha hNp D f hf hDH
  have hjb : j * p + ω.width < N * p + ω.width := by
    have : (j + 1) * p ≤ N * p := Nat.mul_le_mul_right p hjN
    rw [Nat.add_mul] at this
    omega
  have hjMp : j * p ≤ M * p := Nat.mul_le_mul_right p hjM
  have hf1 : ∀ n, n < p → coeff n f = 0 := fun n hn => hf n (by
    have : p ≤ a * p := Nat.le_mul_of_pos_left p ha
    omega)
  have hdchi := deriv_chi_lift_gen hω hp hf2 hA hspA (R := R) D hb hbw
    hstrip hstrip' (fun n hn => hDH n (by omega)) hf1 (ρ := ρ) (a := a)
    (fun n hn => hΓ n (by omega))
  obtain ⟨hc1, hχ1, hchi⟩ := chi_formula hω hp hf2 hph hA hR hspA hspR hjN hRrow hσ hHc
    (l := 1) (by simp) (fun i hi1 hi hy => by rw [coeff_one, if_neg (by omega)])
    (fun i hi hx => by rw [hAX i hi] at hx; omega) (by rw [coeff_one, if_neg (by omega)])
  rw [mul_one] at hchi
  have hα0 := alpha_low hω hp hf2 hph hR hspR hN1 hRrow hσ hHc D hD0
  rw [hchi, Strip.derOn_mul, hα0] at hdchi
  set α := coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c with hα
  have hαne : α ≠ 0 := div_ne_zero hχ1 hc1
  have : α * D (coeff j c) = 0 := by simpa using hdchi
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hαne
  · exact h

/-- **Bounded-degree `dlog_end_neutral`**: needs `hΓ` only through `M * p + ω.width`. -/
theorem dlog_end_neutral_le {ω : MarkedInner} {s t s' t' p M N : ℕ} {A R : Diagram}
    {c c' : LambdaField⟦X⟧} (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p)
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
    (hΓ : ∀ n, n ≤ M * p + ω.width → coeff n (gammaPair (ω.compose R) * (jtSeries * f)) =
      coeff n (X ^ (a * p) * b * gridExpand p ρ))
    (j : Fin (ω.width + 1)) :
    coeff (a * p + (j : ℕ)) ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) =
      -(neutralHead ω R p a *ᵥ fun i : Fin (ω.width + 1) => coeff (a * p + (i : ℕ)) f) j := by
  have hp0 : 0 < p := by omega
  have hC' := hω.isConnectedSkew_compose hR
  have hsR := span_compose_nat hω hp hR
  rw [hspR] at hsR
  have hw : ω.width < p := width_lt_of_legal hω hp
  have hm₂ : Prof.span (cellProfile (ω.compose R)).2 = N * p + ω.width := by
    rw [span_bd hC', hsR]
  have hDH : ∀ n, n < N * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f) :=
    fun n hn => hD n (by rw [hm₂]; exact hn)
  have hdc := deriv_c_zero_le hω hp hf2 hph hph' hR hspR hMN hRrow hσ hHc hσ' hHc' D ha hb hbw hf
    hDH hΓ
  have hc0 : coeff 0 c = 1 := by
    rw [hHc 0, zero_mul, zero_add]; exact div_self hσ
  have hDc : ∀ k ≤ M, D (coeff k c) = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hc0, derOn_map_one D]
    · exact hdc k hk1 hk
  have hspP : Prof.span (cellProfile A).2 = M := by rw [span_cellProfile hA, hspA]
  have hlD := deriv_unitU_coarse (cellProfile A).2 hLc D (fun i hi => hDc i (by omega))
  have hl0 : coeff 0 (unitU (Prof.span (cellProfile A).2) Lc c) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_unitU _ _ (hLc.row_eq_zero 0 (Prof.properPadded_zero_notMem _))
  have hstrip := strip_formula_unitU hω hp hf2 hph hA hR hspA hspR hMN.le hRrow hσ hHc hLc
  obtain ⟨hL₁, h₀₁, -⟩ := bdL_facts (ω.compose A)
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

/-- **A non-terminal `StripEnd` whose `Dir` predicate requires `hΓ` only through `E.M * p + w`.** -/
noncomputable def endData_toStripEnd_le {p a : ℕ} {fpr : Lambda} (hf : Prime fpr)
    (E : EndData p a) : StripEnd fpr p a where
  ω := E.ω
  A := E.A
  R := E.R
  C :=
    { n := E.ω.width
      U := E.signal
      Bm := neutralHead E.ω E.R p a
      Dir := fun D f =>
        ∃ b ρ : LambdaField⟦X⟧, (∀ n, E.ω.width < n → coeff n b = 0) ∧ coeff E.ω.width b = 0 ∧
          (∀ n, n < a * p → coeff n f = 0) ∧
          IsVariation D (Prof.span (cellProfile (E.ω.compose E.R)).2) jtSeries f ∧
          ∀ n, n ≤ E.M * p + E.ω.width →
            coeff n (gammaPair (E.ω.compose E.R) * (jtSeries * f)) =
              coeff n (X ^ (a * p) * b * gridExpand p ρ)
      dlog := fun D f h j => by
        obtain ⟨b, ρ, hb, hbw, hfl, hvar, hΓ⟩ := h
        have h1 := dlog_end_neutral_le E.hω E.hp E.hf2 E.hph E.hph' E.hA E.hR E.hspA E.hspR E.hMN
          E.hRrow E.hσ E.hHc E.hσ' E.hHc' E.hLc D E.ha E.haM hb hbw hfl hvar hΓ j
        change FSmall fpr (coeff (a * p + (j : ℕ)) ((diagU (E.ω.compose E.A))⁻¹ *
            serD D (diagU (E.ω.compose E.A))) +
          (neutralHead E.ω E.R p a *ᵥ fun i : Fin (E.ω.width + 1) => coeff (a * p + (i : ℕ)) f) j)
        rw [h1]
        have h0 : -(neutralHead E.ω E.R p a *ᵥ
              fun i : Fin (E.ω.width + 1) => coeff (a * p + (i : ℕ)) f) j +
            (neutralHead E.ω E.R p a *ᵥ
              fun i : Fin (E.ω.width + 1) => coeff (a * p + (i : ℕ)) f) j = 0 := by ring
        rw [h0]
        exact FSmall.zero hf }
  s := E.s
  t := E.t
  N := E.N
  hω := E.hω
  hp := E.hp
  hf2 := E.hf2
  hph := E.hph
  hA := E.hA
  hR := E.hR
  hspR := E.hspR
  hRrow := E.hRrow
  ha1 := E.ha
  haN := by have := E.haM; have := E.hMN; omega
  hn := rfl
  hU := rfl
  hBm := castMat_self _ _

/-- **The direction of `endData_toStripEnd_le` along a reference strip, using `GriddedBelow p (E.M * p)` only.** -/
theorem endDir_child_le {p a : ℕ} {fpr : Lambda} (hf : Prime fpr) (E : EndData p a)
    (ωE : MarkedInner) (RE : Diagram) {W : LambdaField⟦X⟧}
    (x : Fin (ωE.width + 1) → LambdaField) (hx : rhoRow ωE.width W ⬝ᵥ x = 0)
    (hwK : E.ω.width = ωE.width)
    (hgrid : GriddedBelow p (E.M * p)
      (gammaPair (E.ω.compose E.R) * (gammaPair (ωE.compose RE))⁻¹))
    {D : DerOn LambdaField}
    (hvar : IsVariation D (Prof.span (cellProfile (E.ω.compose E.R)).2) jtSeries
      (fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x)) :
    (endData_toStripEnd_le hf E).C.Dir D
      (fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x) := by
  have hp0 : p ≠ 0 := by have := E.hf2; omega
  have hw : E.ω.width < p := width_lt_of_legal E.hω E.hp
  have hE0 : constantCoeff (gammaPair (ωE.compose RE)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  obtain ⟨ρ, hρ⟩ := gammaDir_of_gridded_shift hp0
    (jt_mul_fcirc_eq (p := p) hE0 ωE.width a x) hgrid
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p E.ha
  refine ⟨bSeries W ωE.width x, ρ,
    fun n hn => coeff_bSeries_of_gt W _ x (by rw [← hwK]; exact hn),
    by rw [hwK]; exact coeff_bSeries_w_zero W _ x hx,
    fun n hn => coeff_fcirc_lt _ W _ a p x hn, hvar, fun n hn => hρ n (by omega)⟩

/-- **Bounded-degree `hY_inr_gen`**: proves `(childOf hf (Sum.inr T.toTermData)).Dir` using only
`GriddedBelow p (T.M * p)` on `Γ_K / Γ_E`. -/
theorem hY_inr_gen_le {p a m : ℕ} {fpr : Lambda} (hf : Prime fpr) (T : TermDataStrip fpr p a)
    (ωE : MarkedInner) (RE : Diagram) {W : LambdaField⟦X⟧} (hwK : T.ω.width = ωE.width)
    (P : (Fin (ωE.width + 1) → LambdaField) → Prop) (hm : T.N * p + T.ω.width ≤ m)
    (hgrid : GriddedBelow p (T.M * p)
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
  obtain ⟨ρ, hρ⟩ := gammaDir_of_gridded_shift hp0
    (jt_mul_fcirc_eq (p := p) hE0 ωE.width a x) hgrid
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p T.ha
  have hdc := deriv_c_zero_le T.hω T.hp T.hf2 T.hph T.hph' T.hR T.hspR T.hMN T.hRrow T.hσ T.hHc
    T.hσ' T.hHc' D T.ha (b := bSeries W ωE.width x) (ρ := ρ)
    (fun n hn => coeff_bSeries_of_gt W _ x (by rw [← hwK]; exact hn))
    (by rw [hwK]; exact coeff_bSeries_w_zero W _ x hx) hlow hDH (fun n hn => hρ n (by omega))
  have hc0 : coeff 0 T.c = 1 := by
    rw [T.hHc 0, zero_mul, zero_add]; exact div_self T.hσ
  have hDc : ∀ k ≤ Prof.span (cellProfile T.A).2, D (coeff k T.c) = 0 := by
    intro k hk
    rw [T.span_eq] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hc0, derOn_map_one D]
    · exact hdc k hk1 hk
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
    fun n (hn : n < p) => hlow n (by omega), hreg x hP hx D hlocD hv, ?_, hlow, ?_⟩
  · change D (coeff T.M (T.c * T.l)) = 0
    have h2 : coeff T.M (T.c * T.l) = coeff (Prof.span (cellProfile T.A).2) (T.c * T.l) := by
      rw [T.span_eq]
    rw [h2]; exact hDχ
  · intro n (hn : n < Prof.span (cellProfile (T.ω.compose T.R)).2)
    exact hv n (by omega)
  · change coeff a (T.l⁻¹ * serD D T.l) = 0
    refine coeff_dlog_zero_of_coeff D fun k hk => hlD k (by rw [T.span_eq]; omega)

end SkewRestorationClock.Grid
