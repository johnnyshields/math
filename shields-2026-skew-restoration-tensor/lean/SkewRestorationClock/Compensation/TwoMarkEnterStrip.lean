/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkEnterStrip.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2Direction
import SkewRestorationClock.Compensation.Comp2PairSource
import SkewRestorationClock.Compensation.Comp2PairChartRun
import SkewRestorationClock.Cell.TwoStartsChart
import SkewRestorationClock.Strip.DirC
import SkewRestorationClock.Strip.Bounds
import SkewRestorationClock.Strip.WordsStripBelow
import SkewRestorationClock.Strip.RowOuter
import SkewRestorationClock.Probes.PrivateReturnFinal
import SkewRestorationClock.Grid.PrivateBands
import SkewRestorationClock.Grid.SigmaPort
import SkewRestorationClock.Domino.OrderedMotion2
import SkewRestorationClock.Domino.PeriodSumDominoCharts
import SkewRestorationClock.Operators.Motion

/-!
# Strip comparisons for entering lifts

On the lifts of `eq:lifts`, each reading of a composite agrees below `M p` with the
corresponding reading of every composite through that mark. The paired identity transports
this agreement to the Schur mate of the source.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Grid SkewRestorationClock.Probes SkewRestorationClock.Domino
  SkewRestorationClock.Cell

private theorem proj_read_cast {m m' : ℕ} (hm : m = m')
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (v : LambdaField⟦X⟧)
    (k : ℕ) (hk : k < m + 1) (hk' : k < m' + 1) :
    (projOp m L jtSeries *ᵥ coeffVec m v) ⟨k, hk⟩ =
      (projOp m' (hm ▸ L) jtSeries *ᵥ coeffVec m' v) ⟨k, hk'⟩ := by
  subst m'
  rfl

section StripLift

/-- **`deriv_unitU_coarse` needing `D c_i = 0` only for `i < Prof.span P`** (since `Fin.last` is
not a selected row). -/
theorem deriv_unitU_coarse_lt {n : ℕ} (P : Profile n) {Hc : LambdaField⟦X⟧}
    {Lc : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span P) Hc) Lc (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P)))
    (D : DerOn LambdaField) (hD : ∀ i < Prof.span P, D (coeff i Hc) = 0) :
    ∀ k ≤ Prof.span P, D (coeff k (unitU (Prof.span P) Lc Hc)) = 0 := by
  have hS := isStripSignal_smul_unitU hLc (Prof.properPadded_zero_notMem P)
    (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  have hcut : ((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ Prof.span P).card =
      ((Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ Prof.span P).card := by
    rw [Finset.filter_true_of_mem (fun i _ => by have := i.2; omega),
      Finset.filter_true_of_mem (fun i _ => by have := i.2; omega),
      Finset.card_image_of_injective _ (Prof.properRow_injective P),
      Finset.card_image_of_injective _ (Prof.properCol_injective P)]
  have h0 : coeff 0 (unitU (Prof.span P) Lc Hc) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_unitU _ _ (hLc.row_eq_zero 0 (Prof.properPadded_zero_notMem P))
  have key := strip_unique_below (u := serD D (unitU (Prof.span P) Lc Hc)) (v := 0) hLc
    (q := Prof.span P) hcut
    (by rw [coeff_serD, h0, derOn_map_one D]; simp)
    (fun k hkq hk0 hknot => by rw [coeff_serD, hS.supp k hk0 hknot, map_zero])
    (fun k _ _ _ => by simp)
    (fun i hi _ => by
      have hi_lt : (i : ℕ) < Prof.span P := by
        have hne : i ≠ Fin.last (Prof.span P) := fun h =>
          Prof.properPadded_last_notMem P (h ▸ hi)
        exact Fin.val_lt_last hne
      have h1 : coeff i (serD D (Hc * unitU (Prof.span P) Lc Hc)) = 0 := by
        rw [coeff_serD, hS.vanish i hi, map_zero]
      rw [serD_mul, map_add] at h1
      have h2 : coeff i (serD D Hc * unitU (Prof.span P) Lc Hc) = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [coeff_serD, hD x.1 (by omega), zero_mul]
      rw [h2, zero_add] at h1
      exact h1)
    (fun i _ _ => by simp)
  intro k hk
  have := key ⟨k, by omega⟩ (by simpa using hk)
  rw [coeff_serD] at this
  simpa using this

/-- **Coarse letters are killed by a lift below `M p`**: `Strip.deriv_c_zero` with `hDH` and `hΓ`
needed only below `M * p` (`M < N`), concluding `D (coeff j c) = 0` for `1 ≤ j < M`. -/
theorem deriv_c_zero_below {ω : MarkedInner} {s t s' t' p M N : ℕ} {R : Diagram}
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
    (hDH : ∀ n, n < M * p → coeff n (serD D jtSeries) = coeff n (jtSeries * f))
    (hΓ : ∀ n, n < M * p → coeff n (gammaPair (ω.compose R) * (jtSeries * f)) =
      coeff n (X ^ (a * p) * b * gridExpand p ρ)) :
    ∀ j, 1 ≤ j → j < M → D (coeff j c) = 0 := by
  intro j hj1 hjM
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := width_lt_of_legal hω hp
  set A := rowOuter j hj1 with hAdef
  have hA := rowOuter_connected j hj1
  have hspA := span_rowOuter j hj1
  have hAY := wordY_rowOuter j hj1
  have hAX := wordX_rowOuter j hj1
  have hstrip := strip_formula hω hp hf2 hph hA hR hspA hspR (by omega : j ≤ N) hRrow
    (l := 1) (Hc := c) hσ hHc (by simp) (fun i hi1 hi hy => by rw [coeff_one, if_neg (by omega)])
    (fun i hi hx => by rw [hAX i hi] at hx; omega)
  have hstrip' := strip_formula_turned hω hp hf2 hph' hA hR hspA hspR (by omega : j ≤ N) hRrow
    (l := 1) (Hc := c') hσ' hHc' (by simp)
    (fun i hi1 hi hy => by rw [coeff_one, if_neg (by omega)])
    (fun i hi hx => by rw [wordX_rotate hA (by omega), hspA, hAY _ (by omega)] at hx; omega)
  have hMp : 0 < M * p := Nat.mul_pos (by omega) hp0
  have hpMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hpa : p ≤ a * p := Nat.le_mul_of_pos_left p ha
  have hD0 : ∀ n ≤ ω.width, D (coeff n jtSeries) = 0 := by
    intro n hn
    rw [← coeff_serD, hDH n (by omega), coeff_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    rw [hf j.2 (by omega), mul_zero]
  have hjb : j * p + ω.width < M * p := by
    have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hjM
    rw [Nat.add_mul, one_mul] at this
    omega
  have hf1 : ∀ n, n < p → coeff n f = 0 := fun n hn => hf n (by
    have : p ≤ a * p := Nat.le_mul_of_pos_left p ha
    omega)
  have hdchi := deriv_chi_lift_gen hω hp hf2 hA hspA (R := R) D hb hbw
    hstrip hstrip' (fun n hn => hDH n (by omega)) hf1 (ρ := ρ) (a := a)
    (fun n hn => hΓ n (by omega))
  obtain ⟨hc1, hχ1, hchi⟩ := chi_formula hω hp hf2 hph hA hR hspA hspR (by omega : j < N) hRrow
    hσ hHc (l := 1) (by simp) (fun i hi1 hi hy => by rw [coeff_one, if_neg (by omega)])
    (fun i hi hx => by rw [hAX i hi] at hx; omega) (by rw [coeff_one, if_neg (by omega)])
  rw [mul_one] at hchi
  have hα0 := alpha_low hω hp hf2 hph hR hspR (by omega : 1 < N) hRrow hσ hHc D hD0
  rw [hchi, Strip.derOn_mul, hα0] at hdchi
  set α := coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c
  have hαne : α ≠ 0 := div_ne_zero hχ1 hc1
  have : α * D (coeff j c) = 0 := by simpa using hdchi
  exact (mul_eq_zero.mp this).resolve_left hαne

/-- Plain-reading part of `proj_eq_of_strip_lift`: two composites over the same `ω` agree on
`ξ = z^{a p} b / W` below `M * p`. -/
theorem proj_eq_of_strip_lift_plain {ω : MarkedInner} {p M N : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf2 : 2 ≤ p) {A₁ A₂ R : Diagram} (hA₁ : IsConnectedSkew A₁)
    (hA₂ : IsConnectedSkew A₂) (hR : IsConnectedSkew R) (hspA₁ : span A₁ = M)
    (hspA₂ : span A₂ = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    {a : ℕ} (ha : 1 ≤ a) {b W ρ_W : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width ≤ n → coeff n b = 0)
    (hW : constantCoeff W ≠ 0) (hρ0 : constantCoeff ρ_W ≠ 0)
    (hWstrip : AgreeBelow (M * p) W (jtSeries * gammaPair (ω.compose R) * gridExpand p ρ_W)) :
    let P₁ := (cellProfile (ω.compose A₁)).2
    let P₂ := (cellProfile (ω.compose A₂)).2
    let ξ := (X : LambdaField⟦X⟧) ^ (a * p) * b * W⁻¹
    ∀ k (hk₁ : k < Prof.span P₁ + 1) (hk₂ : k < Prof.span P₂ + 1), k < M * p →
      (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries *ᵥ
          coeffVec (Prof.span P₁) ξ) ⟨k, hk₁⟩ =
        (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *ᵥ
          coeffVec (Prof.span P₂) ξ) ⟨k, hk₂⟩ := by
  intro P₁ P₂ ξ
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := width_lt_of_legal hω hp
  have hC₁ := hω.isConnectedSkew_compose hA₁
  have hC₂ := hω.isConnectedSkew_compose hA₂
  have hs₁ : Prof.span P₁ = M * p + ω.width := by
    rw [span_cellProfile hC₁, span_compose_nat hω hp hA₁, hspA₁]
  have hs₂ : Prof.span P₂ = M * p + ω.width := by
    rw [span_cellProfile hC₂, span_compose_nat hω hp hA₂, hspA₂]
  have hξ0 : constantCoeff ξ = 0 := by
    simp only [ξ, map_mul, map_pow, constantCoeff_X, zero_pow (by nlinarith : a * p ≠ 0),
      zero_mul]
  obtain ⟨D, hD⟩ := exists_variation_series (M * p + ω.width) ξ hξ0
  have hD1 : IsVariation D (Prof.span P₁) jtSeries ξ := fun n hn => hD n (by omega)
  have hD2 : IsVariation D (Prof.span P₂) jtSeries ξ := fun n hn => hD n (by omega)
  have hξlt : ∀ n, n < a * p → coeff n ξ = 0 := by
    intro n hn
    simp only [ξ, mul_assoc, coeff_X_pow_mul', if_neg (by omega : ¬ a * p ≤ n)]
  have hΓ_ag : ∀ n, n < M * p → coeff n (gammaPair (ω.compose R) * (jtSeries * ξ)) =
      coeff n (X ^ (a * p) * b * gridExpand p ρ_W⁻¹) := by
    have hHG0 : constantCoeff (jtSeries * gammaPair (ω.compose R) * gridExpand p ρ_W) ≠ 0 := by
      rw [map_mul, map_mul, constantCoeff_jtSeries, constantCoeff_gammaPair, one_mul, one_mul,
        gridExpand_eq_expand hp0.ne', constantCoeff_expand]
      exact hρ0
    have hinv := hWstrip.inv hW hHG0
    have h1 := (AgreeBelow.refl (M * p) (gammaPair (ω.compose R) * jtSeries *
      (X ^ (a * p) * b))).mul hinv
    intro n hn
    have key := h1 n hn
    have he1 : gammaPair (ω.compose R) * (jtSeries * ξ) =
        gammaPair (ω.compose R) * jtSeries * (X ^ (a * p) * b) * W⁻¹ := by
      simp only [ξ]; ring
    have he2 : gammaPair (ω.compose R) * jtSeries * (X ^ (a * p) * b) *
        (jtSeries * gammaPair (ω.compose R) * gridExpand p ρ_W)⁻¹ =
        X ^ (a * p) * b * gridExpand p ρ_W⁻¹ := by
      have hHG : constantCoeff (jtSeries * gammaPair (ω.compose R)) ≠ 0 := by
        rw [map_mul, constantCoeff_jtSeries, constantCoeff_gammaPair]; simp
      rw [PowerSeries.mul_inv_rev, gridExpand_eq_expand hp0.ne' ρ_W,
        ← expand_inv hp0.ne' ρ_W hρ0, ← gridExpand_eq_expand hp0.ne' ρ_W⁻¹]
      have hmul : (jtSeries * gammaPair (ω.compose R)) *
          (jtSeries * gammaPair (ω.compose R))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hHG
      calc gammaPair (ω.compose R) * jtSeries * (X ^ (a * p) * b) *
            (gridExpand p ρ_W⁻¹ * (jtSeries * gammaPair (ω.compose R))⁻¹)
          = (X ^ (a * p) * b * gridExpand p ρ_W⁻¹) *
              ((jtSeries * gammaPair (ω.compose R)) *
                (jtSeries * gammaPair (ω.compose R))⁻¹) := by ring
        _ = X ^ (a * p) * b * gridExpand p ρ_W⁻¹ := by rw [hmul, mul_one]
    rw [he1, key, he2]
  obtain ⟨l₁, -, c₁, hl10, -, hst₁, -, -, -, -, ⟨Lc₁, hLc₁, hl1_eq⟩, ⟨s₁, t₁, hph₁, hσ₁, hHc₁⟩⟩ :=
    lem_strip hω hp hf2 hA₁ hR hspA₁ hspR hMN hRrow
  obtain ⟨l₂, -, c₂, hl20, -, hst₂, -, -, -, -, ⟨Lc₂, hLc₂, hl2_eq⟩, ⟨s₂, t₂, hph₂, hσ₂, hHc₂⟩⟩ :=
    lem_strip hω hp hf2 hA₂ hR hspA₂ hspR hMN hRrow
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  obtain ⟨s'0, t'0, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs'0, -, ht'0, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph'
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs'0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht'0
  have hRr := isConnectedSkew_rotate hR
  have hσ' : coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0 :=
    sigma_port_ne_zero hωr hpr hph' hRr
  let c' : LambdaField⟦X⟧ := PowerSeries.mk fun i =>
    coeff (i * p + s') (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case))
  have hHc' : ∀ i, coeff i c' =
      coeff (i * p + s') (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
        coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) :=
    fun i => coeff_mk _ _
  have hdc₁ := deriv_c_zero_below hω hp hf2 hph₁ hph' hR hspR hMN hRrow hσ₁ hHc₁ hσ' hHc' D ha
    (fun n hn => hb n (by omega)) (hb _ le_rfl) hξlt (fun n hn => hD n (by omega)) hΓ_ag
  have hdc₂ := deriv_c_zero_below hω hp hf2 hph₂ hph' hR hspR hMN hRrow hσ₂ hHc₂ hσ' hHc' D ha
    (fun n hn => hb n (by omega)) (hb _ le_rfl) hξlt (fun n hn => hD n (by omega)) hΓ_ag
  have hc1_0 : coeff 0 c₁ = 1 := by rw [hHc₁ 0, zero_mul, zero_add, div_self hσ₁]
  have hc2_0 : coeff 0 c₂ = 1 := by rw [hHc₂ 0, zero_mul, zero_add, div_self hσ₂]
  have hspA1p : Prof.span (cellProfile A₁).2 = M := by rw [span_cellProfile hA₁, hspA₁]
  have hspA2p : Prof.span (cellProfile A₂).2 = M := by rw [span_cellProfile hA₂, hspA₂]
  have hDl1 : ∀ k < M, D (coeff k l₁) = 0 := by
    intro k hk
    rw [hl1_eq]
    exact deriv_unitU_coarse_lt (cellProfile A₁).2 hLc₁ D (fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [hc1_0, derOn_map_one D]
      · exact hdc₁ i hi0 (by rw [← hspA1p]; exact hi)) k (by rw [hspA1p]; exact hk.le)
  have hDl2 : ∀ k < M, D (coeff k l₂) = 0 := by
    intro k hk
    rw [hl2_eq]
    exact deriv_unitU_coarse_lt (cellProfile A₂).2 hLc₂ D (fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [hc2_0, derOn_map_one D]
      · exact hdc₂ i hi0 (by rw [← hspA2p]; exact hi)) k (by rw [hspA2p]; exact hk.le)
  have hL1 := Prof.isPaddedInverse_properPaddedInverse P₁
  have hL2 := Prof.isPaddedInverse_properPaddedInverse P₂
  have h01 := Prof.properPadded_zero_notMem P₁
  have h02 := Prof.properPadded_zero_notMem P₂
  have hl1 := Prof.properPadded_last_notMem P₁
  have hl2 := Prof.properPadded_last_notMem P₂
  have hU1 : constantCoeff (unitU (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL1.row_eq_zero 0 h01)]; exact one_ne_zero
  have hU2 : constantCoeff (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL2.row_eq_zero 0 h02)]; exact one_ne_zero
  have hγ : constantCoeff (diagU (ω.compose R)) ≠ 0 := by
    rw [constantCoeff_diagU]; exact one_ne_zero
  have grid_ne {l : LambdaField⟦X⟧} (hl : coeff 0 l = 1) :
      constantCoeff (gridExpand p l) ≠ 0 := by
    rw [gridExpand_eq_expand hp0.ne', constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply, hl]
    exact one_ne_zero
  have hgl1 := grid_ne hl10
  have hgl2 := grid_ne hl20
  have hdlog_eq : ∀ {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
      (hDl : ∀ k < M, D (coeff k l) = 0) (k : ℕ), k < M * p →
      coeff k ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
        serD D (diagU (ω.compose R) * gridExpand p l)) =
      coeff k ((diagU (ω.compose R))⁻¹ * serD D (diagU (ω.compose R))) := by
    intro l hl0 hDl k hk
    rw [Ribbon.logDeriv_mul D hγ (grid_ne hl0), map_add]
    have hz : coeff k ((gridExpand p l)⁻¹ * serD D (gridExpand p l)) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [coeff_serD]
      by_cases hd : p ∣ x.2
      · obtain ⟨q, hq⟩ := hd
        have hqM : q < M := by
          have : q * p < M * p := by rw [← mul_comm p q, ← hq]; omega
          exact Nat.lt_of_mul_lt_mul_right this
        rw [hq, mul_comm p q, coeff_gridExpand_mul_left hp0, hDl q hqM, mul_zero]
      · rw [coeff_gridExpand_of_not_dvd _ hd, map_zero, mul_zero]
    rw [hz, add_zero]
  intro k hk₁ hk₂ hk
  have pl1 := congrFun (partial_log_unit D hL1 hl1 hD1) ⟨k, hk₁⟩
  have pl2 := congrFun (partial_log_unit D hL2 hl2 hD2) ⟨k, hk₂⟩
  simp only [coeffVec_apply, Pi.neg_apply] at pl1 pl2
  have c1_eq := coeff_logDeriv_congr (m := M * p - 1) D hU1 (by rw [map_mul]; exact mul_ne_zero hγ hgl1)
    (fun n hn => hst₁ n (by omega)) k (by omega)
  have c2_eq := coeff_logDeriv_congr (m := M * p - 1) D hU2 (by rw [map_mul]; exact mul_ne_zero hγ hgl2)
    (fun n hn => hst₂ n (by omega)) k (by omega)
  have e1 : (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries *ᵥ
      coeffVec (Prof.span P₁) ξ) ⟨k, hk₁⟩ =
      -coeff k ((diagU (ω.compose R))⁻¹ * serD D (diagU (ω.compose R))) := by
    rw [← neg_eq_iff_eq_neg.mpr pl1, c1_eq, hdlog_eq hl10 hDl1 k hk]
  have e2 : (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *ᵥ
      coeffVec (Prof.span P₂) ξ) ⟨k, hk₂⟩ =
      -coeff k ((diagU (ω.compose R))⁻¹ * serD D (diagU (ω.compose R))) := by
    rw [← neg_eq_iff_eq_neg.mpr pl2, c2_eq, hdlog_eq hl20 hDl2 k hk]
  rw [e1, e2]

/-- **Both readings of two composites over the same `ω` agree on `ξ = z^{a p} b / W` below `M * p`.** -/
theorem proj_eq_of_strip_lift {ω : MarkedInner} {p M N : ℕ} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf2 : 2 ≤ p) {A₁ A₂ R : Diagram} (hA₁ : IsConnectedSkew A₁) (hA₂ : IsConnectedSkew A₂)
    (hR : IsConnectedSkew R) (hspA₁ : span A₁ = M) (hspA₂ : span A₂ = M) (hspR : span R = N)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    {a : ℕ} (ha : 1 ≤ a) {b W ρ_W : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width ≤ n → coeff n b = 0)
    (hW : constantCoeff W ≠ 0) (hρ0 : constantCoeff ρ_W ≠ 0)
    (hWstrip : AgreeBelow (M * p) W (jtSeries * gammaPair (ω.compose R) * gridExpand p ρ_W)) :
    let P₁ := (cellProfile (ω.compose A₁)).2
    let P₂ := (cellProfile (ω.compose A₂)).2
    let ξ := (X : LambdaField⟦X⟧) ^ (a * p) * b * W⁻¹
    (∀ k (hk₁ : k < Prof.span P₁ + 1) (hk₂ : k < Prof.span P₂ + 1), k < M * p →
      (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries *ᵥ
          coeffVec (Prof.span P₁) ξ) ⟨k, hk₁⟩ =
        (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *ᵥ
          coeffVec (Prof.span P₂) ξ) ⟨k, hk₂⟩) ∧
    (∀ k (hk₁ : k < Prof.span P₁ + 1) (hk₂ : k < Prof.span P₂ + 1), k < M * p →
      (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries *ᵥ
          coeffVec (Prof.span P₁) ξ) ⟨k, hk₁⟩ =
        (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries *ᵥ
          coeffVec (Prof.span P₂) ξ) ⟨k, hk₂⟩) := by
  refine ⟨proj_eq_of_strip_lift_plain hω hp hf2 hA₁ hA₂ hR hspA₁ hspA₂ hspR hMN hRrow ha hb hW hρ0
    hWstrip, ?_⟩
  intro k hk₁ hk₂ hk
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have hwR : ω.rotate.width = ω.width := MarkedInner.width_rotate ω
  have hC₁ := hω.isConnectedSkew_compose hA₁
  have hC₂ := hω.isConnectedSkew_compose hA₂
  have hCR := hω.isConnectedSkew_compose hR
  have key := proj_eq_of_strip_lift_plain hωr hpr hf2 (isConnectedSkew_rotate hA₁)
    (isConnectedSkew_rotate hA₂) (isConnectedSkew_rotate hR) (by rw [span_rotate]; exact hspA₁)
    (by rw [span_rotate]; exact hspA₂) (by rw [span_rotate]; exact hspR) hMN
    (wordY_rotate_row hR hspR hRrow) ha (fun n hn => hb n (by rw [← hwR]; exact hn)) hW hρ0
    (by rw [MarkedInner.rotate_compose hR.2.1 ω, gammaPair_rotate hCR]; exact hWstrip)
  have r1 := cellProfile_rotate hC₁
  have r2 := cellProfile_rotate hC₂
  rw [MarkedInner.rotate_compose hA₁.2.1 ω, r1] at key
  rw [MarkedInner.rotate_compose hA₂.2.1 ω, r2] at key
  have heq₁ : Prof.span (cellProfile (ω.compose A₁)).2.rotate =
      Prof.span (cellProfile (ω.compose A₁)).2 := Domino.span_rotate_eq _
  have heq₂ : Prof.span (cellProfile (ω.compose A₂)).2.rotate =
      Prof.span (cellProfile (ω.compose A₂)).2 := Domino.span_rotate_eq _
  have key' := key k (by simpa only [heq₁] using hk₁) (by simpa only [heq₂] using hk₂) hk
  have conv_rot : ∀ {n : ℕ} (P : Profile n) (hk_p : k < Prof.span P + 1)
      (hk_r : k < Prof.span P.rotate + 1)
      (hsp : Prof.span P.rotate = Prof.span P) (v : LambdaField⟦X⟧),
      (projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries *ᵥ
          coeffVec (Prof.span P.rotate) v) ⟨k, hk_r⟩ =
        (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries *ᵥ
          coeffVec (Prof.span P) v) ⟨k, hk_p⟩ := by
    intro n P hk_p hk_r hsp v
    simpa only [properPaddedInverse_rotate] using
      proj_read_cast hsp (Prof.properPaddedInverse P.rotate) v k hk_r hk_p
  rw [conv_rot _ hk₁ _ heq₁ _, conv_rot _ hk₂ _ heq₂ _] at key'
  exact key'

set_option maxHeartbeats 600000 in
/-- **The paired projections of `H` (`LH`) and `Z = T_E` (`LZ`) agree on `ξ = z^{a p} b / W`
below `M p`**, for `PF, PH` Schur-equal and `LZ = castBoard (cellProfile (χ.ω.compose T)).2`. -/
theorem paired_proj_mate_trial_agree_below {F : Diagram} {χ : Chart} {p w M : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hwid : χ.ω.width = w)
    (hspD : span χ.D = M) {r : ℕ} (PF PH : Profile (r + 1)) {u : ℤ × ℤ}
    (hFu : F = translate u PF.cells) (hS : PF.schur = PH.schur)
    {T : Diagram} (hT : IsConnectedSkew T) (hspT : span T = M)
    {a : ℕ} (ha : 1 ≤ a) {b : LambdaField⟦X⟧} (hb : ∀ n, w ≤ n → coeff n b = 0)
    (hspan : Prof.span PH = Prof.span PF)
    (hspanZ : Prof.span (cellProfile (χ.ω.compose T)).2 = Prof.span PF) :
    let m := Prof.span PF
    let LH := castBoard PH hspan
    let LZ := castBoard (cellProfile (χ.ω.compose T)).2 hspanZ
    let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
    let ξ := (X : LambdaField⟦X⟧) ^ (a * p) * b * W⁻¹
    ∀ k (hk : k < m + 1), k < M * p →
      ((projOp m LH jtSeries + projOp m (antiT LH) jtSeries) *ᵥ coeffVec m ξ) ⟨k, hk⟩ =
        ((projOp m LZ jtSeries + projOp m (antiT LZ) jtSeries) *ᵥ coeffVec m ξ) ⟨k, hk⟩ := by
  intro m LH LZ W ξ k hk hkMp
  obtain ⟨hχ, hper⟩ := hχp
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hFu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hp0 : 0 < p := by omega
  have hspPF : Prof.span PF = M * p + w := by
    change (PF.xi 0).toNat = _
    rw [← Prof.span_cells (P := PF), hspF, hspD, hwid]
  have hw0 : 0 < m := by change 0 < Prof.span PF; rw [hspPF]; nlinarith
  have hsum : projOp m (Prof.properPaddedInverse PF) jtSeries +
      projOp m (antiT (Prof.properPaddedInverse PF)) jtSeries =
      projOp m LH jtSeries + projOp m (antiT LH) jtSeries := by
    obtain ⟨CH, IH, _, hHp, h0H, hlH, _, _⟩ := castBoardPair PH hspan
    exact common_P_sum (Prof.isPaddedInverse_properPaddedInverse PF) hHp
      (Prof.properPadded_zero_notMem PF) h0H (Prof.properPadded_last_notMem PF) hlH
      (by rw [constantCoeff_jtSeries]; exact one_ne_zero)
      (chi_of_profiles PF PH hS hspan) (exists_letter_derivation m) (exists_variation m)
  rw [← hsum]
  have hG_eq := common_G_of_schur_eq PF PH hspan hS hw0
  have hW_eq : ∀ j, j ≤ m → coeff j W =
      coeff j (jtSeries * unitU m (Prof.properPaddedInverse PF) jtSeries *
        unitU m (antiT (Prof.properPaddedInverse PF)) jtSeries) := by
    intro j hj
    have hc : ∀ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField),
        jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries =
          jtSeries * (unitU m (antiT L) jtSeries * unitU m L jtSeries) := fun L => by ring
    change coeff j (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) = _
    rw [hc LH, hc (Prof.properPaddedInverse PF)]
    refine coeff_mul_congr (B := m + 1) (fun _ _ => rfl) (fun t ht => ?_) (by omega)
    have hcast : unitU m (antiT LH) jtSeries * unitU m LH jtSeries =
        unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries *
          unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries := by
      change unitU (Prof.span PF) (antiT (castBoard PH hspan)) jtSeries *
          unitU (Prof.span PF) (castBoard PH hspan) jtSeries = _
      unfold castBoard
      rw [unitU_antiT_cast, unitU_cast]
    rw [hcast]
    exact hG_eq t (by change t ≤ m; omega)
  let R := rowOuter (M + 1) (by omega)
  have hR := rowOuter_connected (M + 1) (by omega)
  have hspR := span_rowOuter (M + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY R i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi
  obtain ⟨lF, lF', -, hlF0, hlF'0, hstF, hstF', -⟩ :=
    lem_strip hω hper hp2 hχ.1 hR hspD hspR (by omega : M < M + 1) hRrow
  obtain ⟨t_c, ht_c⟩ := hch
  have hWF_strip : AgreeBelow (M * p) W
      (jtSeries * gammaPair (χ.ω.compose R) * gridExpand p (lF' * lF)) := by
    have h1 : ∀ n < M * p, coeff n (unitU m (Prof.properPaddedInverse PF) jtSeries) =
        coeff n (diagU (χ.ω.compose R) * gridExpand p lF) := fun n hn => by
      have := hstF n hn
      rwa [← forwardEnd_eq ht_c] at this
    have h2 : ∀ n < M * p, coeff n (unitU m (antiT (Prof.properPaddedInverse PF)) jtSeries) =
        coeff n (unitU (Prof.span (cellProfile (χ.ω.compose R)).2)
          (antiT (bdL (χ.ω.compose R))) jtSeries * gridExpand p lF') := fun n hn => by
      have := hstF' n hn
      rwa [← turnedEnd_eq ht_c] at this
    have hAg := ((AgreeBelow.refl (M * p) jtSeries).mul (fun n hn => h1 n hn)).mul
      (fun n hn => h2 n hn)
    intro n hn
    rw [hW_eq n (by change n ≤ Prof.span PF; rw [hspPF]; omega)]
    have e_lhs := hAg n hn
    have e_rhs : jtSeries * (diagU (χ.ω.compose R) * gridExpand p lF) *
        (unitU (Prof.span (cellProfile (χ.ω.compose R)).2)
          (antiT (bdL (χ.ω.compose R))) jtSeries * gridExpand p lF') =
        jtSeries * gammaPair (χ.ω.compose R) * gridExpand p (lF' * lF) := by
      unfold gammaPair
      rw [gridExpand_mul hp0]
      ring
    rwa [e_rhs] at e_lhs
  have hW0 : constantCoeff W ≠ 0 := by
    obtain ⟨CH, IH, _, hHp, h0H, hlH, _, _⟩ := castBoardPair PH hspan
    obtain ⟨hH', h0H', -⟩ := board_antiT hHp h0H hlH
    change constantCoeff (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ≠ 0
    rw [map_mul, map_mul, constantCoeff_jtSeries,
      Operators.constantCoeff_unitU _ _ (hHp.row_eq_zero 0 h0H),
      Operators.constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]
    simp
  have hρ0 : constantCoeff (lF' * lF) ≠ 0 := by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      hlF'0, hlF0]; simp
  obtain ⟨eqP, eqM⟩ := proj_eq_of_strip_lift hω hper hp2 hχ.1 hT hR hspD hspT hspR
    (by omega : M < M + 1) hRrow ha (fun n hn => hb n (by rw [← hwid]; exact hn)) hW0 hρ0
    hWF_strip
  have hcp : cellProfile (χ.ω.compose χ.D) = ⟨r + 1, PF⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm ht_c)
  have hspFc : Prof.span (cellProfile (χ.ω.compose χ.D)).2 = m := by rw [hcp]
  have hPF_eq : ∀ (v : LambdaField⟦X⟧),
      ((projOp m (Prof.properPaddedInverse PF) jtSeries +
        projOp m (antiT (Prof.properPaddedInverse PF)) jtSeries) *ᵥ coeffVec m v) ⟨k, hk⟩ =
      ((projOp (Prof.span (cellProfile (χ.ω.compose χ.D)).2)
          (Prof.properPaddedInverse (cellProfile (χ.ω.compose χ.D)).2) jtSeries +
        projOp (Prof.span (cellProfile (χ.ω.compose χ.D)).2)
          (antiT (Prof.properPaddedInverse (cellProfile (χ.ω.compose χ.D)).2)) jtSeries) *ᵥ
        coeffVec (Prof.span (cellProfile (χ.ω.compose χ.D)).2) v) ⟨k, by rw [hspFc]; exact hk⟩ := by
    intro v
    let read (Q : Σ n : ℕ, Profile n) : LambdaField :=
      if hkQ : k < Prof.span Q.2 + 1 then
        ((projOp (Prof.span Q.2) (Prof.properPaddedInverse Q.2) jtSeries +
          projOp (Prof.span Q.2) (antiT (Prof.properPaddedInverse Q.2)) jtSeries) *ᵥ
          coeffVec (Prof.span Q.2) v) ⟨k, hkQ⟩
      else 0
    have hkC : k < Prof.span (cellProfile (χ.ω.compose χ.D)).2 + 1 := by rwa [hspFc]
    have hkF : k < Prof.span PF + 1 := hk
    simpa only [read, dif_pos hkC, dif_pos hkF] using (congrArg read hcp).symm
  have hPZ_eq : ∀ (v : LambdaField⟦X⟧),
      ((projOp m LZ jtSeries + projOp m (antiT LZ) jtSeries) *ᵥ coeffVec m v) ⟨k, hk⟩ =
      ((projOp (Prof.span (cellProfile (χ.ω.compose T)).2)
          (Prof.properPaddedInverse (cellProfile (χ.ω.compose T)).2) jtSeries +
        projOp (Prof.span (cellProfile (χ.ω.compose T)).2)
          (antiT (Prof.properPaddedInverse (cellProfile (χ.ω.compose T)).2)) jtSeries) *ᵥ
        coeffVec (Prof.span (cellProfile (χ.ω.compose T)).2) v) ⟨k, by rw [hspanZ]; exact hk⟩ := by
    intro v
    simp only [Matrix.add_mulVec, Pi.add_apply, LZ, castBoard, Strip.antiT_cast]
    have hkp : k < Prof.span (cellProfile (χ.ω.compose T)).2 + 1 := by rwa [hspanZ]
    rw [proj_read_cast hspanZ (Prof.properPaddedInverse (cellProfile (χ.ω.compose T)).2) v k hkp hk,
      proj_read_cast hspanZ (antiT (Prof.properPaddedInverse (cellProfile (χ.ω.compose T)).2))
        v k hkp hk]
  rw [hPF_eq ξ, hPZ_eq ξ]
  simp only [Matrix.add_mulVec, Pi.add_apply]
  rw [eqP k (by rw [hspFc]; exact hk) (by rw [hspanZ]; exact hk) hkMp,
    eqM k (by rw [hspFc]; exact hk) (by rw [hspanZ]; exact hk) hkMp]

end StripLift

end SkewRestorationClock.Compensation
