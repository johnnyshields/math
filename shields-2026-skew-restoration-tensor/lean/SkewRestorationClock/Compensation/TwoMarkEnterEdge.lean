/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkEnterEdge.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkEnterLift
import SkewRestorationClock.Compensation.TwoMarkEnterStrip
import SkewRestorationClock.Compensation.TwoMarkEnterPrivate
import SkewRestorationClock.Compensation.Comp2Caps
import SkewRestorationClock.Compensation.TwoMarkRunSelf

/-!
# The entering edge in the two-mark compensation

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge» (`sec:compensation`,
`eq:lifts`, `eq:two-frames`, `eq:connection`, `eq:local-motion`, `lem:last-column`):

* `W_quotient_gridded_of_strip`: for `H` (`LH`), `F` (`PF`), and `Z = T_E`, `W_Z` agrees with
  `W_H` through degree `w`, and `W_Z * W_H⁻¹` is gridded below `M p`.
* `enteringEdgeEntrance_of_two_mark_boards`: given the paired agreement of `H` and `Z` below
  `M p` (`paired_proj_mate_trial_agree_below`), the neutral caps (`two_frames_of_caps`), the cuts
  at `i` and `0`, and the predecessor (`i - 1`) and first-head (`1`) evaluations on `H` and `Z`,
  concludes `EnteringEdgeEntrance S i` (`S.X i *ᵥ (S.U u *ᵥ coeffVec w x) = 0` for `u, x ∈ R_0`).
* The run lemmas consume this entrance to conclude `S.X i = 0`; they do not need a second copy of
  the board and lift hypotheses.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Probes SkewRestorationClock.Cell

section GriddedQuotient

set_option maxHeartbeats 600000 in
/-- **From `lem:strip` on `F` (`ω ∘ D`) and `T` (`ω ∘ T`)**, `W_Z` agrees with `W_H` through `w`
and `W_Z * W⁻¹` is gridded below `M * p` with constant coefficient `1`. -/
theorem W_quotient_gridded_of_strip {F : Diagram} {χ : Chart} {p w M : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hwid : χ.ω.width = w)
    (hspD : span χ.D = M) {r : ℕ} (PF PH : Profile (r + 1)) {u : ℤ × ℤ}
    (hFu : F = translate u PF.cells) (hS : PF.schur = PH.schur)
    {T : Diagram} (hT : IsConnectedSkew T) (hspT : span T = M)
    (hspan : Prof.span PH = Prof.span PF)
    (hspanZ : Prof.span (cellProfile (χ.ω.compose T)).2 = Prof.span PF) :
    let m := Prof.span PF
    let LH := castBoard PH hspan
    let LZ := castBoard (cellProfile (χ.ω.compose T)).2 hspanZ
    let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
    let WZ := jtSeries * unitU m LZ jtSeries * unitU m (antiT LZ) jtSeries
    (∀ n ≤ w, coeff n WZ = coeff n W) ∧
    GriddedBelow p (M * p) (WZ * W⁻¹) ∧
    GriddedBelow p (M * p) (W * WZ⁻¹) := by
  intro m LH LZ W WZ
  obtain ⟨hχ, hper⟩ := hχp
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hFu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hp0 : 0 < p := by omega
  have hspPF : Prof.span PF = M * p + w := by
    change (PF.xi 0).toNat = _
    rw [← Prof.span_cells (P := PF), hspF, hspD, hwid]
  have hw0 : 0 < m := by change 0 < Prof.span PF; rw [hspPF]; nlinarith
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
  obtain ⟨lT, lT', -, hlT0, hlT'0, hstT, hstT', -⟩ :=
    lem_strip hω hper hp2 hT hR hspT hspR (by omega : M < M + 1) hRrow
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
  have hWZ_eq_PZ : WZ = jtSeries *
      unitU (Prof.span (cellProfile (χ.ω.compose T)).2)
        (Prof.properPaddedInverse (cellProfile (χ.ω.compose T)).2) jtSeries *
      unitU (Prof.span (cellProfile (χ.ω.compose T)).2)
        (antiT (Prof.properPaddedInverse (cellProfile (χ.ω.compose T)).2)) jtSeries := by
    dsimp only [WZ, LZ, castBoard]
    rw [unitU_cast, unitU_antiT_cast]
  have hWZ_strip : AgreeBelow (M * p) WZ
      (jtSeries * gammaPair (χ.ω.compose R) * gridExpand p (lT' * lT)) := by
    have h1 : ∀ n < M * p, coeff n (unitU (Prof.span (cellProfile (χ.ω.compose T)).2)
          (Prof.properPaddedInverse (cellProfile (χ.ω.compose T)).2) jtSeries) =
        coeff n (diagU (χ.ω.compose R) * gridExpand p lT) := fun n hn => by
      have := hstT n hn
      simpa [diagU] using this
    have h2 : ∀ n < M * p, coeff n (unitU (Prof.span (cellProfile (χ.ω.compose T)).2)
          (antiT (Prof.properPaddedInverse (cellProfile (χ.ω.compose T)).2)) jtSeries) =
        coeff n (unitU (Prof.span (cellProfile (χ.ω.compose R)).2)
          (antiT (bdL (χ.ω.compose R))) jtSeries * gridExpand p lT') := fun n hn => by
      have := hstT' n hn
      simpa [bdL] using this
    have hAg := ((AgreeBelow.refl (M * p) jtSeries).mul (fun n hn => h1 n hn)).mul
      (fun n hn => h2 n hn)
    intro n hn
    rw [hWZ_eq_PZ]
    have e_lhs := hAg n hn
    have e_rhs : jtSeries * (diagU (χ.ω.compose R) * gridExpand p lT) *
        (unitU (Prof.span (cellProfile (χ.ω.compose R)).2)
          (antiT (bdL (χ.ω.compose R))) jtSeries * gridExpand p lT') =
        jtSeries * gammaPair (χ.ω.compose R) * gridExpand p (lT' * lT) := by
      unfold gammaPair
      rw [gridExpand_mul hp0]
      ring
    rwa [e_rhs] at e_lhs
  have hW_ne : constantCoeff W ≠ 0 := by
    obtain ⟨CH, IH, _, hHp, h0H, hlH, _, _⟩ := castBoardPair PH hspan
    obtain ⟨hH', h0H', -⟩ := board_antiT hHp h0H hlH
    change constantCoeff (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ≠ 0
    rw [map_mul, map_mul, constantCoeff_jtSeries,
      Operators.constantCoeff_unitU _ _ (hHp.row_eq_zero 0 h0H),
      Operators.constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]
    simp
  have hWZ_ne : constantCoeff WZ ≠ 0 := by
    obtain ⟨CZ, IZ, _, hZp, h0Z, hlZ, _, _⟩ := castBoardPair (cellProfile (χ.ω.compose T)).2 hspanZ
    obtain ⟨hZ', h0Z', -⟩ := board_antiT hZp h0Z hlZ
    change constantCoeff (jtSeries * unitU m LZ jtSeries * unitU m (antiT LZ) jtSeries) ≠ 0
    rw [map_mul, map_mul, constantCoeff_jtSeries,
      Operators.constantCoeff_unitU _ _ (hZp.row_eq_zero 0 h0Z),
      Operators.constantCoeff_unitU _ _ (hZ'.row_eq_zero 0 h0Z')]
    simp
  have hF1 : constantCoeff (lF' * lF) = 1 := by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      hlF'0, hlF0, mul_one]
  have hT1 : constantCoeff (lT' * lT) = 1 := by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      hlT'0, hlT0, mul_one]
  have hF0 : constantCoeff (lF' * lF) ≠ 0 := hF1.trans_ne one_ne_zero
  have hT0 : constantCoeff (lT' * lT) ≠ 0 := hT1.trans_ne one_ne_zero
  have hG0_ne : constantCoeff (jtSeries * gammaPair (χ.ω.compose R)) ≠ 0 := by
    rw [map_mul, constantCoeff_jtSeries, constantCoeff_gammaPair, mul_one]
    exact one_ne_zero
  have hgF_ne : constantCoeff (jtSeries * gammaPair (χ.ω.compose R) * gridExpand p (lF' * lF)) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hG0_ne (by
      rwa [gridExpand_eq_expand hp0.ne', constantCoeff_expand])
  have hgT_ne : constantCoeff (jtSeries * gammaPair (χ.ω.compose R) * gridExpand p (lT' * lT)) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hG0_ne (by
      rwa [gridExpand_eq_expand hp0.ne', constantCoeff_expand])
  have hquot_ag : AgreeBelow (M * p) (WZ * W⁻¹)
      (gridExpand p ((lT' * lT) * (lF' * lF)⁻¹)) := by
    have h1 := hWZ_strip.mul (hWF_strip.inv hW_ne hgF_ne)
    have e1 : (jtSeries * gammaPair (χ.ω.compose R) * gridExpand p (lT' * lT)) *
        (jtSeries * gammaPair (χ.ω.compose R) * gridExpand p (lF' * lF))⁻¹ =
        gridExpand p ((lT' * lT) * (lF' * lF)⁻¹) := by
      rw [PowerSeries.mul_inv_rev]
      calc
        _ = ((jtSeries * gammaPair (χ.ω.compose R)) *
              (jtSeries * gammaPair (χ.ω.compose R))⁻¹) *
            (gridExpand p (lT' * lT) * (gridExpand p (lF' * lF))⁻¹) := by ring
        _ = _ := by
          rw [PowerSeries.mul_inv_cancel _ hG0_ne, one_mul,
            gridExpand_eq_expand hp0.ne' (lT' * lT),
            gridExpand_eq_expand hp0.ne' (lF' * lF), ← expand_inv hp0.ne' _ hF0, ← map_mul,
            gridExpand_eq_expand hp0.ne' ((lT' * lT) * (lF' * lF)⁻¹)]
    rwa [e1] at h1
  have hquot_grid : GriddedBelow p (M * p) (WZ * W⁻¹) :=
    GriddedBelow.of_agree (fun k _ hk => coeff_gridExpand_of_not_dvd _ hk) hquot_ag
  have hquot_0 : constantCoeff (WZ * W⁻¹) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hquot_ag 0 (by nlinarith),
      coeff_zero_eq_constantCoeff_apply, gridExpand_eq_expand hp0.ne', constantCoeff_expand]
    rw [map_mul, PowerSeries.constantCoeff_inv, hT1, hF1, inv_one, mul_one]
  have hquot_low : ∀ n ≤ w, coeff n WZ = coeff n W := by
    intro n hn
    have e_WZ : WZ = (WZ * W⁻¹) * W := by
      rw [mul_assoc, PowerSeries.inv_mul_cancel W hW_ne, mul_one]
    rw [e_WZ]
    exact coeff_mul_congr (B := n + 1) (f := WZ * W⁻¹) (f' := 1) (g := W) (g' := W)
      (fun k hk => by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
            constantCoeff_one, hquot_0]
        · have hnd : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd hk0 h; omega
          rw [hquot_grid k (by have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega); omega) hnd,
            coeff_one, if_neg (by omega)])
      (fun _ _ => rfl) (Nat.lt_succ_self n) |>.trans (by simp)
  refine ⟨hquot_low, hquot_grid, ?_⟩
  have hinv := hquot_grid.inv hp0.ne' (by rw [hquot_0]; exact one_ne_zero)
  have e_inv : (WZ * W⁻¹)⁻¹ = W * WZ⁻¹ := by
    rw [PowerSeries.mul_inv_rev]
    have hinv_ne : constantCoeff W⁻¹ ≠ 0 := by
      rw [PowerSeries.constantCoeff_inv]
      exact inv_ne_zero hW_ne
    have hW_invinv : W⁻¹⁻¹ = W :=
      (PowerSeries.inv_eq_iff_mul_eq_one hinv_ne).2 (PowerSeries.mul_inv_cancel W hW_ne)
    rw [hW_invinv]
  rwa [e_inv] at hinv

end GriddedQuotient

section BoardEntrance

private theorem serD_X_pow (D : DerL) (n : ℕ) :
    serD D ((X : LambdaField⟦X⟧) ^ n) = 0 := by
  ext k
  rw [coeff_serD, coeff_X_pow]
  split_ifs <;> simp

private theorem matD_mulVec_leibniz {m : ℕ} (D : DerL)
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (v : Fin (m + 1) → LambdaField) (q : Fin (m + 1)) :
    D ((P *ᵥ v) q) = (matD D P *ᵥ v) q + (P *ᵥ (fun s => D (v s))) q :=
  congrFun (matD_mulVec D P v) q

private theorem blk_cut_mulVec_of_lt_zero {m w a : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (hw : a + (w + 1) ≤ m + 1)
    (hcut : ∀ r l, r < a + (w + 1) → a + (w + 1) ≤ l → Operators.ext P r l = 0)
    (v : Fin (m + 1) → LambdaField) (hv_lt : ∀ l : Fin (m + 1), (l : ℕ) < a → v l = 0)
    (q : Fin (w + 1)) :
    (P *ᵥ v) ⟨a + q, by have := q.2; omega⟩ =
      (blk P a a (w + 1) *ᵥ fun r : Fin (w + 1) => v ⟨a + r, by have := r.2; omega⟩) q := by
  simp only [Matrix.mulVec, dotProduct]
  have hsub : Finset.univ.image (winEmb (m := m) a w hw) =
      Finset.univ.filter fun l : Fin (m + 1) => a ≤ (l : ℕ) ∧ (l : ℕ) < a + (w + 1) := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, winEmb,
      Fin.ext_iff]
    constructor
    · rintro ⟨c, hc⟩; rw [← hc]; exact ⟨by omega, by have := c.2; omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(l : ℕ) - a, by omega⟩, ?_⟩
      change a + ((l : ℕ) - a) = (l : ℕ)
      omega
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image (winEmb (m := m) a w hw))) (fun l _ hl => by
    have hl' : ¬ (a ≤ (l : ℕ) ∧ (l : ℕ) < a + (w + 1)) := by
      intro hv
      exact hl (hsub.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    rcases lt_or_ge (l : ℕ) a with h1 | h1
    · rw [hv_lt l h1, mul_zero]
    · rw [← Operators.ext_fin P ⟨a + q, by have := q.2; omega⟩ l,
        hcut (a + q) l (by have := q.2; omega) (by omega), zero_mul])]
  rw [Finset.sum_image (fun x _ y _ hxy => winEmb_injective a w hw hxy)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [blk_apply_win P hw]
  rfl

private theorem enterLift_head {w k : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (x : LambdaField⟦X⟧) (q : Fin (w + 1)) :
    coeff (k + q) (X ^ k * bSeries W w (coeffVec w x) * W⁻¹) = coeff q x := by
  simpa only [fcirc, one_mul, coeffVec_apply] using
    coeff_fcirc_head hW (fun _ _ => rfl) 1 k (coeffVec w x) q

/-- A cut predecessor whose block differs from its neutral reference by a multiple of `E₀`
has the neutral action on the entering lift, with no earlier output. -/
theorem mate_nonpivot_head_of_native {m w k : ℕ} (hw : k + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hc1 : IsCut L k) (hc2 : IsCut L (k + (w + 1)))
    {W x : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (hx : rhoRow w W ⬝ᵥ coeffVec w x = 0)
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {c : LambdaField}
    (hA : blk (projOp m L jtSeries) k k (w + 1) = A + c • E0 w W) :
    let ξ := X ^ k * bSeries W w (coeffVec w x) * W⁻¹
    (∀ j (hj : j < m + 1), j < k → (projOp m L jtSeries *ᵥ coeffVec m ξ) ⟨j, hj⟩ = 0) ∧
      (fun q : Fin (w + 1) =>
        (projOp m L jtSeries *ᵥ coeffVec m ξ) ⟨k + q, by have := q.2; omega⟩) =
      A *ᵥ coeffVec w x := by
  intro ξ
  let P := projOp m L jtSeries
  have hlt (l : Fin (m + 1)) (hl : (l : ℕ) < k) : coeffVec m ξ l = 0 := by
    change coeff (l : ℕ) (X ^ k * bSeries W w (coeffVec w x) * W⁻¹) = 0
    rw [mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  have hb : (fun q : Fin (w + 1) => coeffVec m ξ ⟨k + q, by have := q.2; omega⟩) =
      coeffVec w x :=
    funext (enterLift_head hW x)
  have hc1' := cutAt_projOp_of_isCut L jtSeries hc1
  have hc2' := cutAt_projOp_of_isCut L jtSeries hc2
  constructor
  · intro j hj h
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge (l : ℕ) k with hl | hl
    · rw [hlt l hl, mul_zero]
    · rw [hc1' ⟨j, hj⟩ l h hl, zero_mul]
  · funext q
    have hq := blk_cut_mulVec_of_lt_zero P hw
      (fun _ _ h₁ h₂ => Grid.ext_eq_zero_of_cutAt hc2' h₁ h₂) (coeffVec m ξ) hlt q
    rw [hq, hb, hA, Matrix.add_mulVec, Matrix.smul_mulVec,
      E0_mulVec_of_mem W _ hx, smul_zero, add_zero]

set_option maxHeartbeats 1000000 in
/-- **The entering edge on the actual boards**: given paired agreement of `H` and `Z` below `M p`,
the initial caps for `two_frames_of_caps`, and the predecessor (`i - 1`) and first-head (`1`)
evaluations on `H` and `Z`, concludes `EnteringEdgeEntrance S i`. The mate reference is the
local neutral projection in the mate gauge, whether or not that reference occurs as a head of
the mate. -/
theorem enteringEdgeEntrance_of_two_mark_boards {m w M p i : ℕ} (hm : m = M * p + w)
    (hp : 0 < p) (hwp : w < p) (hi2 : 2 ≤ i) (hiM : i < M)
    {LH LZ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH CZ IZ : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlastH : Fin.last m ∉ IH)
    (hZ : IsPaddedInverse (mulMat m jtSeries) LZ CZ IZ) (h0Z : (0 : Fin (m + 1)) ∉ CZ)
    (hlastZ : Fin.last m ∉ IZ)
    (S : HeadSplit w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) M)
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C_A I_A : Finset (Fin (w + 1))}
    (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (hSA : S.A = projOpOf L_A jtSeries (unitU m LH jtSeries))
    (hBp : S.Bp i = blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1))
    (hBm : S.Bm i = blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1))
    (hlam : S.lamP i = 0 ∧ S.lamM i = 0)
    (hcutH0 : IsCut LH (w + 1) ∧ IsCut (antiT LH) (w + 1))
    (hcutHi : IsCut LH (i * p) ∧ IsCut LH (i * p + (w + 1)) ∧
      IsCut (antiT LH) (i * p) ∧ IsCut (antiT LH) (i * p + (w + 1)))
    (hcutZ0 : IsCut LZ (w + 1) ∧ IsCut (antiT LZ) (w + 1))
    (hcutZi : IsCut LZ (i * p) ∧ IsCut LZ (i * p + (w + 1)) ∧
      IsCut (antiT LZ) ((M - i) * p) ∧ IsCut (antiT LZ) ((M - i) * p + (w + 1)) ∧
      IsCut (antiT LZ) (i * p) ∧ IsCut (antiT LZ) (i * p + (w + 1)))
    (hZ_sym : blk (projOp m (antiT LZ) jtSeries) ((M - i) * p) ((M - i) * p) (w + 1) =
      blk (projOp m (antiT LZ) jtSeries) (i * p) (i * p) (w + 1))
    (hWZ_low : ∀ n ≤ w, coeff n (jtSeries * unitU m LZ jtSeries * unitU m (antiT LZ) jtSeries) =
      coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (hsum_cap : blk (projOp m LH jtSeries) 0 0 (w + 1) +
        blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) =
      blk (projOp m LZ jtSeries) 0 0 (w + 1) + blk (projOp m (antiT LZ) jtSeries) 0 0 (w + 1))
    (cA : InitialCap (blk (projOp m LH jtSeries) 0 0 (w + 1)) S.A)
    (cB : InitialCap (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) S.B)
    (cA' : InitialCap (blk (projOp m LZ jtSeries) 0 0 (w + 1))
      (blk (projOp m LZ jtSeries) (i * p) (i * p) (w + 1)))
    (cB' : InitialCap (blk (projOp m (antiT LZ) jtSeries) 0 0 (w + 1))
      (blk (projOp m (antiT LZ) jtSeries) (i * p) (i * p) (w + 1)))
    (h_agree : ∀ (a : ℕ) (b : LambdaField⟦X⟧), 1 ≤ a → (∀ n, w ≤ n → coeff n b = 0) →
      ∀ k (hk : k < m + 1), k < M * p →
        ((projOp m LH jtSeries + projOp m (antiT LH) jtSeries) *ᵥ
          coeffVec m ((X : LambdaField⟦X⟧) ^ (a * p) * b *
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)⁻¹)) ⟨k, hk⟩ =
        ((projOp m LZ jtSeries + projOp m (antiT LZ) jtSeries) *ᵥ
          coeffVec m ((X : LambdaField⟦X⟧) ^ (a * p) * b *
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)⁻¹)) ⟨k, hk⟩)
    (hPre_H : ∀ x : LambdaField⟦X⟧,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ coeffVec w x = 0 →
      let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
      let ξ := (X : LambdaField⟦X⟧) ^ ((i - 1) * p) * bSeries W w (coeffVec w x) * W⁻¹
      (∀ k (hk : k < m + 1), k < (i - 1) * p →
        (projOp m LH jtSeries *ᵥ coeffVec m ξ) ⟨k, hk⟩ = 0) ∧
      (fun q : Fin (w + 1) =>
        (projOp m LH jtSeries *ᵥ coeffVec m ξ) ⟨(i - 1) * p + q, by
          have : i * p ≤ M * p := Nat.mul_le_mul_right p hiM.le
          have : (i - 1) * p ≤ i * p := Nat.mul_le_mul_right p (Nat.sub_le i 1)
          have := q.2; omega⟩) =
        S.A *ᵥ coeffVec w x)
    (hPre_Hm : ∀ x : LambdaField⟦X⟧,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ coeffVec w x = 0 →
      let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
      let ξ := (X : LambdaField⟦X⟧) ^ ((i - 1) * p) * bSeries W w (coeffVec w x) * W⁻¹
      (∀ k (hk : k < m + 1), k < (i - 1) * p →
        (projOp m (antiT LH) jtSeries *ᵥ coeffVec m ξ) ⟨k, hk⟩ = 0) ∧
      (fun q : Fin (w + 1) =>
        (projOp m (antiT LH) jtSeries *ᵥ coeffVec m ξ) ⟨(i - 1) * p + q, by
          have : i * p ≤ M * p := Nat.mul_le_mul_right p hiM.le
          have : (i - 1) * p ≤ i * p := Nat.mul_le_mul_right p (Nat.sub_le i 1)
          have := q.2; omega⟩) =
        S.B *ᵥ coeffVec w x)
    (hPre_Z : ∀ x : LambdaField⟦X⟧,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ coeffVec w x = 0 →
      let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
      let ξ := (X : LambdaField⟦X⟧) ^ ((i - 1) * p) * bSeries W w (coeffVec w x) * W⁻¹
      (∀ k (hk : k < m + 1), k < (i - 1) * p →
        (projOp m LZ jtSeries *ᵥ coeffVec m ξ) ⟨k, hk⟩ = 0) ∧
      (fun q : Fin (w + 1) =>
        (projOp m LZ jtSeries *ᵥ coeffVec m ξ) ⟨(i - 1) * p + q, by
          have : i * p ≤ M * p := Nat.mul_le_mul_right p hiM.le
          have : (i - 1) * p ≤ i * p := Nat.mul_le_mul_right p (Nat.sub_le i 1)
          have := q.2; omega⟩) =
        blk (projOp m LZ jtSeries) (i * p) (i * p) (w + 1) *ᵥ coeffVec w x)
    (hPre_Zm : ∀ x : LambdaField⟦X⟧,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ coeffVec w x = 0 →
      let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
      let ξ := (X : LambdaField⟦X⟧) ^ ((i - 1) * p) * bSeries W w (coeffVec w x) * W⁻¹
      (∀ k (hk : k < m + 1), k < (i - 1) * p →
        (projOp m (antiT LZ) jtSeries *ᵥ coeffVec m ξ) ⟨k, hk⟩ = 0) ∧
      (fun q : Fin (w + 1) =>
        (projOp m (antiT LZ) jtSeries *ᵥ coeffVec m ξ) ⟨(i - 1) * p + q, by
          have : i * p ≤ M * p := Nat.mul_le_mul_right p hiM.le
          have : (i - 1) * p ≤ i * p := Nat.mul_le_mul_right p (Nat.sub_le i 1)
          have := q.2; omega⟩) =
        blk (projOp m (antiT LZ) jtSeries) (i * p) (i * p) (w + 1) *ᵥ coeffVec w x)
    (hFirst_H : ∀ u : LambdaField⟦X⟧,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ coeffVec w u = 0 →
      let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
      let f₁ := (X : LambdaField⟦X⟧) ^ p * bSeries W w (coeffVec w u) * W⁻¹
      (∀ k (hk : k < m + 1), k < p →
        (projOp m LH jtSeries *ᵥ coeffVec m f₁) ⟨k, hk⟩ = 0) ∧
      (fun q : Fin (w + 1) =>
        (projOp m LH jtSeries *ᵥ coeffVec m f₁) ⟨p + q, by
          have : 2 * p ≤ M * p := Nat.mul_le_mul_right p (by omega); have := q.2; omega⟩) =
        S.A *ᵥ coeffVec w u)
    (hFirst_Hm : ∀ u : LambdaField⟦X⟧,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ coeffVec w u = 0 →
      let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
      let f₁ := (X : LambdaField⟦X⟧) ^ p * bSeries W w (coeffVec w u) * W⁻¹
      (∀ k (hk : k < m + 1), k < p →
        (projOp m (antiT LH) jtSeries *ᵥ coeffVec m f₁) ⟨k, hk⟩ = 0) ∧
      (fun q : Fin (w + 1) =>
        (projOp m (antiT LH) jtSeries *ᵥ coeffVec m f₁) ⟨p + q, by
          have : 2 * p ≤ M * p := Nat.mul_le_mul_right p (by omega); have := q.2; omega⟩) =
        S.B *ᵥ coeffVec w u)
    (hFirst_Z : ∀ u : LambdaField⟦X⟧,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ coeffVec w u = 0 →
      let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
      let f₁ := (X : LambdaField⟦X⟧) ^ p * bSeries W w (coeffVec w u) * W⁻¹
      (∀ k (hk : k < m + 1), k < p →
        (projOp m LZ jtSeries *ᵥ coeffVec m f₁) ⟨k, hk⟩ = 0) ∧
      (fun q : Fin (w + 1) =>
        (projOp m LZ jtSeries *ᵥ coeffVec m f₁) ⟨p + q, by
          have : 2 * p ≤ M * p := Nat.mul_le_mul_right p (by omega); have := q.2; omega⟩) =
        blk (projOp m LZ jtSeries) (i * p) (i * p) (w + 1) *ᵥ coeffVec w u)
    (hFirst_Zm : ∀ u : LambdaField⟦X⟧,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ coeffVec w u = 0 →
      let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
      let f₁ := (X : LambdaField⟦X⟧) ^ p * bSeries W w (coeffVec w u) * W⁻¹
      (∀ k (hk : k < m + 1), k < p →
        (projOp m (antiT LZ) jtSeries *ᵥ coeffVec m f₁) ⟨k, hk⟩ = 0) ∧
      (fun q : Fin (w + 1) =>
        (projOp m (antiT LZ) jtSeries *ᵥ coeffVec m f₁) ⟨p + q, by
          have : 2 * p ≤ M * p := Nat.mul_le_mul_right p (by omega); have := q.2; omega⟩) =
        blk (projOp m (antiT LZ) jtSeries) (i * p) (i * p) (w + 1) *ᵥ coeffVec w u) :
    EnteringEdgeEntrance S i := by
  classical
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  obtain ⟨hZ', h0Z', hlZ'⟩ := board_antiT hZ h0Z hlastZ
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hUH : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hUH' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hUZ : constantCoeff (unitU m LZ jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hZ.row_eq_zero 0 h0Z)]; exact one_ne_zero
  have hUZ' : constantCoeff (unitU m (antiT LZ) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hZ'.row_eq_zero 0 h0Z')]; exact one_ne_zero
  let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
  let WZ := jtSeries * unitU m LZ jtSeries * unitU m (antiT LZ) jtSeries
  have hW : constantCoeff W ≠ 0 := by
    simp only [W, map_mul]; exact mul_ne_zero (mul_ne_zero hH0 hUH) hUH'
  have hE0_eq : E0 w WZ = E0 w W := E0_congr hWZ_low
  have hgram_eq : gram w WZ = gram w W := Operators.gram_congr hWZ_low
  let A' := blk (projOp m LZ jtSeries) (i * p) (i * p) (w + 1)
  let B' := blk (projOp m (antiT LZ) jtSeries) (i * p) (i * p) (w + 1)
  have hBA' : B' = adj (gram w W) A' := by
    have hmwa : i * p + (w + 1) + (M - i) * p = m + 1 := by
      have : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hiM.le]
      omega
    have hstar := blk_projOp_antiT_adj (w := w) hmwa (L := LZ) hcutZi.1 hcutZi.2.1
      hcutZi.2.2.1 hcutZi.2.2.2.1 hUZ hUZ'
    change blk (projOp m (antiT LZ) jtSeries) ((M - i) * p) ((M - i) * p) (w + 1) =
      adj (gram w WZ) A' at hstar
    exact hZ_sym.symm.trans (hstar.trans (by rw [hgram_eq]))
  obtain ⟨α, hframes⟩ := two_frames_of_caps hW S.A S.B A' B' _ _ _ _ rfl hBA'
    hsum_cap cA cB cA' cB'
  obtain ⟨r₁, hr₁⟩ := firstRow_diff_of_initialCap cA
  obtain ⟨r₂, hr₂⟩ := firstRow_diff_of_initialCap cB
  obtain ⟨r₁', hr₁'⟩ := firstRow_diff_of_initialCap cA'
  obtain ⟨r₂', hr₂'⟩ := firstRow_diff_of_initialCap cB'
  have hDZ_i : blk (projOp m (antiT LZ) jtSeries) ((M - i) * p) ((M - i) * p) (w + 1) -
      blk (projOp m (antiT LZ) jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r₂' := by
    rw [hZ_sym]
    exact hr₂'
  have hLA' : IsPaddedInverse (mulMat w jtSeries) (antiT L_A)
      (I_A.map Fin.revPerm.toEmbedding) (C_A.map Fin.revPerm.toEmbedding) := by
    have := hLA.antiT
    rwa [antiT_mulMat] at this
  have hSB : S.B = projOpOf (antiT L_A) jtSeries (unitU m (antiT LH) jtSeries) := by
    change adj (gram w W) S.A = _
    rw [hSA]
    exact local_projOpOf_adj hH0 hUH hUH' L_A
  have hmwa_i : i * p + (w + 1) + (M - i) * p = m + 1 := by
    have : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hiM.le]
    omega
  have hws_i : i * p + (w + 1) ≤ m + 1 := by omega
  have hw1 : w + 1 ≤ m + 1 := by omega
  have hAe0 : S.A *ᵥ e0 w = r₁ 0 • e0 w :=
    blk_mulVec_e0_of_firstRow _ _ r₁ hr₁ (blk_init_mulVec_e0 hH hw1)
  have hBe0 : S.B *ᵥ e0 w = r₂ 0 • e0 w :=
    blk_mulVec_e0_of_firstRow _ _ r₂ hr₂ (blk_init_mulVec_e0 hH' hw1)
  have hA'e : A' *ᵥ e0 w = r₁' 0 • e0 w :=
    blk_mulVec_e0_of_firstRow _ _ r₁' hr₁' (blk_init_mulVec_e0 hZ hw1)
  have hB'e : B' *ᵥ e0 w = r₂' 0 • e0 w :=
    blk_mulVec_e0_of_firstRow _ _ r₂' hr₂' (blk_init_mulVec_e0 hZ' hw1)
  have hIdem : (∃ csq : LambdaField, S.A * S.A = S.A + csq • E0 w W) ∧
      (∃ csq : LambdaField, S.B * S.B = S.B + csq • E0 w W) ∧
      (∃ csq : LambdaField, A' * A' = A' + csq • E0 w W) ∧
      (∃ csq : LambdaField, B' * B' = B' + csq • E0 w W) := by
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · simpa only [zero_smul, add_zero, hSA] using local_projOpOf_idem hLA hUH
    · simpa only [zero_smul, add_zero, hSB] using local_projOpOf_idem hLA' hUH'
    · simpa only [zero_smul, add_zero] using
        (blk_idem_board hZ h0Z hws_i hcutZi.1 hcutZi.2.1 hcutZ0.1).1
    · simpa only [zero_smul, add_zero] using
        (blk_idem_board hZ' h0Z' hws_i hcutZi.2.2.2.2.1 hcutZi.2.2.2.2.2 hcutZ0.2).1
  intro u x hu hx
  set c₀ : LambdaField := constantCoeff u
  set u_plus : LambdaField⟦X⟧ := u - c₀ • (1 : LambdaField⟦X⟧)
  have hu_plus0 : constantCoeff u_plus = 0 := by simp [u_plus, c₀]
  have hu_split : ∀ n ≤ w, coeff n (u - u_plus) = coeff n (c₀ • (1 : LambdaField⟦X⟧)) := by
    intro n _
    have : u - u_plus = c₀ • (1 : LambdaField⟦X⟧) := by simp [u_plus]
    rw [this]
  obtain ⟨D_u, hD_u⟩ := exists_variation_series m u_plus hu_plus0
  have hwm : w < m := by
    have : 2 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have zcut (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : IsCut L 0 :=
    fun _ _ h => absurd h (Nat.not_lt_zero _)
  have hcutIp := edgeCuts_head LH u_plus (zcut LH) (by simpa using hcutH0.1)
  have hcutIm := edgeCuts_head (antiT LH) u_plus (zcut (antiT LH)) (by simpa using hcutH0.2)
  have hAH := local_projOpOf_low_derivative hwm hD_u hLA hUH _ (fun n hn =>
    serD_unitU_through hH h0H hlastH hD_u hw1 hcutIp n hn)
  have hBH := local_projOpOf_low_derivative hwm hD_u hLA' hUH' _ (fun n hn =>
    serD_unitU_through hH' h0H' hlH' hD_u hw1 hcutIm n hn)
  rw [← hSA] at hAH
  rw [← hSB] at hBH
  obtain ⟨⟨cAZ, hAZ⟩, ⟨cBZ, hBZ⟩, -⟩ := ref_derivatives_blk (a := i * p) (a' := (M - i) * p)
    hwm hmwa_i hZ h0Z hlastZ hD_u hcutZi.1 hcutZi.2.1 hcutZ0.1 hcutZi.2.2.1 hcutZi.2.2.2.1
    hcutZ0.2 r₁' r₂' hr₁' hDZ_i 0
  have act_initial_of_first_row
      (I N : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (r : Fin (w + 1) → LambdaField)
      (hr : N - I = Matrix.vecMulVec (e0 w) r) :
      act I u_plus = act N u_plus + (-r ⬝ᵥ coeffVec w u_plus) • (1 : LambdaField⟦X⟧) := by
    have hs : (I - N) *ᵥ coeffVec w u_plus = (-r ⬝ᵥ coeffVec w u_plus) • e0 w := by
      rw [show I - N = -(N - I) by abel, hr, Matrix.neg_mulVec, vecMulVec_e0_mulVec,
        neg_dotProduct, neg_smul]
    rw [← act_eq_smul_one _ u_plus _ hs, act_sub]
    abel
  have hApH_act := act_initial_of_first_row _ _ _ hr₁
  have hAmH_act := act_initial_of_first_row _ _ _ hr₂
  have hApZ_act := act_initial_of_first_row _ A' _ hr₁'
  have hAmZ_act := act_initial_of_first_row _ B' _ hr₂'
  have hDA : ∃ φ cE : LambdaField, matD D_u S.A =
      (mulMat w (act S.A u_plus + φ • (1 : LambdaField⟦X⟧)) * S.A -
        S.A * mulMat w (act S.A u_plus + φ • (1 : LambdaField⟦X⟧))) +
        S.A * mulMat w u_plus * (1 - S.A) + cE • E0 w W := by
    refine ⟨-r₁ ⬝ᵥ coeffVec w u_plus, 0, ?_⟩
    rw [hAH, ← hApH_act, zero_smul, add_zero]
    abel
  have hDB : ∃ φ cE : LambdaField, matD D_u S.B =
      (mulMat w (act S.B u_plus + φ • (1 : LambdaField⟦X⟧)) * S.B -
        S.B * mulMat w (act S.B u_plus + φ • (1 : LambdaField⟦X⟧))) +
        S.B * mulMat w u_plus * (1 - S.B) + cE • E0 w W := by
    refine ⟨-r₂ ⬝ᵥ coeffVec w u_plus, 0, ?_⟩
    rw [hBH, ← hAmH_act, zero_smul, add_zero]
    abel
  have hDA' : ∃ φ cE : LambdaField, matD D_u A' =
      (mulMat w (act A' u_plus + φ • (1 : LambdaField⟦X⟧)) * A' -
        A' * mulMat w (act A' u_plus + φ • (1 : LambdaField⟦X⟧))) +
        A' * mulMat w u_plus * (1 - A') + cE • E0 w W := by
    refine ⟨-r₁' ⬝ᵥ coeffVec w u_plus, cAZ, ?_⟩
    simp only [zero_smul, sub_zero] at hAZ
    change matD D_u A' = _ at hAZ
    rw [hAZ, ← hApZ_act, hE0_eq]
    abel
  have hDB' : ∃ φ cE : LambdaField, matD D_u B' =
      (mulMat w (act B' u_plus + φ • (1 : LambdaField⟦X⟧)) * B' -
        B' * mulMat w (act B' u_plus + φ • (1 : LambdaField⟦X⟧))) +
        B' * mulMat w u_plus * (1 - B') + cE • E0 w W := by
    refine ⟨-r₂' ⬝ᵥ coeffVec w u_plus, cBZ, ?_⟩
    simp only [zero_smul, sub_zero] at hBZ
    have e_adj : adj (gram w WZ) A' = B' := by rw [hgram_eq]; exact hBA'.symm
    rw [e_adj] at hBZ
    rw [hBZ, ← hAmZ_act, hE0_eq]
    abel
  have hρ_board := rho_motion_board hH h0H hlastH hD_u hwm hcutIp hcutIm
  let φ₁ : LambdaField := -r₁ ⬝ᵥ coeffVec w u_plus
  let φ₂ : LambdaField := -r₂ ⬝ᵥ coeffVec w u_plus
  let s_ρ : LambdaField := -c₀ + c₀ * r₁ 0 + c₀ * r₂ 0 - φ₁ - φ₂
  have hρ : ∀ j, D_u (rhoRow w W j) =
      (rhoRow w W ᵥ* mulMat w (ofVec w (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u) +
        s_ρ • (1 : LambdaField⟦X⟧))) j := by
    intro j
    rw [hρ_board j]
    suffices he : mulMat w (u_plus - act (blk (projOp m LH jtSeries) 0 0 (w + 1)) u_plus -
        act (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u_plus) =
        mulMat w (ofVec w (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u) +
          s_ρ • (1 : LambdaField⟦X⟧)) by rw [he]
    apply mulMat_congr
    intro n hn
    have hcv_u : coeffVec w u = coeffVec w u_plus + c₀ • e0 w := by
      ext k
      simp only [u_plus, coeffVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        map_sub, coeff_smul, coeff_one, e0, Pi.single_apply]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        simp [this, hk0]
    have hact_A : coeffVec w (act S.A u_plus) = coeffVec w (act S.A u) - (c₀ * r₁ 0) • e0 w := by
      rw [coeffVec_act, coeffVec_act, hcv_u, Matrix.mulVec_add, Matrix.mulVec_smul, hAe0,
        smul_smul]
      abel
    have hact_B : coeffVec w (act S.B u_plus) = coeffVec w (act S.B u) - (c₀ * r₂ 0) • e0 w := by
      rw [coeffVec_act, coeffVec_act, hcv_u, Matrix.mulVec_add, Matrix.mulVec_smul, hBe0,
        smul_smul]
      abel
    have hAp_n : coeff n (act (blk (projOp m LH jtSeries) 0 0 (w + 1)) u_plus) =
        (S.A *ᵥ coeffVec w u) ⟨n, by omega⟩ - (c₀ * r₁ 0) * e0 w ⟨n, by omega⟩ +
          φ₁ * coeff n (1 : LambdaField⟦X⟧) := by
      rw [hApH_act, map_add, coeff_smul]
      change coeffVec w (act S.A u_plus) ⟨n, by omega⟩ + _ = _
      rw [hact_A, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeffVec_act]
      rfl
    have hAm_n : coeff n (act (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u_plus) =
        (S.B *ᵥ coeffVec w u) ⟨n, by omega⟩ - (c₀ * r₂ 0) * e0 w ⟨n, by omega⟩ +
          φ₂ * coeff n (1 : LambdaField⟦X⟧) := by
      rw [hAmH_act, map_add, coeff_smul]
      change coeffVec w (act S.B u_plus) ⟨n, by omega⟩ + _ = _
      rw [hact_B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeffVec_act]
      rfl
    have he0_one : e0 w ⟨n, by omega⟩ = coeff n (1 : LambdaField⟦X⟧) := by
      rw [e0_eq_coeffVec, coeffVec_apply]
    rw [map_sub, map_sub, hAp_n, hAm_n, map_add, coeff_ofVec_of_lt _ (by omega), coeff_smul,
      Pi.sub_apply, Matrix.add_mulVec, Pi.add_apply, coeffVec_apply,
      show coeff n u_plus = coeff n u - c₀ * coeff n (1 : LambdaField⟦X⟧) by
        simp [u_plus, map_sub, coeff_smul],
      he0_one]
    simp only [s_ρ, smul_eq_mul]
    ring
  -- Now differentiate the paired projection equality along `f₁ = X ^ p * bu * W⁻¹`.
  set bu := bSeries W w (coeffVec w u)
  set bx := bSeries W w (coeffVec w x)
  set f₁ := (X : LambdaField⟦X⟧) ^ p * bu * W⁻¹
  set ξ := (X : LambdaField⟦X⟧) ^ ((i - 1) * p) * bx * W⁻¹
  have hbx_w : coeff w bx = 0 := coeff_bSeries_w_zero W w (coeffVec w x) hx
  have hbx_gt : ∀ n, w ≤ n → coeff n bx = 0 := fun n hn => by
    rcases hn.eq_or_lt with rfl | hgt
    · exact hbx_w
    · exact coeff_bSeries_of_gt W w (coeffVec w x) hgt
  have hf₁_lt : ∀ k < p, coeff k f₁ = 0 := fun k hk => by
    rw [show f₁ = (X : LambdaField⟦X⟧) ^ p * (bu * W⁻¹) by ring, coeff_X_pow_mul',
      if_neg (by omega)]
  have hf₁_0 : constantCoeff f₁ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hf₁_lt 0 hp
  have hf₁_head : ∀ r : Fin (w + 1), coeff (p + r) f₁ = coeff (r : ℕ) u :=
    enterLift_head hW u
  have hξ_lt : ∀ k < (i - 1) * p, coeff k ξ = 0 := fun k hk => by
    rw [show ξ = (X : LambdaField⟦X⟧) ^ ((i - 1) * p) * (bx * W⁻¹) by ring, coeff_X_pow_mul',
      if_neg (by omega)]
  have hξ_head : ∀ r : Fin (w + 1), coeff ((i - 1) * p + r) ξ = coeff (r : ℕ) x :=
    enterLift_head hW x
  obtain ⟨D_f, hD_f⟩ := exists_variation_series m f₁ hf₁_0
  have hpreH := hPre_H x hx
  have hpreHm := hPre_Hm x hx
  have hpreZ := hPre_Z x hx
  have hpreZm := hPre_Zm x hx
  have hfH := hFirst_H u hu
  have hfHm := hFirst_Hm u hu
  have hfZ := hFirst_Z u hu
  have hfZm := hFirst_Zm u hu
  have hPp : S.Bp i = S.A + S.X i := by rw [S.plus i, hlam.1, zero_smul, add_zero]
  have hPm : S.Bm i = S.B - S.X i := by rw [S.minus i, hlam.2, zero_smul, add_zero]; rfl
  have hmotH := local_motion_of_cuts hm hp hwp hi2 hiM hH h0H hlastH hcutHi.2.1 D_f hD_f u x
    hf₁_lt hf₁_head hξ_lt hξ_head (S.A *ᵥ coeffVec w x) (S.A *ᵥ coeffVec w u)
    hfH.1 (congrFun hfH.2) hpreH.1 (congrFun hpreH.2)
  have hmotHm := local_motion_of_cuts hm hp hwp hi2 hiM hH' h0H' hlH' hcutHi.2.2.2 D_f hD_f u x
    hf₁_lt hf₁_head hξ_lt hξ_head (S.B *ᵥ coeffVec w x) (S.B *ᵥ coeffVec w u)
    hfHm.1 (congrFun hfHm.2) hpreHm.1 (congrFun hpreHm.2)
  have hmotZ := local_motion_of_cuts hm hp hwp hi2 hiM hZ h0Z hlastZ hcutZi.2.1 D_f hD_f u x
    hf₁_lt hf₁_head hξ_lt hξ_head (A' *ᵥ coeffVec w x) (A' *ᵥ coeffVec w u)
    hfZ.1 (congrFun hfZ.2) hpreZ.1 (congrFun hpreZ.2)
  have hmotZm := local_motion_of_cuts hm hp hwp hi2 hiM hZ' h0Z' hlZ' hcutZi.2.2.2.2.2 D_f hD_f
    u x hf₁_lt hf₁_head hξ_lt hξ_head (B' *ᵥ coeffVec w x) (B' *ᵥ coeffVec w u)
    hfZm.1 (congrFun hfZm.2) hpreZm.1 (congrFun hpreZm.2)
  rw [← hBp] at hmotH
  rw [← hBm] at hmotHm
  -- Compute `qW = W⁻¹ * serD D_f W` through degree `p + w`.
  set qW := W⁻¹ * serD D_f W
  have hqW_eq : ∀ n < m, coeff n qW =
      coeff n f₁ - coeff n (projSeries m LH jtSeries f₁) -
        coeff n (projSeries m (antiT LH) jtSeries f₁) := by
    intro n hn
    have hq1 : qW = jtSeries⁻¹ * serD D_f jtSeries +
        ((unitU m LH jtSeries)⁻¹ * serD D_f (unitU m LH jtSeries) +
          (unitU m (antiT LH) jtSeries)⁻¹ * serD D_f (unitU m (antiT LH) jtSeries)) := by
      have hU_mul := Ribbon.logDeriv_mul D_f hUH hUH'
      have hW_mul := Ribbon.logDeriv_mul D_f hH0 (by rw [map_mul]; exact mul_ne_zero hUH hUH')
      change W⁻¹ * serD D_f W = _
      dsimp only [W]
      rw [mul_assoc jtSeries (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries), hW_mul, hU_mul]
    rw [hq1, map_add, map_add]
    have c1 : coeff n (jtSeries⁻¹ * serD D_f jtSeries) = coeff n f₁ := by
      have h1 : coeff n (jtSeries⁻¹ * serD D_f jtSeries) =
          coeff n (jtSeries⁻¹ * (jtSeries * f₁)) :=
        SkewRestorationClock.Operators.coeff_mul_congr_right (N := n)
          (fun k hk => hD_f k (by omega)) le_rfl
      rw [h1, ← mul_assoc, PowerSeries.inv_mul_cancel jtSeries hH0, one_mul]
    have c2 : coeff n ((unitU m LH jtSeries)⁻¹ * serD D_f (unitU m LH jtSeries)) =
        -coeff n (projSeries m LH jtSeries f₁) := coeff_log_unit D_f hH hlastH hD_f hn.le
    have c3 : coeff n ((unitU m (antiT LH) jtSeries)⁻¹ *
          serD D_f (unitU m (antiT LH) jtSeries)) =
        -coeff n (projSeries m (antiT LH) jtSeries f₁) := coeff_log_unit D_f hH' hlH' hD_f hn.le
    rw [c1, c2, c3]
    ring
  have hqW_lt : ∀ n < p, coeff n qW = 0 := by
    intro n hn
    have hnm : n < m := by
      have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      omega
    rw [hqW_eq n hnm, hf₁_lt n hn]
    have hn_m : n < m + 1 := by omega
    rw [projSeries, coeff_ofVec_of_lt _ hn_m, hfH.1 n hn_m hn,
      projSeries, coeff_ofVec_of_lt _ hn_m, hfHm.1 n hn_m hn]
    ring
  have hqW_head : ∀ r : Fin (w + 1),
      coeff (p + r) qW = (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u) r := by
    intro r
    have hpr_le : p + (r : ℕ) < m := by
      have : 2 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      have := r.2; omega
    have hpr_lt : p + (r : ℕ) < m + 1 := by omega
    rw [hqW_eq (p + r) hpr_le, hf₁_head r, projSeries, coeff_ofVec_of_lt _ hpr_lt,
      congrFun hfH.2 r, projSeries, coeff_ofVec_of_lt _ hpr_lt, congrFun hfHm.2 r]
    simp only [Pi.sub_apply, Matrix.add_mulVec, Pi.add_apply, coeffVec_apply]
    ring
  have hξ_deriv : ∀ s : Fin (m + 1),
      D_f (coeff (s : ℕ) ξ) =
        coeff (s : ℕ) ((X : LambdaField⟦X⟧) ^ ((i - 1) * p) * serD D_f bx * W⁻¹) -
        coeff (s : ℕ) ((X : LambdaField⟦X⟧) ^ ((i - 1) * p) * (bx * W⁻¹) * qW) := by
    intro s
    rw [← coeff_serD]
    have e1 : serD D_f ξ =
        (X : LambdaField⟦X⟧) ^ ((i - 1) * p) * serD D_f bx * W⁻¹ -
        (X : LambdaField⟦X⟧) ^ ((i - 1) * p) * (bx * W⁻¹) * qW := by
      dsimp only [ξ]
      rw [serD_mul, serD_mul, serD_X_pow, zero_mul, zero_add, serD_inv D_f hW]
      simp only [qW]
      ring
    rw [e1, map_sub]
  let v₁' := coeffVec m ((X : LambdaField⟦X⟧) ^ ((i - 1) * p) * serD D_f bx * W⁻¹)
  set v₂' : Fin (m + 1) → LambdaField := fun s =>
    coeff (s : ℕ) ((X : LambdaField⟦X⟧) ^ ((i - 1) * p) * (bx * W⁻¹) * qW)
  have hqW_dvd : (X : LambdaField⟦X⟧) ^ p ∣ qW := by
    rwa [PowerSeries.X_pow_dvd_iff]
  obtain ⟨Q, hQ⟩ := hqW_dvd
  let η := coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u
  have hV (s : Fin (m + 1)) :
      v₂' s = coeff (s : ℕ) (X ^ (i * p) * (Q * (bx * W⁻¹))) := by
    have hip : i * p = (i - 1) * p + p := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, Nat.add_mul, one_mul]
    change coeff (s : ℕ) (X ^ ((i - 1) * p) * (bx * W⁻¹) * qW) = _
    rw [hQ, hip, pow_add]
    congr 1
    ring
  have hv₂'_lt : ∀ s : Fin (m + 1), (s : ℕ) < i * p → v₂' s = 0 := by
    intro s hs
    rw [hV s, coeff_X_pow_mul', if_neg (by omega)]
  have hv₂'_head : ∀ r : Fin (w + 1),
      v₂' ⟨i * p + r, by omega⟩ = (mulMat w (ofVec w η) *ᵥ coeffVec w x) r := by
    intro r
    rw [hV, Fin.val_mk, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left,
      mulMat_mulVec, coeffVec_apply]
    refine Operators.coeff_mul_congr (B := w + 1) (fun k hk => ?_) (fun k hk => ?_) r.2
    · have hh := hqW_head ⟨k, hk⟩
      rw [hQ, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left] at hh
      exact hh.trans (coeff_ofVec_fin η ⟨k, hk⟩).symm
    · simpa only [pow_zero, one_mul, zero_add] using enterLift_head (k := 0) hW x ⟨k, hk⟩
  -- Evaluate `hdiff` by differentiating `h_agree` at `i * p + q`.
  have hdiff : localMotionVec (S.Bp i) (S.A *ᵥ coeffVec w x) (act S.A u) u x +
      localMotionVec (S.Bm i) (S.B *ᵥ coeffVec w x) (act S.B u) u x -
      (localMotionVec A' (A' *ᵥ coeffVec w x) (act A' u) u x +
        localMotionVec B' (B' *ᵥ coeffVec w x) (act B' u) u x) -
      (S.A + S.B - A' - B') *ᵥ
        (mulMat w (ofVec w (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u)) *ᵥ coeffVec w x) =
      0 := by
    ext q
    have hiq_lt_m : i * p + (q : ℕ) < m + 1 := by have := q.2; omega
    have hiq_lt_Mp : i * p + (q : ℕ) < M * p := by
      have : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hiM
      rw [Nat.add_mul, one_mul] at this
      have := q.2; omega
    have ha : 1 ≤ i - 1 := by omega
    have heq := congrArg D_f (h_agree (i - 1) bx ha hbx_gt (i * p + q) hiq_lt_m hiq_lt_Mp)
    simp only [Matrix.add_mulVec, Pi.add_apply, map_add] at heq
    rw [matD_mulVec_leibniz D_f (projOp m LH jtSeries),
      matD_mulVec_leibniz D_f (projOp m (antiT LH) jtSeries),
      matD_mulVec_leibniz D_f (projOp m LZ jtSeries),
      matD_mulVec_leibniz D_f (projOp m (antiT LZ) jtSeries)] at heq
    have hDξ_fun : (fun s : Fin (m + 1) => D_f (coeffVec m ξ s)) = v₁' - v₂' := by
      ext s; exact hξ_deriv s
    rw [hDξ_fun] at heq
    simp only [Matrix.mulVec_sub, Pi.sub_apply] at heq
    have hv₁'_eq : (projOp m LH jtSeries *ᵥ v₁') ⟨i * p + q, hiq_lt_m⟩ +
        (projOp m (antiT LH) jtSeries *ᵥ v₁') ⟨i * p + q, hiq_lt_m⟩ =
        (projOp m LZ jtSeries *ᵥ v₁') ⟨i * p + q, hiq_lt_m⟩ +
        (projOp m (antiT LZ) jtSeries *ᵥ v₁') ⟨i * p + q, hiq_lt_m⟩ := by
      simpa only [Matrix.add_mulVec, Pi.add_apply, v₁', W] using
        h_agree (i - 1) (serD D_f bx) ha (fun n hn => by rw [coeff_serD, hbx_gt n hn, map_zero])
          (i * p + q) hiq_lt_m hiq_lt_Mp
    have hcut_PH : ∀ r l, r < i * p + (w + 1) → i * p + (w + 1) ≤ l →
        Operators.ext (projOp m LH jtSeries) r l = 0 := fun r l hr hl =>
      Grid.ext_eq_zero_of_cutAt (cutAt_projOp_of_isCut LH jtSeries hcutHi.2.1) hr hl
    have hcut_PHm : ∀ r l, r < i * p + (w + 1) → i * p + (w + 1) ≤ l →
        Operators.ext (projOp m (antiT LH) jtSeries) r l = 0 := fun r l hr hl =>
      Grid.ext_eq_zero_of_cutAt (cutAt_projOp_of_isCut (antiT LH) jtSeries hcutHi.2.2.2) hr hl
    have hcut_PZ : ∀ r l, r < i * p + (w + 1) → i * p + (w + 1) ≤ l →
        Operators.ext (projOp m LZ jtSeries) r l = 0 := fun r l hr hl =>
      Grid.ext_eq_zero_of_cutAt (cutAt_projOp_of_isCut LZ jtSeries hcutZi.2.1) hr hl
    have hcut_PZm : ∀ r l, r < i * p + (w + 1) → i * p + (w + 1) ≤ l →
        Operators.ext (projOp m (antiT LZ) jtSeries) r l = 0 := fun r l hr hl =>
      Grid.ext_eq_zero_of_cutAt (cutAt_projOp_of_isCut (antiT LZ) jtSeries hcutZi.2.2.2.2.2) hr hl
    have hPH_v2 := blk_cut_mulVec_of_lt_zero (projOp m LH jtSeries) hws_i hcut_PH v₂' hv₂'_lt q
    have hPHm_v2 := blk_cut_mulVec_of_lt_zero (projOp m (antiT LH) jtSeries) hws_i hcut_PHm v₂'
      hv₂'_lt q
    have hPZ_v2 := blk_cut_mulVec_of_lt_zero (projOp m LZ jtSeries) hws_i hcut_PZ v₂' hv₂'_lt q
    have hPZm_v2 := blk_cut_mulVec_of_lt_zero (projOp m (antiT LZ) jtSeries) hws_i hcut_PZm v₂'
      hv₂'_lt q
    have hv2_sub : (fun r : Fin (w + 1) => v₂' ⟨i * p + r, by have := r.2; omega⟩) =
        mulMat w (ofVec w (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u)) *ᵥ coeffVec w x := by
      ext r; exact hv₂'_head r
    rw [hv2_sub, ← hBp] at hPH_v2
    rw [hv2_sub, ← hBm] at hPHm_v2
    rw [hv2_sub] at hPZ_v2 hPZm_v2
    have hmotH_q := congrFun hmotH q
    have hmotHm_q := congrFun hmotHm q
    have hmotZ_q := congrFun hmotZ q
    have hmotZm_q := congrFun hmotZm q
    simp only [Pi.sub_apply, Pi.zero_apply, Pi.add_apply]
    let v := mulMat w (ofVec w (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u)) *ᵥ coeffVec w x
    have e_sub : (S.Bp i *ᵥ v) q + (S.Bm i *ᵥ v) q -
        ((A' *ᵥ v) q + (B' *ᵥ v) q) = ((S.A + S.B - A' - B') *ᵥ v) q := by
      have hsum_AB : S.Bp i + S.Bm i = S.A + S.B := by rw [hPp, hPm]; abel
      have h1 := congrFun (congrArg (· *ᵥ v) hsum_AB) q
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply] at h1 ⊢
      linear_combination h1
    have h_comb :
        (matD D_f (projOp m LH jtSeries) *ᵥ coeffVec m ξ) ⟨i * p + q, hiq_lt_m⟩ +
        (matD D_f (projOp m (antiT LH) jtSeries) *ᵥ coeffVec m ξ) ⟨i * p + q, hiq_lt_m⟩ -
        ((matD D_f (projOp m LZ jtSeries) *ᵥ coeffVec m ξ) ⟨i * p + q, hiq_lt_m⟩ +
        (matD D_f (projOp m (antiT LZ) jtSeries) *ᵥ coeffVec m ξ) ⟨i * p + q, hiq_lt_m⟩) -
        ((projOp m LH jtSeries *ᵥ v₂') ⟨i * p + q, hiq_lt_m⟩ +
          (projOp m (antiT LH) jtSeries *ᵥ v₂') ⟨i * p + q, hiq_lt_m⟩ -
          ((projOp m LZ jtSeries *ᵥ v₂') ⟨i * p + q, hiq_lt_m⟩ +
          (projOp m (antiT LZ) jtSeries *ᵥ v₂') ⟨i * p + q, hiq_lt_m⟩)) = 0 := by
      linear_combination heq - hv₁'_eq
    rw [hmotH_q, hmotHm_q, hmotZ_q, hmotZm_q, hPH_v2, hPHm_v2, hPZ_v2, hPZm_v2, e_sub] at h_comb
    exact h_comb
  exact entering_cancel_of_two_frames S i (S.Bp i) (S.Bm i) A' B' α hPp hPm hframes
    hIdem hAe0 hBe0 hA'e hB'e D_u hu hx hu_split hDA hDB hDA' hDB' hρ hdiff

end BoardEntrance

end SkewRestorationClock.Compensation
