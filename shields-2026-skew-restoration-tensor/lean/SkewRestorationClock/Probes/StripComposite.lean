/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/StripComposite.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.StripTransport
import SkewRestorationClock.Strip.WordsPeriod

/-!
# The compensated edge block on a composite strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof) for a composite `B = A ∘_ω E` with the strip formulas of `lem:strip`:

* `stripRows_composite`: `Operators.StripRows` of `P` (the field `rowP` of `Grid.StripBounds`);
* `stripColsPriv_kPlus`: `Operators.StripColsPriv` of `𝒦`, the private-column bound including the head
  rows, from the row bound of the turned reading;
* `projOp_row_zero_composite`: the vanishing first row;
* `edge_block_of_composite`: `eq:edge` between the private windows `I_i`, `I_{i+1}`, from these and the
  band periodicity `StripPeriodic` of `P`, the one input not yet available from the strip formulas.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries
  Matrix

variable {ω : MarkedInner} {p : ℕ} {A R : Diagram} {M N : ℕ} {l l' : LambdaField⟦X⟧}

theorem stripRows_composite (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l)) :
    StripRows (projOp _ (bdL (ω.compose A)) jtSeries) p M := by
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have rP := rowP_plus hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip
  intro k l hk hkp hl
  exact rP k hk hkp l (le_trans (bandEnd_le hp0 hw) hl)

theorem stripColsPriv_kPlus (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0' : coeff 0 l' = 1)
    (hstrip' : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l')) :
    StripColsPriv (kPlus (ω.compose A)) p ω.width M := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hm : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_bd hC, hsA]
  have rM := rowP_minus hω hp hf hA hR hspA hspR hMN hRrow hl0' hstrip'
  refine stripColsPriv_of_antiT (kPlus (ω.compose A)) hp0 hm hw ?_
  rw [antiT_kPlus]
  intro k l hk hkp hl
  rw [kMinus_eq]
  exact SkewRestorationClock.Strip.ext_mul_mulMat_zero _ _ (fun l' hl' => rM k hk hkp l' hl')
    (le_trans (bandEnd_le hp0 hw) hl)

theorem projOp_row_zero_composite (B : Diagram) (l : ℕ) :
    Operators.ext (projOp (Prof.span (cellProfile B).2) (bdL B) jtSeries) 0 l = 0 :=
  projOp_row_zero (bdL_facts B).1 (bdL_facts B).2.1 l

/-- The projection of the board of `B`. -/
noncomputable abbrev Pplus (B : Diagram) :
    Matrix (Fin (Prof.span (cellProfile B).2 + 1)) (Fin (Prof.span (cellProfile B).2 + 1))
      LambdaField :=
  projOp (Prof.span (cellProfile B).2) (bdL B) jtSeries

theorem ext_Pplus_eq_entryP (B : Diagram) (i k : ℕ) :
    Operators.ext (Pplus B) i k = entryP B i k := rfl

/-- **The band periodicity of a composite strip from that of the row strip.**  By the row agreement
(`row_entry_agreement`) every nongrid row of `P_{A ∘ E}` below `M p` is the corresponding row of the long
row strip `R ∘ E`, so the periodicity of the composite follows from the periodicity of the nongrid rows
of the row strip `R ∘_ω E`. -/
theorem stripPeriodic_composite_of_rowStrip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hperR : ∀ x y, x + p < M * p → ¬ p ∣ x → p ≤ y →
      entryP (ω.compose R) (x + p) (y + p) = entryP (ω.compose R) x y) :
    StripPeriodicFrom (Pplus (ω.compose A)) p M p := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hH1 := stripRows_composite hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip
  have hm : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_bd hC, hsA]
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  intro x y hx hnd hy
  rw [ext_Pplus_eq_entryP, ext_Pplus_eq_entryP]
  have hnd' : ¬ p ∣ x + p := fun h => hnd ((Nat.dvd_add_left (dvd_refl p)).1 h)
  have hM1 : 1 ≤ M := by
    by_contra hM0
    have : M = 0 := by omega
    subst this
    omega
  by_cases hyc : y + p ≤ span (ω.compose A)
  · rw [row_entry_agreement hω hp hf hA hR hspA hspR hMN hl0 hstrip hx hnd' (by omega) hyc,
      row_entry_agreement hω hp hf hA hR hspA hspR hMN hl0 hstrip (by omega) hnd (by omega) (by omega)]
    exact hperR x y hx hnd hy
  · -- both entries vanish: the column `y + p` is beyond the board, and `y` is beyond the band of `x`
    have hbig : M * p + ω.width < y + p := by rw [span_bd hC] at hm; omega
    have hdiv : x / p + 1 ≤ M - 1 := by
      have : x / p < M - 1 := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [Nat.mul_comm]
        have : (M - 1) * p + p = M * p := by
          obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
          simp [Nat.add_mul]
        omega
      omega
    have hband : (x / p + 1) * p ≤ y := by
      have h1 : (x / p + 1) * p ≤ (M - 1) * p := Nat.mul_le_mul_right p hdiv
      have : (M - 1) * p + p = M * p := by
        obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        simp [Nat.add_mul]
      omega
    have hz1 : entryP (ω.compose A) (x + p) (y + p) = 0 := by
      unfold entryP
      rw [dif_neg]
      intro h
      have := h.2
      rw [hm] at this
      omega
    have hz2 : entryP (ω.compose A) x y = 0 := by
      rw [← ext_Pplus_eq_entryP]
      exact hH1 x y (by omega) hnd hband
    rw [hz1, hz2]

/-- **The band periodicity of a composite strip** for the columns `y ≥ p`, from the periodicity of
the long row strip proved in `Strip.rowStrip_periodic` (the phases `hph` of the inner mark). -/
theorem stripPeriodic_composite {s t : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l)) :
    StripPeriodicFrom (Pplus (ω.compose A)) p M p :=
  stripPeriodic_composite_of_rowStrip hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip
    (fun x y hx _ hy => rowStrip_periodic hω hp hf hph hR hspR hRrow x y
      (lt_of_lt_of_le hx (Nat.mul_le_mul_right p hMN)) hy)

/-- **`eq:edge` between the private windows `I_i` and `I_{i+1}` of a composite strip**, from the strip
formulas of the board and of its turn and the band periodicity of its projection. -/
theorem edge_block_of_composite (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l'))
    (hper : StripPeriodicFrom (Pplus (ω.compose A)) p M p) (u : LambdaField⟦X⟧) {i : ℕ}
    (hi : i + 2 ≤ M) :
    blk (motionExpr (Pplus (ω.compose A)) u p) (i * p + (ω.width + 1) + p) (i * p + (ω.width + 1))
        (p - (ω.width + 1)) =
      blk (Pplus (ω.compose A)) (i * p + (ω.width + 1) + p) (i * p + (ω.width + 1) + p)
          (p - (ω.width + 1)) * Tmat u (p - (ω.width + 1)) *
          (1 - blk (Pplus (ω.compose A)) (i * p + (ω.width + 1)) (i * p + (ω.width + 1))
            (p - (ω.width + 1))) +
        Zmat (Pplus (ω.compose A)) u p (p - (ω.width + 1)) *
          blk (Pplus (ω.compose A)) (i * p + (ω.width + 1)) (i * p + (ω.width + 1))
            (p - (ω.width + 1)) -
        blk (Pplus (ω.compose A)) (i * p + (ω.width + 1) + p) (i * p + (ω.width + 1) + p)
          (p - (ω.width + 1)) * Zmat (Pplus (ω.compose A)) u p (p - (ω.width + 1)) := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hm : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_bd hC, hsA]
  have hMm : M * p ≤ Prof.span (cellProfile (ω.compose A)).2 := by omega
  obtain ⟨hLB, h0, -⟩ := bdL_facts (ω.compose A)
  obtain ⟨hL', h0', -⟩ := board_antiT hLB h0 (bdL_facts (ω.compose A)).2.2
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU _ (bdL (ω.compose A)) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hLB.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU _ (antiT (bdL (ω.compose A))) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have hn : constantCoeff (wOf jtSeries (unitU _ (bdL (ω.compose A)) jtSeries)
      (unitU _ (antiT (bdL (ω.compose A))) jtSeries))⁻¹ ≠ 0 := by
    rw [PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (constantCoeff_wOf hH hU hU')
  have hK : StripColsPriv (Pplus (ω.compose A) * mulMat _ (wOf jtSeries
      (unitU _ (bdL (ω.compose A)) jtSeries) (unitU _ (antiT (bdL (ω.compose A))) jtSeries))⁻¹)
      p ω.width M := by
    rw [← kPlus_eq]
    exact stripColsPriv_kPlus hω hp hf hA hR hspA hspR hMN hRrow hl0' hstrip'
  exact edge_block_of_strip (Pplus (ω.compose A)) _ u hp0 (by omega) hm hi
    (stripRows_composite hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip) hper hK
    (projOp_row_zero_composite _) hn

end SkewRestorationClock.Strip
