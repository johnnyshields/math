/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralLaurentEnergy
import SkewRestorationBash.Exit.CellsRiccatiTd
import SkewRestorationBash.PureCellH8Assembly

/-!
# The first-head defect along `t_d` modulo the maximal ideal

A first-grid calibration `Q = N + T + t V + E`, with `E` of valuation below one, holds for each of
the four reads.  If the common gap `V` annihilates `c` and the native differences agree along
`c`, the difference of the two directed differences of the mate and of the source along `c` has
valuation below one.  Over the residue field this is the paper's
`(B_{1,-} - B_{1,+}) t_d = (N_-(0) - N_+(0)) t_d` in both parents.
-/

open scoped Matrix WithZero

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Residue

variable {w : ℕ} (v : Valuation CohField ℤᵐ⁰)

theorem mulVec_lt_one (E : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (c : Fin (w + 1) → CohField) (hc : ∀ j, v (c j) ≤ 1) (hE : ∀ i j, v (E i j) < 1) (i : Fin (w + 1)) :
    v ((E *ᵥ c) i) < 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Valuation.map_sum_lt v one_ne_zero fun j _ => ?_
  rw [map_mul]
  calc v (E i j) * v (c j) ≤ v (E i j) * 1 := mul_le_mul' le_rfl (hc j)
    _ = v (E i j) := mul_one _
    _ < 1 := hE i j

theorem lt_one_comb {a b c d : CohField} (ha : v a < 1) (hb : v b < 1) (hc : v c < 1)
    (hd : v d < 1) : v (a - b - c + d) < 1 := by
  have h1 : v (a - b) < 1 := lt_of_le_of_lt (Valuation.map_sub v a b) (max_lt ha hb)
  have h2 : v (a - b - c) < 1 := lt_of_le_of_lt (Valuation.map_sub v _ c) (max_lt h1 hc)
  exact lt_of_le_of_lt (Valuation.map_add v _ d) (max_lt h2 hd)

/-- Four first-grid calibrations with a common start `T` and common gap `V` give the defect
`((Q_H^- − Q_H^+) − (Q_F^- − Q_F^+))` along `c` of valuation below one, when the gap annihilates
`c` and the native differences agree along `c`. -/
theorem calibrated_difference_lt_one (c : Fin (w + 1) → CohField) (hc : ∀ j, v (c j) ≤ 1)
    (QH QHr QF QFr NH NHr NF NFr T V : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (tH tHr tF tFr : CohField)
    (hH : ∀ i j, v ((QH - (NH + T + tH • V)) i j) < 1)
    (hHr : ∀ i j, v ((QHr - (NHr + T + tHr • V)) i j) < 1)
    (hF : ∀ i j, v ((QF - (NF + T + tF • V)) i j) < 1)
    (hFr : ∀ i j, v ((QFr - (NFr + T + tFr • V)) i j) < 1)
    (hV : V *ᵥ c = 0) (hN : ((NH - NHr) - (NF - NFr)) *ᵥ c = 0) (i : Fin (w + 1)) :
    v ((((QH - QHr) - (QF - QFr)) *ᵥ c) i) < 1 := by
  set EH := QH - (NH + T + tH • V) with hEH
  set EHr := QHr - (NHr + T + tHr • V) with hEHr
  set EF := QF - (NF + T + tF • V) with hEF
  set EFr := QFr - (NFr + T + tFr • V) with hEFr
  have hM : (QH - QHr) - (QF - QFr) =
      (EH - EHr - EF + EFr) + ((NH - NHr) - (NF - NFr)) + (tH - tHr - tF + tFr) • V := by
    ext a b
    simp only [hEH, hEHr, hEF, hEFr, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hM, Matrix.add_mulVec, Matrix.add_mulVec, hN, Matrix.smul_mulVec, hV]
  simp only [add_zero, smul_zero]
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply]
  exact lt_one_comb v (mulVec_lt_one v _ c hc hH i) (mulVec_lt_one v _ c hc hHr i)
    (mulVec_lt_one v _ c hc hF i) (mulVec_lt_one v _ c hc hFr i)

/-- Parent-wise form: the start `T_H` is shared by the two directions of the mate and `T_F` by those
of the source; the gaps `V_H`, `V_F` each annihilate `c`.  The two parents need not share a start
or a gap. -/
theorem calibrated_difference_lt_one' (c : Fin (w + 1) → CohField) (hc : ∀ j, v (c j) ≤ 1)
    (QH QHr QF QFr NH NHr NF NFr TH TF VH VF : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (tH tHr tF tFr : CohField)
    (hH : ∀ i j, v ((QH - (NH + TH + tH • VH)) i j) < 1)
    (hHr : ∀ i j, v ((QHr - (NHr + TH + tHr • VH)) i j) < 1)
    (hF : ∀ i j, v ((QF - (NF + TF + tF • VF)) i j) < 1)
    (hFr : ∀ i j, v ((QFr - (NFr + TF + tFr • VF)) i j) < 1)
    (hVH : VH *ᵥ c = 0) (hVF : VF *ᵥ c = 0)
    (hN : ((NH - NHr) - (NF - NFr)) *ᵥ c = 0) (i : Fin (w + 1)) :
    v ((((QH - QHr) - (QF - QFr)) *ᵥ c) i) < 1 := by
  set EH := QH - (NH + TH + tH • VH) with hEH
  set EHr := QHr - (NHr + TH + tHr • VH) with hEHr
  set EF := QF - (NF + TF + tF • VF) with hEF
  set EFr := QFr - (NFr + TF + tFr • VF) with hEFr
  have hM : (QH - QHr) - (QF - QFr) =
      (EH - EHr - EF + EFr) + ((NH - NHr) - (NF - NFr)) + (tH - tHr) • VH - (tF - tFr) • VF := by
    ext a b
    simp only [hEH, hEHr, hEF, hEFr, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hM, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hN, Matrix.smul_mulVec,
    Matrix.smul_mulVec, hVH, hVF]
  simp only [add_zero, smul_zero, sub_zero]
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply]
  exact lt_one_comb v (mulVec_lt_one v _ c hc hH i) (mulVec_lt_one v _ c hc hHr i)
    (mulVec_lt_one v _ c hc hF i) (mulVec_lt_one v _ c hc hFr i)

theorem residue_eq_zero_of_lt_one (x : CohField) (hx : v x < 1) :
    IsLocalRing.residue v.valuationSubring
      (⟨x, (v.mem_valuationSubring_iff x).mpr hx.le⟩ : v.valuationSubring) = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact (Valuation.mem_maximalIdeal_iff (v := v)).mpr hx

end Residue


section Gap

open PowerSeries in
/-- The terminal row of the common gap generator. -/
noncomputable def gapRow (w : ℕ) (T : PowerSeries CohField) : Fin (w + 1) → CohField :=
  (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* powerSeriesToeplitz w T

theorem gapRow_last {w : ℕ} (T : PowerSeries CohField) (h0 : PowerSeries.coeff 0 T = 1) :
    gapRow w T (Fin.last w) = 1 := by
  unfold gapRow
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (Fin.last w)]
  · simp [powerSeriesToeplitz, Shields.toeplitzLower_apply, h0]
  · intro x _ hx
    simp [hx]
  · simp

/-- The common gap generator of the first-start calibration annihilates `t_d`. -/
theorem commonGap_mulVec_td {w d : ℕ} (hd : d < w + 1) (T : PowerSeries CohField)
    (h0 : PowerSeries.coeff 0 T = 1) :
    h8CommonGap w T *ᵥ tdVec w d hd (gapRow w T) = 0 :=
  rankOne_mulVec_td hd _ _ (gapRow_last T h0)

theorem gapRow_apply {w : ℕ} (T : PowerSeries CohField) (j : Fin (w + 1)) :
    gapRow w T j = PowerSeries.coeff (w - j.val) T := by
  unfold gapRow
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (Fin.last w)]
  · simp [powerSeriesToeplitz, Shields.toeplitzLower_apply]
    intro h
    have := j.isLt
    omega
  · intro x _ hx
    simp [hx]
  · simp

theorem gapRow_congr {w : ℕ} {T T' : PowerSeries CohField}
    (h : ∀ k ≤ w, PowerSeries.coeff k T = PowerSeries.coeff k T') : gapRow w T = gapRow w T' := by
  funext j
  rw [gapRow_apply, gapRow_apply]
  exact h _ (Nat.sub_le _ _)

end Gap


section Transfer

variable {w : ℕ} (v : Valuation CohField ℤᵐ⁰)

/-- Entrywise valuation at most one is preserved by products. -/
theorem regular_mul {d : ℕ} {A B : Matrix (Fin d) (Fin d) CohField}
    (hA : ∀ i j, v (A i j) ≤ 1) (hB : ∀ i j, v (B i j) ≤ 1) : ∀ i j, v ((A * B) i j) ≤ 1 := by
  intro i j
  simp only [Matrix.mul_apply]
  refine Valuation.map_sum_le v fun k _ => ?_
  rw [map_mul]
  calc v (A i k) * v (B k j) ≤ 1 * 1 := mul_le_mul' (hA i k) (hB k j)
    _ = 1 := one_mul _

/-- A paired Riccati equation among matrices over the valuation ring passes to the residue field. -/
theorem pairedRiccati_residue {d : ℕ}
    (K K' T A B : Matrix (Fin d) (Fin d) v.valuationSubring)
    (h : pairedRiccati (v.valuationSubring.subtype.mapMatrix K)
      (v.valuationSubring.subtype.mapMatrix K') (v.valuationSubring.subtype.mapMatrix T)
      (v.valuationSubring.subtype.mapMatrix A) (v.valuationSubring.subtype.mapMatrix B) = 0) :
    pairedRiccati ((IsLocalRing.residue v.valuationSubring).mapMatrix K)
      ((IsLocalRing.residue v.valuationSubring).mapMatrix K')
      ((IsLocalRing.residue v.valuationSubring).mapMatrix T)
      ((IsLocalRing.residue v.valuationSubring).mapMatrix A)
      ((IsLocalRing.residue v.valuationSubring).mapMatrix B) = 0 := by
  let ι := v.valuationSubring.subtype
  have hι : ι.mapMatrix (pairedRiccati K K' T A B) = 0 := by
    rw [← h]
    simp only [pairedRiccati, map_add, map_mul, map_nsmul]
    rfl
  have hinj : Function.Injective (ι.mapMatrix : Matrix (Fin d) (Fin d) v.valuationSubring →
      Matrix (Fin d) (Fin d) CohField) := by
    intro X Y hXY
    ext i j
    exact congrFun (congrFun hXY i) j
  have h0 : pairedRiccati K K' T A B = 0 := hinj (by rw [hι, map_zero])
  have := congrArg (IsLocalRing.residue v.valuationSubring).mapMatrix h0
  simpa only [pairedRiccati, map_add, map_mul, map_nsmul, map_zero] using this

end Transfer


section Low

open SkewGluing

variable {D : Diagram} {n p w : ℕ} {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
  {N : H8NativeRead w} {T : PowerSeries CohField}

/-- The forward and backward coframes of a first-start cell have low coefficients through `w`. -/
theorem firstStart_coeffs_low (B : FirstH8Start D (p := p) ht N T) (k : ℕ) (hk : k ≤ w) :
    PowerSeries.coeff k B.cell.forward ∈ centralOtherRaws (p + w) ∧
      PowerSeries.coeff k B.cell.backward ∈ centralOtherRaws (p + w) := by
  have hk' : k < p + w + 1 := by omega
  constructor
  · have h := B.numerator_omits ⟨k, hk'⟩ (Fin.last (p + w))
    simpa [coframeTensor, coframeColumn, coframeRow, Matrix.vecMulVec_apply, B.backward_unit] using h
  · have h := B.numerator_omits 0 ⟨p + w - k, by omega⟩
    simpa [coframeTensor, coframeColumn, coframeRow, Matrix.vecMulVec_apply, B.forward_unit,
      Nat.sub_sub_self (show k ≤ p + w by omega)] using h

/-- The common product `T` of a first-start cell has low coefficients through `w`. -/
theorem firstStart_T_low (B : FirstH8Start D (p := p) ht N T) (hwp : w < p) (k : ℕ) (hk : k ≤ w) :
    PowerSeries.coeff k T ∈ centralOtherRaws (p + w) := by
  rw [← B.cell.paired_product k (by omega), PowerSeries.coeff_mul]
  refine Subfield.sum_mem _ fun x hx => Subfield.mul_mem _ ?_ ?_
  · have := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
    exact (firstStart_coeffs_low B x.1 (by omega)).1
  · have := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
    exact (firstStart_coeffs_low B x.2 (by omega)).2

end Low


section TwoStart

/-- The four first-start calibrations, with the native reads `N`, `O` of the two directions shared by
the mate and the source, give the paper's `(D_1 − \bar D_1) t_d ≡ 0` modulo the maximal ideal.
The native differences cancel because the same reads serve both parents; only the agreement of the
two products `T_H`, `T_F` through degree `w` (which fixes `ρ`) and the unit constant coefficients
are used. -/
theorem two_start_defect_lt_one {w S : ℕ} (v : Valuation CohField ℤᵐ⁰) (hv : v = centralInfinity S)
    (N O : H8NativeRead w) (TH TF : PowerSeries CohField)
    (h0H : PowerSeries.coeff 0 TH = 1)
    (hT : ∀ k ≤ w, PowerSeries.coeff k TH = PowerSeries.coeff k TF)
    (hρ : ∀ d : Fin (w + 1), v (PowerSeries.coeff (w - d.val) TH) ≤ 1)
    (QH QHr QF QFr : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hH : FirstGridHeadCalibration S 1 QH N.zeroModel (h8CommonStart N O TH) (h8CommonGap w TH))
    (hHr : FirstGridHeadCalibration S 1 QHr O.zeroModel (h8CommonStart O N TH) (h8CommonGap w TH))
    (hF : FirstGridHeadCalibration S 1 QF N.zeroModel (h8CommonStart N O TF) (h8CommonGap w TF))
    (hFr : FirstGridHeadCalibration S 1 QFr O.zeroModel (h8CommonStart O N TF) (h8CommonGap w TF))
    (d : ℕ) (hd : d < w + 1) (i : Fin (w + 1)) :
    v ((((QH - QHr) - (QF - QFr)) *ᵥ tdVec w d hd (gapRow w TH)) i) < 1 := by
  subst hv
  obtain ⟨tH, -, hH⟩ := hH
  obtain ⟨tHr, -, hHr⟩ := hHr
  obtain ⟨tF, -, hF⟩ := hF
  obtain ⟨tFr, -, hFr⟩ := hFr
  have hswap : ∀ T : PowerSeries CohField, h8CommonStart O N T = h8CommonStart N O T := by
    intro T
    unfold h8CommonStart
    rw [add_comm (O.zeroModel *ᵥ _) (N.zeroModel *ᵥ _)]
  rw [hswap] at hHr
  rw [hswap] at hFr
  simp only [Nat.cast_one, one_smul] at hH hHr hF hFr
  have hTF : gapRow w TF = gapRow w TH := (gapRow_congr fun k hk => (hT k hk).symm)
  have hF0 : PowerSeries.coeff 0 TF = 1 := by rw [← hT 0 (Nat.zero_le _), h0H]
  have hc : ∀ j, centralInfinity S (tdVec w d hd (gapRow w TH) j) ≤ 1 := by
    intro j
    have hρd : centralInfinity S (gapRow w TH ⟨d, hd⟩) ≤ 1 := by
      rw [gapRow_apply]; exact hρ ⟨d, hd⟩
    have h1 : ∀ k : Fin (w + 1), centralInfinity S ((Pi.single k (1 : CohField) : Fin (w + 1) → CohField) j) ≤ 1 := by
      intro k
      by_cases hk : j = k
      · subst hk; simp
      · simp [Pi.single_apply, hk]
    have h2 : centralInfinity S ((gapRow w TH ⟨d, hd⟩) *
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) j) ≤ 1 := by
      rw [map_mul]
      calc _ ≤ 1 * 1 := mul_le_mul' hρd (h1 _)
        _ = 1 := one_mul _
    simp only [tdVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (h1 _) h2)
  refine calibrated_difference_lt_one' (centralInfinity S) _ hc QH QHr QF QFr N.zeroModel O.zeroModel
    N.zeroModel O.zeroModel (h8CommonStart N O TH) (h8CommonStart N O TF) (h8CommonGap w TH)
    (h8CommonGap w TF) tH tHr tF tFr hH hHr hF hFr
    (commonGap_mulVec_td hd TH h0H) ?_ (by rw [sub_self, Matrix.zero_mulVec]) i
  rw [← hTF]
  exact commonGap_mulVec_td hd TF hF0

end TwoStart


section Half

/-- `2` has valuation one at the selected infinity: it and its inverse are constants. -/
theorem centralInfinity_two (S : ℕ) : centralInfinity S (2 : CohField) = 1 := by
  have h2 : (2 : CohField) ∈ centralOtherRaws S := natCast_mem (centralOtherRaws S) 2 |> fun h => by simpa using h
  have hi : (2 : CohField)⁻¹ ∈ centralOtherRaws S := Subfield.inv_mem _ h2
  have a := central_infinity_other h2
  have b := central_infinity_other hi
  have hne : (2 : CohField) ≠ 0 := two_ne_zero
  have : centralInfinity S (2 : CohField) * centralInfinity S (2 : CohField)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hne, map_one]
  by_contra hne1
  have hlt : centralInfinity S (2 : CohField) < 1 := lt_of_le_of_ne a hne1
  have : centralInfinity S (2 : CohField) * centralInfinity S (2 : CohField)⁻¹ < 1 := by
    calc _ ≤ centralInfinity S (2 : CohField) * 1 := mul_le_mul' le_rfl b
      _ = centralInfinity S (2 : CohField) := mul_one _
      _ < 1 := hlt
  exact absurd ‹centralInfinity S (2 : CohField) * centralInfinity S (2 : CohField)⁻¹ = 1›
    (ne_of_lt this)

/-- From the directed defect along `c` and the pair sum, the single-read defect along `c` has valuation
below one. -/
theorem defect_lt_one_of_pair {w : ℕ} (S : ℕ) (c : Fin (w + 1) → CohField)
    {L R Lb Rb : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField} (hS : L + R = Lb + Rb)
    (hD : ∀ i, centralInfinity S ((((L - R) - (Lb - Rb)) *ᵥ c) i) < 1) (i : Fin (w + 1)) :
    centralInfinity S (((L - Lb) *ᵥ c) i) < 1 := by
  have hR : R = Lb + Rb - L := eq_sub_of_add_eq' hS
  have e : (L - R) - (Lb - Rb) = (2 : CohField) • (L - Lb) := by
    rw [hR]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h := hD i
  rw [e, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, centralInfinity_two, one_mul] at h
  exact h

end Half

end SkewRestorationBash
