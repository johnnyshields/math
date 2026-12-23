/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadTwo.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.TwoOccurrenceCols
import SkewRestorationClock.Operators.SpanHeadReg

/-!
# `lem:span-head`, both readings spanning

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): when the mate head spans in both readings, the pole values of the
border vector of each reading's component board equal those of the corresponding exterior gauge.

`two_reading_poles` takes the two component boards `Lp`, `Lm` on the window (each omitting column
`0`, with the selections of the head and of its reflected reading), the residue sum of the source
(`2 e ⊗ e_w`), and the equality of the terminal Schur complements `χ_{Lp} = χ_{Lm}`; it returns
the pole identities of both readings.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-- The constant coefficient of the border vector of a board omitting column `0`, at `0`. -/
theorem const_border_zero {w : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (h0 : (0 : Fin (w + 1)) ∉ C)
    (υ : Fin (w + 1) → PowerSeries KK)
    (hu : ∀ k, ι (borderU (mulMat w jtSeries) L 0 k) = ofPowerSeries ℤ KK (υ k)) :
    constantCoeff (υ 0) = 1 := by
  have h1 := hu 0
  rw [borderU_a (0 : Fin (w + 1)) hL.row_eq_zero h0, map_one] at h1
  have := congrArg (fun f => f.coeff 0) h1
  have h2 : (ofPowerSeries ℤ KK (υ 0)).coeff 0 = constantCoeff (υ 0) := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (υ 0) 0
  rw [h2] at this
  simpa using this.symm

/-- **The pole values of both readings' border vectors** (`lem:span-head`, two occurrences). -/
theorem two_reading_poles {m a w : ℕ} (hw0 : 0 < w) (hw : a + (w + 1) ≤ m + 1)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH CH' IH' : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hH' : IsPaddedInverse (mulMat m jtSeries) (antiT LH) CH' IH')
    (h0H : (0 : Fin (m + 1)) ∉ CH) (h0H' : (0 : Fin (m + 1)) ∉ CH')
    (cH : IsCut LH a) (cH' : IsCut LH (a + (w + 1)))
    (cHa : IsCut (antiT LH) a) (cHa' : IsCut (antiT LH) (a + (w + 1)))
    {Lp Lm : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {Cp Ip Cm Im : Finset (Fin (w + 1))}
    (hLp : IsPaddedInverse (mulMat w jtSeries) Lp Cp Ip) (h0p : (0 : Fin (w + 1)) ∉ Cp)
    (hlp : Fin.last w ∉ Ip)
    (hLm : IsPaddedInverse (mulMat w jtSeries) Lm Cm Im) (h0m : (0 : Fin (w + 1)) ∉ Cm)
    (hlm : Fin.last w ∉ Im)
    (hCp : (Finset.univ.filter fun j => winEmb a w hw j ∈ CH) = insert 0 Cp)
    (hIp : (Finset.univ.filter fun j => winEmb a w hw j ∈ IH) = insert (Fin.last w) Ip)
    (hCm : (Finset.univ.filter fun j => winEmb a w hw j ∈ CH') = insert 0 Cm)
    (hIm : (Finset.univ.filter fun j => winEmb a w hw j ∈ IH') = insert (Fin.last w) Im)
    (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    (hχp : ι (borderChi (mulMat w jtSeries) Lp 0 (Fin.last w)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK))
    (hχm : ι (borderChi (mulMat w jtSeries) Lm 0 (Fin.last w)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK))
    (hχeq : coeff w (valueV w Lp jtSeries) = coeff w (valueV w Lm jtSeries))
    (hUp : ∀ n ≤ w, Regular (ι (coeff n (unitU m LH jtSeries))))
    (hUm : ∀ n ≤ w, Regular (ι (coeff n (unitU m (antiT LH) jtSeries))))
    {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hsum : kOp (blk LH a a (w + 1)) (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
      kOp (blk (antiT LH) a a (w + 1)) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) = Z)
    (hZ : ∀ i j, ∃ φ : PowerSeries KK, ι (Z i j) = ofPowerSeries ℤ KK φ +
      HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (2 * (if i = 0 ∧ j = Fin.last w then (1 : KK) else 0)))) :
    (∀ s : Fin (w + 1), (ι (borderU (mulMat w jtSeries) Lp 0 s)).coeff 0 =
      (ι (coeff (s : ℕ) (unitU m LH jtSeries))).coeff 0) ∧
    (∀ s : Fin (w + 1), (ι (borderU (mulMat w jtSeries) Lm 0 s)).coeff 0 =
      (ι (coeff (s : ℕ) (unitU m (antiT LH) jtSeries))).coeff 0) := by
  have hUc : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUc' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')
  have hUi := regular_inv_coeff_le ι _ hUc w hUp
  have hUmi := regular_inv_coeff_le ι _ hUc' w hUm
  have hjt : ∀ j : ℕ, Regular (ι (coeff j jtSeries)) := regular_jt_coeff ι _ c hι
  have hMjt : ∀ i j : Fin (w + 1), Regular (ι (mulMat w jtSeries i j)) := by
    intro i j
    rw [mulMat_jtSeries_apply, hι]
    exact regular_of_expand _ _ _
  have hLpreg := paddedInv_regular_window hw0 ι c hι hLp h0p
  have hLmreg := paddedInv_regular_window hw0 ι c hι hLm h0m
  choose π hπ using fun i k => regular_mulMat_entries (N := w) ι _ hUi i k
  choose q hq using fun i k => regular_mulMat_entries (N := w) ι _ hUmi i k
  choose π' hπ' using fun i k => regular_mulMat_entries (N := w) ι _ hUmi i k
  choose q' hq' using fun i k => regular_mulMat_entries (N := w) ι _ hUi i k
  choose lam hlam using fun k l => hLpreg k l
  choose lam' hlam' using fun k l => hLmreg k l
  choose υ hυ using fun k => regular_borderU ι Lp hLpreg (fun j => hjt j) k
  choose ω hω using fun l => regular_borderW ι (Fin.last w) Lp hLpreg hMjt l
  choose υ' hυ' using fun k => regular_borderU ι Lm hLmreg (fun j => hjt j) k
  choose ω' hω' using fun l => regular_borderW ι (Fin.last w) Lm hLmreg hMjt l
  have hUcne : constantCoeff (unitU m LH jtSeries) ≠ 0 := by rw [hUc]; exact one_ne_zero
  have hUcne' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [hUc']; exact one_ne_zero
  have hX : ∀ i j, ι (kOp (blk LH a a (w + 1)) (unitU m LH jtSeries)
      (unitU m (antiT LH) jtSeries) i j) = ofPowerSeries ℤ KK
        (∑ k, ∑ l, π i k * lam k l * q l j) + HahnSeries.single (-1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK ((∑ k, π i k * υ k) * (∑ l, ω l * q l j)) := by
    intro i j
    rw [← blk_kOp LH _ _ hUcne hw cH cH']
    have := residue_head_kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) hUcne hw cH cH'
      hH Lp hLp h0p hlp hCp hIp ι π q lam υ ω 1 (fun i k => (hπ i k).symm)
      (fun i k => (hq i k).symm) (fun k l => (hlam k l).symm) (fun k => (hυ k).symm)
      (fun l => (hω l).symm) hχp one_ne_zero i j
    rw [this, inv_one, one_mul]
  have hY : ∀ i j, ι (kOp (blk (antiT LH) a a (w + 1)) (unitU m (antiT LH) jtSeries)
      (unitU m LH jtSeries) i j) = ofPowerSeries ℤ KK
        (∑ k, ∑ l, π' i k * lam' k l * q' l j) + HahnSeries.single (-1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK ((∑ k, π' i k * υ' k) * (∑ l, ω' l * q' l j)) := by
    intro i j
    rw [← blk_kOp (antiT LH) _ _ hUcne' hw cHa cHa']
    have := residue_head_kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) hUcne'
      hw cHa cHa' hH' Lm hLm h0m hlm hCm hIm ι π' q' lam' υ' ω' 1 (fun i k => (hπ' i k).symm)
      (fun i k => (hq' i k).symm) (fun k l => (hlam' k l).symm) (fun k => (hυ' k).symm)
      (fun l => (hω' l).symm) hχm one_ne_zero i j
    rw [this, inv_one, one_mul]
  choose φ'' hφ'' using hZ
  -- the pole series of the component gauges
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hG0 := common_G hLp hLm hlp hlm hH0 hχeq (exists_letter_derivation w)
  obtain ⟨hLp', h0p', -⟩ := board_antiT hLp h0p hlp
  obtain ⟨hLm', h0m', -⟩ := board_antiT hLm h0m hlm
  have hLpreg' := paddedInv_regular_window hw0 ι c hι hLp' h0p'
  have hLmreg' := paddedInv_regular_window hw0 ι c hι hLm' h0m'
  have h1 : ∀ n ≤ w, Regular (ι (coeff n (unitU w Lp jtSeries))) := fun n hn =>
    regular_unitU ι _ jtSeries hLpreg (fun j => hjt j) n (by omega)
  have h2 : ∀ n ≤ w, Regular (ι (coeff n (unitU w (antiT Lp) jtSeries))) := fun n hn =>
    regular_unitU ι _ jtSeries hLpreg' (fun j => hjt j) n (by omega)
  have h3 : ∀ n ≤ w, Regular (ι (coeff n (unitU w Lm jtSeries))) := fun n hn =>
    regular_unitU ι _ jtSeries hLmreg (fun j => hjt j) n (by omega)
  have h4 : ∀ n ≤ w, Regular (ι (coeff n (unitU w (antiT Lm) jtSeries))) := fun n hn =>
    regular_unitU ι _ jtSeries hLmreg' (fun j => hjt j) n (by omega)
  have hG : ∀ n ≤ w, coeff n (poleSeries ι (unitU w Lp jtSeries) *
        poleSeries ι (unitU w (antiT Lp) jtSeries)) =
      coeff n (poleSeries ι (unitU w Lm jtSeries) *
        poleSeries ι (unitU w (antiT Lm) jtSeries)) := by
    intro n hn
    rw [← poleSeries_mul_le ι _ _ w h1 h2 hn, ← poleSeries_mul_le ι _ _ w h3 h4 hn,
      coeff_poleSeries, coeff_poleSeries]
    have := hG0 n hn
    unfold gOf at this
    rw [mul_comm (unitU w (antiT Lp) jtSeries), mul_comm (unitU w (antiT Lm) jtSeries)] at this
    rw [this]
  have hcols := two_occurrence_cols ι hsum (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries)
    hUc hUc' hUp hUi hUm hUmi Lp Lm _ _ φ'' π q π' q' υ ω υ' ω'
    (fun i k => (hπ i k).symm) (fun i k => (hq i k).symm) (fun k => (hυ k).symm)
    (fun l => (hω l).symm) (fun i k => (hπ' i k).symm) (fun i k => (hq' i k).symm)
    (fun k => (hυ' k).symm) (fun l => (hω' l).symm)
    (const_border_zero ι hLp h0p υ (fun k => (hυ k).symm))
    (const_border_zero ι hLm h0m υ' (fun k => (hυ' k).symm))
    hX hY (fun i j => hφ'' i j) hG
  have hcolp : ∀ i, ∑ k, constantCoeff (π i k) * constantCoeff (υ k) = e0 w i := by
    intro i; rw [hcols.1 i]; simp [e0, Pi.single_apply]
  have hcolm : ∀ i, ∑ k, constantCoeff (π' i k) * constantCoeff (υ' k) = e0 w i := by
    intro i; rw [hcols.2 i]; simp [e0, Pi.single_apply]
  have hpb := pole_border_eq_le ι (unitU m LH jtSeries) hUc hUp hUi π υ
    (fun i k => (hπ i k).symm) hcolp
  have hpb' := pole_border_eq_le ι (unitU m (antiT LH) jtSeries) hUc' hUm hUmi π' υ'
    (fun i k => (hπ' i k).symm) hcolm
  have hcz : ∀ (ψ : PowerSeries KK), (ofPowerSeries ℤ KK ψ).coeff 0 = constantCoeff ψ := fun ψ => by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) ψ 0
  refine ⟨fun s => ?_, fun s => ?_⟩
  · rw [← hυ s, hcz, hpb]
  · rw [← hυ' s, hcz, hpb']

end SkewRestorationClock.Operators
