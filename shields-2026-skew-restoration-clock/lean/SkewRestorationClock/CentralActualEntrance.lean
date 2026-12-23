/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralActualDiagonals

/-!
# Original central Laurent entrances

The monic scalar is read from the actual complete native child. A high
original input retains the entire border, the private inverse, and both
intrinsic coframes from its single positioned receipt.
-/

open scoped Matrix WithZero

namespace SkewRestorationClock

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField cohLetters topQuotientOf)
open WithZero (exp)
open SkewCoframeRigidity.FixedCap (letterField)

private def enclosePhysicalFlags {I : Type*} {n S : ℕ} (r : I ↪ Fin n) (hn : n ≤ S + 1)
    (x : Fin (S + 1)) (hx : ∀ i, (r i).val ≠ x.val) : (I ⊕ Unit) ↪ Fin (S + 1) where
  toFun := Sum.elim (fun i => ⟨(r i).val, (r i).isLt.trans_le hn⟩) fun _ => x
  inj' := by
    rintro (i | ⟨⟩) (j | ⟨⟩) h
    · have hval := congrArg (fun k : Fin (S + 1) => k.val) h
      change (r i).val = (r j).val at hval
      exact congrArg Sum.inl (r.injective (Fin.ext hval))
    · exact (hx i (congrArg Fin.val h)).elim
    · exact (hx j (congrArg Fin.val h.symm)).elim
    · rfl

/-- The exact original physical scalar of a connected native child is monic
in its own top raw. The proper flags exclude both exterior corners. -/
theorem actual_physical_top_laurent_affine {X : Diagram} (hX : IsConnectedSkew X)
    {S : ℕ} (hS : span X = S) :
    let χ := topQuotientOf physicalLetters (chartBeta X)
    (∃ γ : CohField, γ ∈ centralOtherRaws S ∧ χ = cohLetters S + γ) ∧
      χ ≠ 0 ∧ centralInfinity S χ = exp 1 := by
  let n := S - 1
  have hpos : 1 ≤ S := by
    have hh := SkewGluing.span_pos hX
    rw [hS] at hh
    exact_mod_cast hh
  have hn : n + 1 = S := Nat.sub_add_cancel hpos
  let P := (cellProfile X).2
  have hTop : P.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    change (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ)
    rw [← SkewRibbonPeriod.span_eq_xi_zero hX, hS, hn]
  let r := wholeProperRows P hTop
  let c := wholeProperCols P hTop
  let A := wholeProperInverse P
  have hB : n + 1 ≤ S + 1 := by rw [hn]; omega
  let R := enclosePhysicalFlags r hB (Fin.last S) (fun i => by
    have hh := (r i).isLt
    change (r i).val ≠ S
    omega)
  let C := enclosePhysicalFlags c hB 0 (fun i e =>
    whole_proper_cols_ne_zero P hTop i (Fin.ext e))
  have hR (i : Fin (cellProfile X).1) : ((R (Sum.inl i)).val : ℤ) = (chartBeta X).row i.succ :=
    whole_proper_row_int P hTop i
  have hC (i : Fin (cellProfile X).1) : ((C (Sum.inl i)).val : ℤ) = (chartBeta X).col i.castSucc :=
    whole_proper_col_int P hTop i
  have hr₀ : ((R (Sum.inr ())).val : ℤ) = (chartBeta X).row 0 := by
    change (S : ℤ) = P.xi 0
    rw [hTop, hn]
  have hc₀ : ((C (Sum.inr ())).val : ℤ) = (chartBeta X).col (Fin.last _) := by
    change 0 = P.zeta (Fin.last _)
    rw [P.zeta_last]
  have hRaw : (physicalRawMatrix (S + 1)).submatrix (R ∘ Sum.inl) (C ∘ Sum.inl) =
      (physicalRawMatrix (n + 1)).submatrix r c := by
    ext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, physical_raw_matrix_apply]
    rfl
  have hAB : (physicalRawMatrix (S + 1)).submatrix (R ∘ Sum.inl) (C ∘ Sum.inl) * A = 1 := by
    rw [hRaw]
    exact (whole_proper_inverse_laws P hTop).1
  have hdata := actual_head_anchor_receipt (show 0 < S by omega) R C rfl rfl A hAB
  have hχ := central_anchor_eq_physical_top (chartBeta X) R C hR hC hr₀ hc₀ A hAB
  dsimp only at hdata hχ ⊢
  rw [hχ] at hdata
  exact ⟨hdata.1, hdata.2.1, hdata.2.2.1⟩

/-- The occupied first-band affine model follows from the same original
placed border that supplies the stencil, including its terminal input. -/
theorem central_occupied_first_band_of_receipt {η : MarkedInner} {D : Diagram} {n : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (l := η.period.toNat) hTop hw) :
    CentralFirstBandAffine (wholePhysicalCoframeCap (cellProfile D).2 hTop) η.period.toNat
      (η.period.toNat + η.width) (topQuotientOf physicalLetters (chartBeta η.E)) := by
  have hps : η.period.toNat ≤ η.period.toNat + η.width := Nat.le_add_right _ _
  have hχ := actual_head_anchor_receipt (hp.trans_le hps) A.border.rows A.border.cols
    A.border.terminalRow A.border.leastCol A.border.inverse A.border.raw_mul
  have hr := A.readout
  dsimp only at hχ hr
  rw [hr.1] at hχ
  apply native_occupied_first_band hTop hp hps hw A.before A.after A.border.rows A.border.cols
    A.border.terminalRow A.border.leastCol A.border.inverse A.border.raw_mul A.border.mul_raw
    A.border.privateCut _ hχ.2.1 hr.1
  rw [← hr.2.1, ← hr.2.2.1]
  exact ⟨A.cell.window, hr.2.2.2⟩

/-- The occupied numerator really omits the selected raw; the caller uses
this only after it has retained the full actual stencil. -/
theorem central_occupied_numerator_omits {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (l := l) hTop hw) :
    let S := η.period.toNat + η.width
    ∀ i j, coframeTensor S A.cell.forward A.cell.backward i j ∈ centralOtherRaws S := by
  let S := η.period.toNat + η.width
  have hS : 0 < S := hp.trans_le (Nat.le_add_right _ _)
  have hr := A.readout
  dsimp only at hr
  rw [hr.2.1, hr.2.2.1]
  exact (actual_anchor_laurent_data S hS A.border.rows A.border.cols A.border.terminalRow
    A.border.leastCol A.border.inverse A.border.raw_mul).2

end SkewRestorationClock
