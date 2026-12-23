/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralNativeDiagonals

/-!
# Terminal support of the actual central readout

The earlier block of the retained two-block inverse is identified with the
full original high child before taking any Laurent coefficient. The
coordinates of the captured terminal input are those of the original gauge.
-/

open scoped Matrix WithZero

namespace SkewRestorationClock

open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)
open WithZero (exp)

noncomputable section

/-- The earlier raw inverse of the exact consecutive band is the bordered
inverse of the actual retained child, evaluated on its original flags. -/
theorem central_consecutive_early_border {I : Type*} [Fintype I] [DecidableEq I]
    {N c n S p : ℕ} (hBig : c + (n + 1) ≤ N + 1) (hSmall : c + (S + 1) ≤ N + 1)
    (rows cols : I ↪ Fin (N + 1)) (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) c)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (c + (n + 1)))
    (hm : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (c + (S + 1)))
    (R L : PowerSeries CohField) (χ : CohField)
    (cell : CellBorderWindow (l := p) hSmall (embeddedNegativeInverse rows cols B) R L χ) :
    let legs := centralBandEmbeddings rows cols ha hb
    let r := fun k => (legs.1 k).val
    let J := BeforeCut r (S + 1)
    let hmid := central_inside_band_cut hBig rows cols ha hb hm
    let A := (physicalRawMatrix (n + 1)).submatrix legs.1 legs.2
    let ri : J → Fin (S + 1) := fun i => ⟨(legs.1 i.val).val, i.property⟩
    let ci : J → Fin (S + 1) := fun i => ⟨(legs.2 i.val).val, (hmid i.val).mp i.property⟩
    ((-(A.toSquareBlockProp (fun j => r j < S + 1))⁻¹ : Matrix J J CohField) =
      cell.proper.submatrix ci ri - χ⁻¹ • (coframeTensor S R L).submatrix ci ri) := by
  let legs := centralBandEmbeddings rows cols ha hb
  let r := fun k => (legs.1 k).val
  let J := BeforeCut r (S + 1)
  let hmid := central_inside_band_cut hBig rows cols ha hb hm
  let A := (physicalRawMatrix (n + 1)).submatrix legs.1 legs.2
  let ri : J → Fin (S + 1) := fun i => ⟨(legs.1 i.val).val, i.property⟩
  let ci : J → Fin (S + 1) := fun i => ⟨(legs.2 i.val).val, (hmid i.val).mp i.property⟩
  let Q := embeddedNegativeInverse rows cols B
  have hunit : IsUnit A := central_band_raw_unit hBig rows cols ha hb ⟨⟨_, B, hAB, hBA⟩, rfl⟩
  have hblock := central_two_block_negative_inverse legs.1 legs.2 (S + 1) hmid hunit
  have hlarge := central_band_embedded_inverse hBig rows cols B hAB hBA ha hb
  change -(A.toSquareBlockProp (fun j => r j < S + 1))⁻¹ =
    cell.proper.submatrix ci ri - χ⁻¹ • (coframeTensor S R L).submatrix ci ri
  apply Matrix.ext
  intro i j
  have hi : strideWindow hBig (legs.2 i.val) = strideWindow hSmall (ci i) := Fin.ext rfl
  have hj : strideWindow hBig (legs.1 j.val) = strideWindow hSmall (ri j) := Fin.ext rfl
  have hbig := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
    M (legs.2 i.val) (legs.1 j.val)) hlarge
  change Q (strideWindow hBig (legs.2 i.val)) (strideWindow hBig (legs.1 j.val)) =
    embeddedNegativeInverse legs.1 legs.2 A⁻¹ (legs.2 i.val) (legs.1 j.val) at hbig
  rw [hi, hj, embedded_entry_at_flags] at hbig
  have hsplit := congrArg
    (fun M : Matrix (J ⊕ FromCut r (S + 1)) (J ⊕ FromCut r (S + 1)) CohField =>
      M (Sum.inl i) (Sum.inl j)) hblock
  change -A⁻¹ i.val j.val = -(A.toSquareBlockProp (fun j => r j < S + 1))⁻¹ i j at hsplit
  have hsmall := congrArg (fun M : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField => M (ci i) (ri j))
    cell.border
  exact hsplit.symm.trans (hbig.symm.trans hsmall)

end

/-- The proper terminal diagonal is low in the same original field. This
uses the ordinary cutoff on actual coordinates, not a bound on the whole
proper inverse across its lower crossing. -/
theorem central_native_proper_terminal_low {I : Type*} [Fintype I] [DecidableEq I]
    {S p : ℕ} (hspan : S + 1 ≤ 2 * p)
    (rows cols : I ↪ Fin (S + 1)) (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (S + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (S + 1)).submatrix rows cols = 1)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) p) :
    ∀ i j : Fin (S + 1), p ≤ i.val → p ≤ j.val →
      embeddedNegativeInverse rows cols B i j ∈ letterField p := by
  classical
  let A := (physicalRawMatrix (S + 1)).submatrix rows cols
  let r := fun i => (rows i).val
  let J := FromCut r p
  let L := letterField p
  let A₁ := A.toSquareBlockProp (fun i => ¬r i < p)
  have hA₁ (i j : J) : A₁ i j ∈ L := by
    have hcol : p ≤ (cols j.val).val :=
      (row_col_from_cut_iff hcut j.val).mp (Nat.le_of_not_gt j.property)
    have hrow := (rows i.val).isLt
    exact raw_short_mem (rows i.val) (cols j.val) (by omega)
  have hU : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  have hi := central_two_block_negative_inverse rows cols p hcut hU
  have hb : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  intro i j hpi hpj
  by_cases hic : i ∈ Set.range cols
  · obtain ⟨k, rfl⟩ := hic
    by_cases hjr : j ∈ Set.range rows
    · obtain ⟨l, rfl⟩ := hjr
      let x : J := ⟨k, not_lt.mpr ((row_col_from_cut_iff hcut _).mpr hpi)⟩
      let y : J := ⟨l, not_lt.mpr hpj⟩
      have hlast := congrArg (fun M : Matrix (BeforeCut r p ⊕ J) (BeforeCut r p ⊕ J) CohField =>
        M (Sum.inr x) (Sum.inr y)) hi
      change -A⁻¹ k l = -A₁⁻¹ x y at hlast
      rw [hb] at hlast
      rw [embedded_entry_at_flags, hlast]
      exact L.neg_mem (subfield_inverse_entries L A₁ hA₁ x y)
    · rw [embedded_entry_zero rows cols B _ _ (Or.inr hjr)]
      exact L.zero_mem
  · rw [embedded_entry_zero rows cols B _ _ (Or.inl hic)]
    exact L.zero_mem

private theorem terminal_toeplitz_band {N c d : ℕ} (h : c + d ≤ N) (f : ℕ → CohField) :
    (Shields.toeplitzLower f N).submatrix (strideWindow h) (strideWindow h) =
      Shields.toeplitzLower f d := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if c + j.val ≤ c + i.val then f (c + i.val - (c + j.val)) else 0) = _
  by_cases hji : j.val ≤ i.val
  · rw [ite_eq_left (Nat.add_le_add_left hji c), ite_eq_left hji]
    congr 1
    omega
  · rw [ite_eq_right (show ¬c + j.val ≤ c + i.val by omega), ite_eq_right hji]

private theorem terminal_low_regular {S p : ℕ} (hpS : p ≤ S) {x : CohField}
    (hx : x ∈ letterField p) : centralInfinity S x ≤ 1 := by
  apply central_infinity_other
  apply Subfield.closure_mono _ hx
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, ne_of_lt (hk.trans_le hpS), rfl⟩

private theorem transported_cell_proper {N c S p : ℕ} {h : c + (S + 1) ≤ N}
    {P Q : Matrix (Fin N) (Fin N) CohField} {R L : PowerSeries CohField} {χ : CohField}
    (e : P = Q) (cell : CellBorderWindow (l := p) h P R L χ) :
    (show CellBorderWindow (l := p) h Q R L χ from e ▸ cell).proper = cell.proper := by
  cases e
  rfl

/-- The whole normalized terminal input, including both genuine lower
crossings, is regular at infinity. The actual high child comes from its
preserved `CellBorderWindow` and its own proper inverse; all low supports
are consequences of the real private cut and occupied band widths. -/
theorem central_actual_terminal_column_regular {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {N c n p w S : ℕ} (hSize : n + 1 = 2 * p) (hSpan : S = p + w) (hw : w < p)
    (hBig : c + (n + 1) ≤ N + 1) (hSmall : c + (S + 1) ≤ N + 1)
    (C : PhysicalCoframeCap N)
    (rows cols : I ↪ Fin (N + 1)) (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (hEmb : C.negativeInverse = embeddedNegativeInverse rows cols B)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) c)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (c + (n + 1)))
    (hm : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (c + (S + 1)))
    (R L : PowerSeries CohField) (χ : CohField) (hχ : centralInfinity S χ = exp 1)
    (cell : CellBorderWindow (l := p) hSmall C.negativeInverse R L χ)
    (r₀ c₀ : J ↪ Fin (S + 1)) (B₀ : Matrix J J CohField)
    (hAB₀ : (physicalRawMatrix (S + 1)).submatrix r₀ c₀ * B₀ = 1)
    (hBA₀ : B₀ * (physicalRawMatrix (S + 1)).submatrix r₀ c₀ = 1)
    (hPriv : HasSquareCutBefore (fun i => (r₀ i).val) (fun i => (c₀ i).val) p)
    (hProper : cell.proper = embeddedNegativeInverse r₀ c₀ B₀)
    (hNum : ∀ i j, coframeTensor S R L i j ∈ centralOtherRaws S)
    (hLow : ∀ k < p, C.coefficients k ∈ letterField p)
    (hRecip : ∀ k < 2 * p, centralInfinity S (Shields.recipCoeff C.coefficients k) ≤
      exp (if k < p then 0 else 1 : ℤ))
    (u i : Fin (n + 1)) (hu : p ≤ u.val) :
    centralInfinity S (C.normalized (strideWindow hBig i) (strideWindow hBig u)) ≤ 1 := by
  subst S
  let S := p + w
  let cap := centralBandEmbeddings rows cols ha hb
  let hmid := central_inside_band_cut hBig rows cols ha hb hm
  let r := fun k => (cap.1 k).val
  let J₀ := BeforeCut r (S + 1)
  let ri : J₀ → Fin (S + 1) := fun j => ⟨(cap.1 j.val).val, j.property⟩
  let ci : J₀ → Fin (S + 1) := fun j => ⟨(cap.2 j.val).val, (hmid j.val).mp j.property⟩
  have hpS : p ≤ S := by omega
  have hpTerm : S + 1 ≤ 2 * p := by omega
  let cell' : CellBorderWindow (l := p) hSmall (embeddedNegativeInverse rows cols B) R L χ :=
    hEmb ▸ cell
  have he := central_consecutive_early_border hBig hSmall rows cols B hAB hBA ha hb hm R L χ cell'
  have hcop : cell'.proper = cell.proper := transported_cell_proper hEmb cell
  let P₀ := cell.proper.submatrix ci ri
  let G := (coframeTensor S R L).submatrix ci ri
  let A := (physicalRawMatrix (n + 1)).submatrix cap.1 cap.2
  have hborder : -(A.toSquareBlockProp (fun j => r j < S + 1))⁻¹ = P₀ - χ⁻¹ • G := by
    change _ = cell'.proper.submatrix ci ri - χ⁻¹ • G at he
    rw [hcop] at he
    exact he
  have hLoTerm (j k : J₀) (hk : u.val ≤ (cap.1 k.val).val) (hj : p ≤ (cap.2 j.val).val) :
      centralInfinity S (P₀ j k) ≤ 1 := by
    apply terminal_low_regular hpS
    change cell.proper (ci j) (ri k) ∈ letterField p
    rw [hProper]
    exact central_native_proper_terminal_low hpTerm r₀ c₀ B₀ hAB₀ hBA₀ hPriv
      (ci j) (ri k) hj (hu.trans hk)
  have hcutTerm (j k : J₀) (hk : u.val ≤ (cap.1 k.val).val) (hj : (cap.2 j.val).val < p) :
      P₀ j k = 0 := cell.private_cut (ci j) (ri k) hj (hu.trans hk)
  have hOmit (j k : J₀) : centralInfinity S (G j k) ≤ 1 :=
    central_infinity_other (hNum (ci j) (ri k))
  have hReg := central_two_block_column_regular hSize hpS cap.1 cap.2 hmid
    χ hχ C.coefficients (Shields.recipCoeff C.coefficients)
    (fun k hk => terminal_low_regular hpS (hLow k hk)) hRecip u hu
  have hReg' := hReg P₀ G hborder hLoTerm hcutTerm hOmit i
  have hG : (C.gauge : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField).IsLowerTriangular := by
    intro j k hjk
    have hnat : j.val < k.val := hjk
    change Shields.toeplitzLower C.coefficients (N + 1) j k = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt hnat)]
  let W := regularWindowGauge hBig C.gauge hG
  have hWin : (W : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField) =
      Shields.toeplitzLower C.coefficients (n + 1) :=
    terminal_toeplitz_band hBig C.coefficients
  have hWinInv : (↑W⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField) =
      Shields.toeplitzLower (Shields.recipCoeff C.coefficients) (n + 1) :=
    terminal_toeplitz_band hBig (Shields.recipCoeff C.coefficients)
  have hEntry := central_actual_consecutive_column hBig rows cols B hAB hBA ha hb hm C.gauge hG u i
  change normalizedInverse C.gauge (embeddedNegativeInverse rows cols B) (strideWindow hBig i)
    (strideWindow hBig u) =
      centralTwoBlockColumn cap.1 cap.2 (S + 1)
        (↑W⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField) ↑W u i at hEntry
  rw [hWin, hWinInv] at hEntry
  change centralInfinity S (normalizedInverse C.gauge C.negativeInverse _ _) ≤ 1
  rw [hEmb, hEntry]
  exact hReg'

end SkewRestorationClock
