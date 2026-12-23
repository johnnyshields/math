/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralEndpointReadout

/-!
# Equality of the two native end operators in one reading

Equal translated flags at genuine end cuts determine the same complete weak
inverse. Both end operators are conjugated by the restriction of the same
original Toeplitz gauge, not by the gauge of the reflected whole.
-/

open scoped Matrix

open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)
open SkewAreaInduction (profileBetaDiagram)
open SkewGluing (Profile)
namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

private theorem native_band_coordinate_ranges {I : Type*} {N a d : ℕ}
    (h : a + d ≤ N) (rows cols : I ↪ Fin N)
    (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + d)) :
    let legs := centralBandEmbeddings rows cols ha hb
    ∀ x : Fin d,
      (x ∈ Set.range legs.1 ↔ strideWindow h x ∈ Set.range rows) ∧
      (x ∈ Set.range legs.2 ↔ strideWindow h x ∈ Set.range cols) := by
  let J := CentralBandFlags (fun i => (rows i).val) a (a + d)
  let legs := centralBandEmbeddings rows cols ha hb
  have hinj : Function.Injective (strideWindow h) := by
    intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    change a + i.val = a + j.val at hh
    omega
  have hrows (i : J) : strideWindow h (legs.1 i) = rows i.val.val := by
    apply Fin.ext
    change a + ((rows i.val.val).val - a) = (rows i.val.val).val
    have hlo : a ≤ (rows i.val.val).val := Nat.le_of_not_gt i.val.property
    omega
  have hcols (i : J) : strideWindow h (legs.2 i) = cols i.val.val := by
    apply Fin.ext
    change a + ((cols i.val.val).val - a) = (cols i.val.val).val
    have hlo : a ≤ (cols i.val.val).val := (row_col_from_cut_iff ha _).mp
      (Nat.le_of_not_gt i.val.property)
    omega
  dsimp only
  intro x
  constructor
  · constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val.val, (hrows i).symm⟩
    · rintro ⟨j, hj⟩
      have hvw : (strideWindow h x).val = a + x.val := rfl
      have hv : (rows j).val = a + x.val := (congrArg Fin.val hj).trans hvw
      have hlo : a ≤ (rows j).val := by rw [hv]; exact Nat.le_add_right a x.val
      have hhi : (rows j).val < a + d := by
        rw [hv]
        exact Nat.add_lt_add_left x.isLt a
      let i : J := ⟨⟨j, not_lt.mpr hlo⟩, hhi⟩
      exact ⟨i, hinj ((hrows i).trans hj)⟩
  · constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val.val, (hcols i).symm⟩
    · rintro ⟨j, hj⟩
      have hvw : (strideWindow h x).val = a + x.val := rfl
      have hv : (cols j).val = a + x.val := (congrArg Fin.val hj).trans hvw
      have hclo : a ≤ (cols j).val := by rw [hv]; exact Nat.le_add_right a x.val
      have hchi : (cols j).val < a + d := by rw [hv]; exact Nat.add_lt_add_left x.isLt a
      have hlo : a ≤ (rows j).val := (row_col_from_cut_iff ha j).mpr hclo
      have hhi : (rows j).val < a + d := (hb j).mpr hchi
      let i : J := ⟨⟨j, not_lt.mpr hlo⟩, hhi⟩
      exact ⟨i, hinj ((hcols i).trans hj)⟩

/-- Literal native end flags and real cuts give equal normalized end operators
in a single directed read. This is the physical endpoint receipt for the
connection telescope in `eq:central-laurent-R3`. -/
theorem central_end_operators_eq_of_literal_flags {I : Type*} [Fintype I] [DecidableEq I]
    {N a b d : ℕ} (C : PhysicalCoframeCap N) (ha : a + (d + 1) ≤ N + 1)
    (hb : b + (d + 1) ≤ N + 1) (rows cols : I ↪ Fin (N + 1)) (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (hC : C.negativeInverse = embeddedNegativeInverse rows cols B)
    (ha₀ : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (ha₁ : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + (d + 1)))
    (hb₀ : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) b)
    (hb₁ : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (b + (d + 1)))
    (hr : ∀ i : Fin (d + 1),
      strideWindow ha i ∈ Set.range rows ↔ strideWindow hb i ∈ Set.range rows)
    (hc : ∀ i : Fin (d + 1),
      strideWindow ha i ∈ Set.range cols ↔ strideWindow hb i ∈ Set.range cols) :
    C.normalized.submatrix (strideWindow ha) (strideWindow ha) =
      C.normalized.submatrix (strideWindow hb) (strideWindow hb) := by
  let legsA := centralBandEmbeddings rows cols ha₀ ha₁
  let legsB := centralBandEmbeddings rows cols hb₀ hb₁
  let H := physicalRawMatrix (d + 1)
  let A := H.submatrix legsA.1 legsA.2
  let B' := H.submatrix legsB.1 legsB.2
  have hrange : Set.range legsA.1 = Set.range legsB.1 := by
    ext i
    exact ((native_band_coordinate_ranges ha rows cols ha₀ ha₁ i).1.trans
      (hr i)).trans ((native_band_coordinate_ranges hb rows cols hb₀ hb₁ i).1.symm)
  have hcrange : Set.range legsA.2 = Set.range legsB.2 := by
    ext i
    exact ((native_band_coordinate_ranges ha rows cols ha₀ ha₁ i).2.trans
      (hc i)).trans ((native_band_coordinate_ranges hb rows cols hb₀ hb₁ i).2.symm)
  have hu : IsUnit ((physicalRawMatrix (N + 1)).submatrix rows cols) :=
    ⟨⟨_, B, hAB, hBA⟩, rfl⟩
  have haU : IsUnit A := central_band_raw_unit ha rows cols ha₀ ha₁ hu
  have hbU : IsUnit B' := central_band_raw_unit hb rows cols hb₀ hb₁ hu
  have hP : embeddedNegativeInverse legsA.1 legsA.2 A⁻¹ =
      embeddedNegativeInverse legsB.1 legsB.2 B'⁻¹ := by
    apply embedded_inverse_eq_of_flag_ranges legsA.1 legsA.2 legsB.1 legsB.2 H A⁻¹ B'⁻¹
    · exact Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp haU)
    · exact Matrix.mul_nonsing_inv B' ((Matrix.isUnit_iff_isUnit_det B').mp hbU)
    · exact hrange
    · exact hcrange
  have hG : (C.gauge : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField).IsLowerTriangular := by
    intro i j hij
    have he : i.val < j.val := hij
    change Shields.toeplitzLower C.coefficients (N + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt he)]
  have hWin : regularWindowGauge ha C.gauge hG = regularWindowGauge hb C.gauge hG := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change Shields.toeplitzLower C.coefficients (N + 1) (strideWindow ha i) (strideWindow ha j) =
      Shields.toeplitzLower C.coefficients (N + 1) (strideWindow hb i) (strideWindow hb j)
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
    change (if a + j.val ≤ a + i.val then C.coefficients (a + i.val - (a + j.val)) else 0) =
      (if b + j.val ≤ b + i.val then C.coefficients (b + i.val - (b + j.val)) else 0)
    by_cases hji : j.val ≤ i.val
    · rw [ite_eq_left (Nat.add_le_add_left hji a), ite_eq_left (Nat.add_le_add_left hji b)]
      congr 1
      omega
    · rw [ite_eq_right (show ¬ a + j.val ≤ a + i.val by omega),
          ite_eq_right (show ¬ b + j.val ≤ b + i.val by omega)]
  have hleft := central_normalized_band_of_cuts ha rows cols B hAB hBA ha₀ ha₁ C.gauge hG
  have hright := central_normalized_band_of_cuts hb rows cols B hAB hBA hb₀ hb₁ C.gauge hG
  change (normalizedInverse C.gauge C.negativeInverse).submatrix _ _ =
    (normalizedInverse C.gauge C.negativeInverse).submatrix _ _
  rw [hC, hleft, hright]
  change normalizedInverse (regularWindowGauge ha C.gauge hG)
      (embeddedNegativeInverse legsA.1 legsA.2 A⁻¹) =
    normalizedInverse (regularWindowGauge hb C.gauge hG)
      (embeddedNegativeInverse legsB.1 legsB.2 B'⁻¹)
  rw [hWin, hP]

private theorem flags_mem_under_int_cast {I : Type*} {n : ℕ}
    (E : I ↪ Fin n) (a : I → ℤ) (h : ∀ i, ((E i).val : ℤ) = a i) (x : Fin n) :
    x ∈ Set.range E ↔ (x.val : ℤ) ∈ Set.range a := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (h i).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Fin.ext (Int.ofNat_injective ((h i).trans hi))⟩

/-- The synchronized original endpoints give the telescope receipt in the
same directed gauge. In the opposite read the same result is applied to
its own native child and its own gauge. -/
theorem central_end_operators_of_directed_sync {N r s M p w d : ℕ} (hM : 0 < M)
    (P : Profile r) (Y : Profile s)
    (hP : P.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w)
    (hY : Y.xi 0 = ((p + w : ℕ) : ℤ)) (hp : p = w + 1 + (d + 1))
    (hLeft : w + 1 + (d + 1) ≤ N + 1)
    (hRight : (M - 1) * p + w + 1 + (d + 1) ≤ N + 1)
    (hL₀ : HasSquareCutBefore (fun i => (wholeProperRows P hP i).val)
      (fun i => (wholeProperCols P hP i).val) (w + 1))
    (hL₁ : HasSquareCutBefore (fun i => (wholeProperRows P hP i).val)
      (fun i => (wholeProperCols P hP i).val) (w + 1 + (d + 1)))
    (hR₀ : HasSquareCutBefore (fun i => (wholeProperRows P hP i).val)
      (fun i => (wholeProperCols P hP i).val) ((M - 1) * p + w + 1))
    (hR₁ : HasSquareCutBefore (fun i => (wholeProperRows P hP i).val)
      (fun i => (wholeProperCols P hP i).val) ((M - 1) * p + w + 1 + (d + 1)))
    (hForward : ∀ k < p,
      (k ∈ Set.range (rowPos (profileBetaDiagram P)) ↔
        k ∈ Set.range (rowPos (profileBetaDiagram Y))) ∧
      (k ∈ Set.range (colPos (profileBetaDiagram P)) ↔
        k ∈ Set.range (colPos (profileBetaDiagram Y))))
    (hBack : ∀ k < p,
      (k ∈ Set.range (rowPos (profileBetaDiagram P.rotate)) ↔
        k ∈ Set.range (rowPos (profileBetaDiagram Y.rotate))) ∧
      (k ∈ Set.range (colPos (profileBetaDiagram P.rotate)) ↔
        k ∈ Set.range (colPos (profileBetaDiagram Y.rotate)))) :
    let Q := (wholePhysicalCoframeCap P hP).normalized
    Q.submatrix (strideWindow hLeft) (strideWindow hLeft) =
      Q.submatrix (strideWindow hRight) (strideWindow hRight) := by
  let C := wholePhysicalCoframeCap P hP
  let rows := wholeProperRows P hP
  let cols := wholeProperCols P hP
  have hCast : P.xi 0 = ((M * p + w : ℕ) : ℤ) :=
    hP.trans (congrArg (fun n : ℕ => (n : ℤ)) hN)
  have hEnd := central_terminal_original_flags hM P Y hCast hY hBack
  have hYr (j : Fin s) : (rowPos (profileBetaDiagram Y) j : ℤ) = Y.xi j.succ := by
    have h := rowPos_cast (profileBetaDiagram Y) j
    change _ = Y.xi j.succ - Y.zeta (Fin.last s) at h
    rwa [Y.zeta_last, sub_zero] at h
  have hYc (j : Fin s) : (colPos (profileBetaDiagram Y) j : ℤ) = Y.zeta j.castSucc := by
    have h := colPos_cast (profileBetaDiagram Y) j
    change _ = Y.zeta j.castSucc - Y.zeta (Fin.last s) at h
    rwa [Y.zeta_last, sub_zero] at h
  have hrY (k : ℕ) : k ∈ Set.range (rowPos (profileBetaDiagram Y)) ↔
      (k : ℤ) ∈ Set.range (Y.xi ∘ Fin.succ) := by
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, (hYr j).symm⟩
    · rintro ⟨j, hj⟩; exact ⟨j, Int.ofNat_injective ((hYr j).trans hj)⟩
  have hcY (k : ℕ) : k ∈ Set.range (colPos (profileBetaDiagram Y)) ↔
      (k : ℤ) ∈ Set.range (Y.zeta ∘ Fin.castSucc) := by
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, (hYc j).symm⟩
    · rintro ⟨j, hj⟩; exact ⟨j, Int.ofNat_injective ((hYc j).trans hj)⟩
  have hrow (i : Fin (d + 1)) :
      strideWindow hLeft i ∈ Set.range rows ↔ strideWindow hRight i ∈ Set.range rows := by
    let x := w + 1 + i.val
    have hx : x < p := by have hi := i.isLt; dsimp [x]; omega
    have hxp : w < x := by dsimp [x]; omega
    have hL : strideWindow hLeft i ∈ Set.range rows ↔
        x ∈ Set.range (rowPos (profileBetaDiagram P)) := by
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j, (grid_row_coordinates P hP j).symm.trans (congrArg Fin.val hj)⟩
      · rintro ⟨j, hj⟩
        exact ⟨j, Fin.ext ((grid_row_coordinates P hP j).trans hj)⟩
    have hR := flags_mem_under_int_cast rows (P.xi ∘ Fin.succ) (whole_proper_row_int P hP)
      (strideWindow hRight i)
    have hAt : (strideWindow hRight i).val = (M - 1) * p + x := by
      change (M - 1) * p + w + 1 + i.val = (M - 1) * p + x
      dsimp [x]
      omega
    rw [hAt] at hR
    exact (hL.trans ((hForward x hx).1.trans (hrY x))).trans
      (((hEnd x hxp hx).1).symm.trans hR.symm)
  have hcol (i : Fin (d + 1)) :
      strideWindow hLeft i ∈ Set.range cols ↔ strideWindow hRight i ∈ Set.range cols := by
    let x := w + 1 + i.val
    have hx : x < p := by have hi := i.isLt; dsimp [x]; omega
    have hxp : w < x := by dsimp [x]; omega
    have hL : strideWindow hLeft i ∈ Set.range cols ↔
        x ∈ Set.range (colPos (profileBetaDiagram P)) := by
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j, (grid_col_coordinates P hP j).symm.trans (congrArg Fin.val hj)⟩
      · rintro ⟨j, hj⟩
        exact ⟨j, Fin.ext ((grid_col_coordinates P hP j).trans hj)⟩
    have hR := flags_mem_under_int_cast cols (P.zeta ∘ Fin.castSucc) (whole_proper_col_int P hP)
      (strideWindow hRight i)
    have hAt : (strideWindow hRight i).val = (M - 1) * p + x := by
      change (M - 1) * p + w + 1 + i.val = (M - 1) * p + x
      dsimp [x]
      omega
    rw [hAt] at hR
    exact (hL.trans ((hForward x hx).2.trans (hcY x))).trans
      (((hEnd x hxp hx).2).symm.trans hR.symm)
  exact central_end_operators_eq_of_literal_flags C hLeft hRight rows cols (wholeProperInverse P)
    (whole_proper_inverse_laws P hP).1 (whole_proper_inverse_laws P hP).2
    (grid_whole_inverse_eq P hP) hL₀ hL₁ hR₀ hR₁ hrow hcol

end SkewRestorationBash
