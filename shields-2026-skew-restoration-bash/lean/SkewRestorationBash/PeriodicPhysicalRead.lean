/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PeriodicCoframeModule
import SkewRestorationBash.CommonCut
import SkewRibbonPeriod.Aligned.LiftSection.PositiveResidueCompose

/-!
# Literal flags and physical coframe equations

Read the actual complete original proper matrix, with the genuine unit at raw
zero. No support condition at the positive grid is imposed in this reader.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe
open SkewCofactorIndependence (BetaDiagram)
open scoped Polynomial Matrix

/-- The raw series with the literal physical value one at degree zero. -/
noncomputable def periodicPhysicalRaw : PowerSeries PhysicalCoframeField :=
  seriesOf physicalCoframeLetters

private theorem raw_matrix_reindexed_at_cut {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : ι → ℕ) (L : ℕ) (hcut : HasSquareCutBefore row col L) :
    let A := cutRawMatrix raw row col
    let e := cutFlagEquiv row L
    A.submatrix e e = Matrix.fromBlocks
      (A.toSquareBlockProp (fun i => row i < L)) 0
      (A.toBlock (fun i => ¬ row i < L) (fun i => row i < L))
      (A.toSquareBlockProp (fun i => ¬ row i < L)) := by
  dsimp only
  ext (i | i) (j | j)
  · rfl
  · have hj : L ≤ col j.val := (row_col_from_cut_iff hcut j.val).mp (not_lt.mp j.property)
    change raw ((row i.val : ℤ) - col j.val) = 0
    exact hneg _ (by have hi := i.property; omega)
  · rfl
  · rfl

private noncomputable abbrev periodicBeta (D : Diagram) := profileBetaDiagram (cellProfile D).2

private theorem periodic_beta_span {D : Diagram} (hD : IsConnectedSkew D) :
    SkewCoframeRigidity.Coframe.span (periodicBeta D) = SkewGluing.span D := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  rw [profileBetaDiagram_span]
  exact ((congrArg SkewGluing.span hv).trans (span_translate v)).symm

/-- Proper row membership before the true terminal row is precisely the
literal row word in the original's content frame. -/
theorem periodic_original_row_word {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ}
    (hk : k < SkewGluing.span D) :
    k ∈ rowSet (periodicBeta D) ↔ Xw D (k : ℤ) = 1 := by
  let P := (cellProfile D).2
  let B := periodicBeta D
  have hnorm : B.col (Fin.last _) = 0 := P.zeta_last
  have he : ((k : ℤ) ∈ SkewRibbonPeriod.betaX D) = ((k : ℤ) ∈ Set.range B.row) := by
    apply propext
    change (k : ℤ) ∈ Finset.univ.image P.xi ↔ (k : ℤ) ∈ Set.range P.xi
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hmem := SkewRibbonPeriod.mem_betaX_iff_Xw hD (k : ℤ)
  rw [he, mem_range_row B hnorm, periodic_beta_span hD] at hmem
  have hne : (k : ℤ) ≠ (SkewGluing.span D : ℤ) := by omega
  have htop : (k : ℤ) ≤ (SkewGluing.span D : ℤ) := by exact_mod_cast hk.le
  rw [or_iff_right hne, and_iff_right htop] at hmem
  have hr : (∃ i ∈ rowSet B, (k : ℤ) = (i : ℤ)) ↔ k ∈ rowSet B := by
    constructor
    · rintro ⟨i, hi, he⟩
      have h : k = i := by exact_mod_cast he
      simpa only [h] using hi
    · intro hk
      exact ⟨k, hk, rfl⟩
  rw [hr] at hmem
  refine hmem.trans ⟨And.right, ?_⟩
  intro h
  refine ⟨?_, h⟩
  by_contra! hz
  have hk0 : k = 0 := by omega
  simp only [hk0, Nat.cast_zero, Xw_zero, zero_ne_one] at h

/-- Positive proper columns are read from the actual original, not from a
reconstruction which could discard a genuine scalar flag. -/
theorem periodic_original_col_word {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ}
    (h0 : 0 < k) (hk : k < SkewGluing.span D) :
    k ∈ colSet (periodicBeta D) ↔ Yw D (k : ℤ) = 1 := by
  let P := (cellProfile D).2
  let B := periodicBeta D
  have hnorm : B.col (Fin.last _) = 0 := P.zeta_last
  have he : ((k : ℤ) ∈ SkewRibbonPeriod.betaY D) = ((k : ℤ) ∈ Set.range B.col) := by
    apply propext
    change (k : ℤ) ∈ Finset.univ.image P.zeta ↔ (k : ℤ) ∈ Set.range P.zeta
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hmem := SkewRibbonPeriod.mem_betaY_iff_Yw hD (k : ℤ)
  rw [he, mem_range_col B hnorm] at hmem
  have hne : (k : ℤ) ≠ 0 := by omega
  have hpos : 0 ≤ (k : ℤ) := Int.natCast_nonneg _
  have htop : (k : ℤ) < (SkewGluing.span D : ℤ) := by exact_mod_cast hk
  have hc : (∃ s ∈ colSet B, (k : ℤ) = (s : ℤ)) ↔ k ∈ colSet B := by
    constructor
    · rintro ⟨i, hi, he⟩
      have h : k = i := by exact_mod_cast he
      simpa only [h] using hi
    · intro hk
      exact ⟨k, hk, rfl⟩
  simpa only [hne, false_or, hc, hpos, htop, true_and] using hmem

private theorem periodic_physical_proper_det {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) : (properMatrixOf physicalCoframeLetters D).det ≠ 0 := by
  have he : physicalEmbed.mapMatrix (properMatrixOf physicalCoframeLetters D) =
      properMatrixOf SkewCoframeRigidity.UnitCase.normLetters D := by
    rw [← properMatrixOf_map]
    exact congrArg (fun h => properMatrixOf h D) (funext physicalEmbed_letter)
  intro hz
  have hh := congrArg Matrix.det he
  rw [← RingHom.map_det, hz, map_zero] at hh
  exact SkewCoframeRigidity.UnitCase.properDet_normLetters_ne_zero hD hh.symm

private theorem periodic_coeff_zero_of_no_column {D : Diagram} {k : ℕ}
    (hk : 0 < k) (h : k ∉ colSet (periodicBeta D)) : (cellPhysicalCoframe D).coeff k = 0 := by
  unfold cellPhysicalCoframe physicalCoframe coframeOf
  rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right hk.ne', zero_add,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : k ≠ colPos (periodicBeta D) i := fun he => h
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩)
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hi, mul_zero]

private theorem periodic_raw_product_zero_at_row {D : Diagram} {k : ℕ}
    (hk : k ∈ rowSet (periodicBeta D)) :
    PowerSeries.coeff k (periodicPhysicalRaw * (cellPhysicalCoframe D :
      PowerSeries PhysicalCoframeField)) = 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  have he := numeratorOf_coeff_rowPos physicalCoframeLetters (periodicBeta D)
    (periodic_physical_proper_det (profileBetaDiagram_connected (cellProfile D).2)) i
  rw [numeratorOf_coeff, ite_eq_left (rowPos_lt_span (periodicBeta D) i)] at he
  exact he

/-- The actual physical coframe satisfies the periodic equations once the
literal required rows and allowed positive residues have been identified. -/
theorem periodic_physical_equations_of_flags {p s L : ℕ} {D : Diagram}
    (hD : IsConnectedSkew D) (hL : L ≤ SkewGluing.span D)
    (r : Fin s → Fin p) (c : Fin s ↪ Fin p)
    (hRows : ∀ k < L, (∃ i, k % p = (r i).val) → Xw D (k : ℤ) = 1)
    (hCols : ∀ k < L, k % p ≠ 0 → Yw D (k : ℤ) = 1 → ∃ j, k % p = (c j).val) :
    PeriodicCoframeEquations r c L periodicPhysicalRaw
      (cellPhysicalCoframe D : PowerSeries PhysicalCoframeField) := by
  constructor
  · intro k hk hk0 hcol
    rw [Polynomial.coeff_coe]
    have hp : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hk0
    apply periodic_coeff_zero_of_no_column hp
    intro h
    obtain ⟨j, hj⟩ := hCols k hk hk0 ((periodic_original_col_word hD hp (hk.trans_le hL)).mp h)
    exact hcol j hj
  · intro k hk hr
    exact periodic_raw_product_zero_at_row
      ((periodic_original_row_word hD (hk.trans_le hL)).mpr (hRows k hk hr))

/-- The actual earlier square, reindexed without altering any row or column.
Its inverse is in the original physical fraction field, not in a residue. -/
theorem periodic_original_first_square {D : Diagram} (hD : IsConnectedSkew D)
    {p : ℕ} (hp : p ≤ SkewGluing.span D) (hCut : HasPhysicalSquareCutBefore D p) :
    ∃ (s : ℕ) (r : Fin s → Fin p) (c : Fin s ↪ Fin p),
      (∀ i : Fin s, 0 < (r i).val) ∧
      (∀ k < p, (∃ i, (r i).val = k) ↔ Xw D (k : ℤ) = 1) ∧
      (∀ k < p, 0 < k → ((∃ j, (c j).val = k) ↔ Yw D (k : ℤ) = 1)) ∧
      ∃ B : Matrix (Fin s) (Fin s) PhysicalCoframeField,
        B * periodicCoframeMatrix r c periodicPhysicalRaw = 1 := by
  classical
  let T := periodicBeta D
  let J := BeforeCut (rowPos T) p
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hCut' : HasSquareCutBefore (rowPos T) (colPos T) p := hCut
  let r (i : Fin (Fintype.card J)) : Fin p := ⟨rowPos T (e i).val, (e i).property⟩
  let c : Fin (Fintype.card J) ↪ Fin p :=
    ⟨fun i => ⟨colPos T (e i).val, (hCut' (e i).val).mp (e i).property⟩,
      fun i j hh => e.injective (Subtype.ext (colPos_injective T (congrArg Fin.val hh)))⟩
  refine ⟨_, r, c, fun i => rowPos_pos T (e i).val, ?_, ?_, ?_⟩
  · intro k hk
    rw [← periodic_original_row_word hD (hk.trans_le hp)]
    constructor
    · rintro ⟨i, hi⟩
      exact Finset.mem_image.mpr ⟨(e i).val, Finset.mem_univ _, hi⟩
    · intro h
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      let j : J := ⟨i, by rw [he]; exact hk⟩
      exact ⟨e.symm j, by change rowPos T (e (e.symm j)).val = k; simpa only
        [e.apply_symm_apply] using he⟩
  · intro k hk hk0
    rw [← periodic_original_col_word hD hk0 (hk.trans_le hp)]
    constructor
    · rintro ⟨i, hi⟩
      exact Finset.mem_image.mpr ⟨(e i).val, Finset.mem_univ _, hi⟩
    · intro h
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      let j : J := ⟨i, (hCut' i).mpr (by rw [he]; exact hk)⟩
      exact ⟨e.symm j, by change colPos T (e (e.symm j)).val = k; simpa only
        [e.apply_symm_apply] using he⟩
  · let raw := letterOf physicalCoframeLetters
    let A := cutRawMatrix raw (rowPos T) (colPos T)
    let A₀ := A.toSquareBlockProp (fun i => rowPos T i < p)
    let E := cutFlagEquiv (rowPos T) p
    have ha : A = properMatrixOf physicalCoframeLetters T := by
      ext i j
      change raw ((rowPos T i : ℤ) - colPos T j) = raw (T.row i.succ - T.col j.castSucc)
      rw [rowPos_sub_colPos]
    have hA : IsUnit A := by
      rw [ha]
      exact (Matrix.isUnit_iff_isUnit_det _).mpr
        (periodic_physical_proper_det (profileBetaDiagram_connected (cellProfile D).2)).isUnit
    have hU : IsUnit (A.submatrix E E) := (Matrix.isUnit_submatrix_equiv E E).mpr hA
    have hs := raw_matrix_reindexed_at_cut raw (fun k hk => letterOf_of_neg _ hk)
      (rowPos T) (colPos T) p hCut'
    rw [hs] at hU
    have hU₀ : IsUnit A₀ := (Matrix.isUnit_fromBlocks_zero₁₂.mp hU).1
    have hEq : periodicCoframeMatrix r c periodicPhysicalRaw = A₀.submatrix e e := by
      ext i j
      let x := rowPos T (e i).val
      let y := colPos T (e j).val
      change (if y ≤ x then PowerSeries.coeff (x - y) periodicPhysicalRaw else 0) =
        raw ((x : ℤ) - y)
      by_cases h : y ≤ x
      · have he : ((x : ℤ) - y).toNat = x - y := by omega
        rw [ite_eq_left h, show raw ((x : ℤ) - y) = physicalCoframeLetters (x - y) by
          change letterOf physicalCoframeLetters _ = _
          rw [letterOf_of_nonneg _ (by omega), he]]
        simp only [periodicPhysicalRaw, seriesOf, PowerSeries.coeff_mk]
      · rw [ite_eq_right h]
        change 0 = letterOf physicalCoframeLetters _
        rw [letterOf_of_neg _ (by omega)]
    have hUnit : IsUnit (periodicCoframeMatrix r c periodicPhysicalRaw) := by
      rw [hEq]
      exact (Matrix.isUnit_submatrix_equiv e e).mpr hU₀
    exact ⟨_, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)⟩

end SkewRestorationBash
