/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsCentralLow

/-!
# Edge reductions for the central windows of the pure-cell exit

Windows at equal start positions are interchangeable (`cells_board_cast`), the regular reduction of
one adjacent central derivative holds in each of the four reads (`cells_adjacent_reduction`), and
every entry of every central window omits the selected raw (`cellsWin_mem_other`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- Boards at equal start positions are interchangeable. -/
theorem cells_board_cast {D : Diagram} {n a a' d : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} (h : a = a')
    (hw : a + (d + 1) ≤ n + 1) (hw' : a' + (d + 1) ≤ n + 1)
    (B : Nonempty (CentralReadingBoard hT hw)) : Nonempty (CentralReadingBoard hT hw') := by
  subst h
  exact B

/-- The regular reduction of one adjacent central derivative, for any of the four reads. -/
theorem cells_adjacent_reduction {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    (hD : D = η.compose C ∨ D = rotate (η.compose C) ∨ D = H ∨ D = rotate H)
    {n d i : ℕ} (hi : i + 1 < span C)
    (hp : η.width + 1 + (d + 1) = η.period.toNat) (q : Fin (d + 1))
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (ha : (i * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hb : (i * η.period.toNat + (η.width + 1)) + η.period.toNat + (d + 1) ≤ n + 1)
    (hBig : i * η.period.toNat + 2 * η.period.toNat ≤ n + 1)
    (ht : η.period.toNat + q.val < n + 1) :
    let p := η.period.toNat
    let S := p + η.width
    let t : Fin (n + 1) := ⟨p + q.val, ht⟩
    let Q := (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized
    let coeff := columnCoefficients (Q *ᵥ Pi.single t 1)
    let W := Shields.toeplitzLower (fun r => coeff (p + r)) (d + 1)
    let T := ordinaryStrideShift CohField (d + 1) q.val
    let D₀ := (matrixDerivative (rawLetterDerivation t.val) Q).submatrix
      (strideWindow hb) (strideWindow ha)
    CentralR2Reduction S T W (Q.submatrix (strideWindow ha) (strideWindow ha))
      (Q.submatrix (strideWindow hb) (strideWindow hb)) D₀ := by
  have hF := hη.isConnectedSkew_compose hC
  have hg (j : ℕ) (hj : j < span C) : _ ∧ _ :=
    ⟨original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj (Or.inl rfl),
     original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj (Or.inr rfl)⟩
  have hDc : IsConnectedSkew D ∧ cellSchur D = cellSchur (η.compose C) ∧
      ∀ j, j < span C → 
        GridBoundaryReturn D (j * η.period.toNat) (η.period.toNat + η.width) (η.width + 1) ∧
        GridBoundaryReturn D (j * η.period.toNat) (η.period.toNat + η.width) η.period.toNat := by
    rcases hD with rfl | rfl | rfl | rfl
    · exact ⟨hF, rfl, fun j hj => ⟨(hg j hj).1.1.1, (hg j hj).2.1.1⟩⟩
    · exact ⟨isConnectedSkew_rotate hF, cellSchur_rotate _,
        fun j hj => ⟨(hg j hj).1.1.2, (hg j hj).2.1.2⟩⟩
    · exact ⟨hH, hwhole, fun j hj => ⟨(hg j hj).1.2.1, (hg j hj).2.2.1⟩⟩
    · exact ⟨isConnectedSkew_rotate hH, (cellSchur_rotate _).trans hwhole,
        fun j hj => ⟨(hg j hj).1.2.2, (hg j hj).2.2.2⟩⟩
  obtain ⟨hDc, hDw, hgr⟩ := hDc
  have hij : i < span C := by omega
  obtain ⟨A⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole hD hij hp hT ha
  have hb' : ((i + 1) * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1 := by
    rw [Nat.succ_mul]; omega
  obtain ⟨B⟩ : Nonempty (CentralReadingBoard hT hb) :=
    cells_board_cast (a := (i + 1) * η.period.toNat + (η.width + 1)) (by ring) hb' hb
      (cells_board_exists hη hq hC hC₂ hd hne hH hwhole hD hi hp hT hb')
  have h1 : 1 < span C := by omega
  exact central_original_adjacent_r2 hη hq hC hC₂ hd hne hDc hDw hT hp.symm q ha hb hBig ht A B
    (by simpa using (hgr 1 h1).2) (hgr i hij).1 (hgr i hij).2
    (by simpa [Nat.succ_mul] using (hgr (i + 1) hi).2)

/-- The central window at stride position `k`, zero past the end of the grid. -/
noncomputable def cellsWin {D : Diagram} {n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (a p d k : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) CohField :=
  if hk : k * p + a + (d + 1) ≤ n + 1 then
    (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix
      (strideWindow hk) (strideWindow hk)
  else 0

/-- Every entry of every window omits the selected raw. -/
theorem cellsWin_mem_other {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    (hD : D = η.compose C ∨ D = rotate (η.compose C) ∨ D = H ∨ D = rotate H)
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (k : ℕ) (a b : Fin (d + 1)) :
    cellsWin hT (η.width + 1) η.period.toNat d k a b ∈
      centralOtherRaws (η.period.toNat + η.width) := by
  unfold cellsWin
  split_ifs with hk
  · have hHs : span H = span (η.compose C) := (span_eq_of_cellSchur_eq hH
      (hη.isConnectedSkew_compose hC) hwhole)
    have hspanZ : (span H : ℤ) = span C * η.period + η.widthZ :=
      hHs ▸ MarkedInner.span_compose_Z hη hC
    have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have hkM : k < span C := by
      by_contra hcon
      have h1 : (span C : ℤ) ≤ k := by exact_mod_cast not_lt.mp hcon
      have h2 : (k : ℤ) * η.period.toNat + (η.width + 1) + (d + 1) ≤ (n : ℤ) + 1 := by
        exact_mod_cast hk
      have h3 : (span H : ℤ) = n + 1 := by exact_mod_cast hspan
      have h4 : (η.width : ℤ) + 1 + (d + 1) = η.period := by
        rw [← hpZ]; exact_mod_cast hp
      have h5 : (0 : ℤ) < η.period := hη.period_pos
      rw [hpZ] at h2
      change _ = _ * _ + (η.width : ℤ) at hspanZ
      nlinarith
    exact cells_window_mem_other hη hq hC hC₂ hd hne hH hwhole hD hkM hM hp hT hk a b
  · exact (centralOtherRaws _).zero_mem
