/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsCentralEdge
import SkewRestorationClock.Exit.CellsCentralSelf
import SkewRestorationClock.CentralPointwisePath
import SkewRestorationClock.CentralActualR2Pair

/-!
# The paired central windows have zero total square energy
-/

open scoped Matrix WithZero

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem cells_omitted_map (S : ℕ) {d : ℕ} (A : Matrix (Fin d) (Fin d) CohField)
    (h : ∀ i j, A i j ∈ centralOtherRaws S) :
    (centralOtherRaws S).subtype.mapMatrix (centralOmittedMatrix S A h) = A := by
  apply Matrix.ext
  intro i j
  rfl

theorem cells_sub_cast {n a a' d : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)
    (h : a = a') (ha : a + (d + 1) ≤ n + 1) (ha' : a' + (d + 1) ≤ n + 1) :
    Q.submatrix (strideWindow ha) (strideWindow ha) =
      Q.submatrix (strideWindow ha') (strideWindow ha') := by
  subst h
  rfl

theorem cells_regular_congr {I J : Type*} (v : Valuation CohField ℤᵐ⁰)
    {A B : Matrix I J CohField} (h : A = B) (hA : ∀ i j, v (A i j) ≤ 1)
    (hB : ∀ i j, v (B i j) ≤ 1) : regularMatrix v A hA = regularMatrix v B hB := by
  subst h
  rfl

theorem cells_reg_map_congr {I J K : Type*} [Semiring K] (v : Valuation CohField ℤᵐ⁰)
    {A B : Matrix I J CohField} (h : A = B) (hA : ∀ i j, v (A i j) ≤ 1)
    (hB : ∀ i j, v (B i j) ≤ 1) (ρ : v.valuationSubring →+* K) :
    (regularMatrix v A hA).map ρ = (regularMatrix v B hB).map ρ := by
  rw [cells_regular_congr v h hA hB]

theorem cells_stride_shift_mem (S d q : ℕ) :
    ∀ i j, ordinaryStrideShift CohField d q i j ∈ centralOtherRaws S := by
  intro i j
  unfold ordinaryStrideShift
  simp only [Matrix.of_apply]
  split_ifs
  · exact (centralOtherRaws S).one_mem
  · exact (centralOtherRaws S).zero_mem

theorem cellsWin_zero {D : Diagram} {n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {a p d : ℕ}
    (h : a + (d + 1) ≤ n + 1) :
    cellsWin hT a p d 0 =
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix
        (strideWindow h) (strideWindow h) := by
  unfold cellsWin
  rw [dif_pos (by simpa using h)]
  apply Matrix.ext
  intro i j
  simp [strideWindow]

theorem cellsWin_pos {D : Diagram} {n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {a p d k : ℕ}
    (h : k * p + a + (d + 1) ≤ n + 1) :
    cellsWin hT a p d k =
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix
        (strideWindow h) (strideWindow h) := by
  rw [cellsWin, dif_pos h]

theorem cells_window_energy_zero {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat) (q : Fin (d + 1)) :
    let hHT := cells_top_of_span hH hspan
    let T := ordinaryStrideShift CohField (d + 1) q.val
    let W := cellsWin hHT (η.width + 1) η.period.toNat d
    (∑ i ∈ Finset.range (span C - 1),
      tracePair T T (W (i + 1) - W i) (W (i + 1) - W i)) = 0 := by
  intro hHT T W
  have hF := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact (span_eq_of_cellSchur_eq hH hF hwhole).symm
  have hFT := cells_top_of_span hF hspanF
  have hFrT := cells_top_of_span (isConnectedSkew_rotate hF) (span_rotate.trans hspanF)
  have hHrT := cells_top_of_span (isConnectedSkew_rotate hH) (span_rotate.trans hspan)
  set S := η.period.toNat + η.width with hS
  have mem (D : Diagram) (hD : D = η.compose C ∨ D = rotate (η.compose C) ∨ D = H ∨ D = rotate H)
      (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (k : ℕ) :=
    cellsWin_mem_other hη hq hC hC₂ hd hne hH hwhole hD hM hspan hp hT k
  let A₁ : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) (centralOtherRaws S) := fun k =>
    centralOmittedMatrix S (cellsWin hHT (η.width + 1) η.period.toNat d k)
      (mem H (Or.inr (Or.inr (Or.inl rfl))) hHT k)
  let A₂ : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) (centralOtherRaws S) := fun k =>
    centralOmittedMatrix S (cellsWin hHrT (η.width + 1) η.period.toNat d k)
      (mem (rotate H) (Or.inr (Or.inr (Or.inr rfl))) hHrT k)
  let F₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) (centralOtherRaws S) :=
    centralOmittedMatrix S (cellsWin hFT (η.width + 1) η.period.toNat d 0)
      (mem (η.compose C) (Or.inl rfl) hFT 0)
  let F₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) (centralOtherRaws S) :=
    centralOmittedMatrix S (cellsWin hFrT (η.width + 1) η.period.toNat d 0)
      (mem (rotate (η.compose C)) (Or.inr (Or.inl rfl)) hFrT 0)
  let Ts : Matrix (Fin (d + 1)) (Fin (d + 1)) (centralOtherRaws S) :=
    centralOmittedMatrix S T (cells_stride_shift_mem S (d + 1) q.val)
  have hN : n + 1 = span C * η.period.toNat + η.width := by
    have hHs : span H = span (η.compose C) := span_eq_of_cellSchur_eq hH hF hwhole
    have hspanZ : (span H : ℤ) = span C * η.period + η.widthZ :=
      hHs ▸ MarkedInner.span_compose_Z hη hC
    have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have : ((n + 1 : ℕ) : ℤ) = ((span C * η.period.toNat + η.width : ℕ) : ℤ) := by
      push_cast
      rw [hpZ]
      have h3 : (span H : ℤ) = n + 1 := by exact_mod_cast hspan
      have h4 : η.widthZ = η.width := rfl
      linarith
    exact_mod_cast this
  have hEnd : A₁ (span C - 1) = A₁ 0 := by
    have hM0 : 0 < span C := by omega
    have h₀ : (η.width + 1) + (d + 1) ≤ n + 1 := by
      rw [hN]; nlinarith [Nat.mul_le_mul_right η.period.toNat hM]
    have h₁ : ((span C - 1) * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1 := by
      obtain ⟨m, hm⟩ : ∃ m, span C = m + 1 := ⟨span C - 1, by omega⟩
      rw [hN, hm, Nat.add_sub_cancel]
      nlinarith
    have hE := cells_end_windows_eq hη hq hC hC₂ hd hne hH hwhole hHT hp h₀ h₁
    apply Matrix.ext
    intro a b
    apply Subtype.ext
    change cellsWin hHT (η.width + 1) η.period.toNat d (span C - 1) a b =
      cellsWin hHT (η.width + 1) η.period.toNat d 0 a b
    rw [cellsWin_pos hHT h₁, cellsWin_zero hHT h₀]
    exact (congrFun (congrFun hE a) b).symm
  have hk_of_lt (k : ℕ) (hk : k < span C) : k * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1 := by
    rw [hN]
    obtain ⟨m, hm⟩ : ∃ m, span C = k + 1 + m := ⟨span C - k - 1, by omega⟩
    rw [hm]
    nlinarith
  have hB0 : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1 := by
    have := hk_of_lt 0 (by omega); simpa using this
  have hKey : ∀ i < span C,
      cellsWin hHT (η.width + 1) η.period.toNat d i +
          cellsWin hHrT (η.width + 1) η.period.toNat d i =
        cellsWin hFT (η.width + 1) η.period.toNat d 0 +
          cellsWin hFrT (η.width + 1) η.period.toNat d 0 := by
    intro i hi'
    have hA := hk_of_lt i hi'
    have hn := cells_paired_node hη hq hC hC₂ hd hne hH hwhole hi' (k := 0) (by omega) hspan hp hA
      hB0
    have hh := original_head_diagonal_pair hF hH hwhole.symm hB0 hFT hFrT hHT hHrT
    rw [cellsWin_pos hHT hA, cellsWin_pos hHrT hA, cellsWin_pos hFT hB0, cellsWin_pos hFrT hB0]
    exact hn.trans hh
  have hNode : ∀ i ≤ span C - 1, A₁ i + A₂ i = F₁ + F₂ := by
    intro i hi
    have key := hKey i (by omega)
    apply Matrix.ext
    intro a b
    apply Subtype.ext
    simpa [A₁, A₂, F₁, F₂, centralOmittedMatrix] using congrFun (congrFun key a) b
  have hSelfC : ∀ i < span C,
      tracePair T T (cellsWin hHT (η.width + 1) η.period.toNat d i)
          (cellsWin hHT (η.width + 1) η.period.toNat d i) +
        tracePair T T (cellsWin hHrT (η.width + 1) η.period.toNat d i)
          (cellsWin hHrT (η.width + 1) η.period.toNat d i) =
      tracePair T T (cellsWin hFT (η.width + 1) η.period.toNat d 0)
          (cellsWin hFT (η.width + 1) η.period.toNat d 0) +
        tracePair T T (cellsWin hFrT (η.width + 1) η.period.toNat d 0)
          (cellsWin hFrT (η.width + 1) η.period.toNat d 0) := by
    intro i hi'
    have hA := hk_of_lt i hi'
    have hs := cells_paired_self_trace hη hq hC hC₂ hd hne hH hwhole hi' (k := 0) (by omega)
      hspan hp hA hB0 q
    obtain ⟨H₀⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
      (D := H) (Or.inr (Or.inr (Or.inl rfl))) (i := 0) (by omega) hp hHT hB0
    obtain ⟨H₁⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
      (D := rotate H) (Or.inr (Or.inr (Or.inr rfl))) (i := 0) (by omega) hp hHrT hB0
    obtain ⟨F₀⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
      (D := η.compose C) (Or.inl rfl) (i := 0) (by omega) hp hFT hB0
    obtain ⟨F₁'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
      (D := rotate (η.compose C)) (Or.inr (Or.inl rfl)) (i := 0) (by omega) hp hFrT hB0
    have hf := original_four_read_central_self_trace hF hH hwhole.symm hFT hFrT hHT hHrT hB0
      F₀ F₁' H₀ H₁ q
    dsimp only at hs hf
    rw [cellsWin_pos hHT hA, cellsWin_pos hHrT hA, cellsWin_pos hFT hB0,
      cellsWin_pos hFrT hB0]
    exact hs.trans hf
  have hSelf : ∀ i ≤ span C - 1, tracePair Ts Ts (A₁ i) (A₁ i) + tracePair Ts Ts (A₂ i) (A₂ i) =
      tracePair Ts Ts F₁ F₁ + tracePair Ts Ts F₂ F₂ := by
    intro i hi
    have key := hSelfC i (by omega)
    let ι := (centralOtherRaws S).subtype
    apply Subtype.ext
    change ι (tracePair Ts Ts (A₁ i) (A₁ i) + tracePair Ts Ts (A₂ i) (A₂ i)) =
      ι (tracePair Ts Ts F₁ F₁ + tracePair Ts Ts F₂ F₂)
    rw [map_add, map_add, central_map_tracePair, central_map_tracePair, central_map_tracePair,
      central_map_tracePair]
    simp only [A₁, A₂, F₁, F₂, Ts, cells_omitted_map]
    exact key
  have hFst : ∀ i < span C, cellsWin hFT (η.width + 1) η.period.toNat d i =
      cellsWin hFT (η.width + 1) η.period.toNat d 0 := by
    intro i hi'
    have hA := hk_of_lt i hi'
    obtain ⟨Fj⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
      (D := η.compose C) (Or.inl rfl) hi' hp hFT hA
    obtain ⟨Fk⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
      (D := η.compose C) (Or.inl rfl) (i := 0) (by omega) hp hFT hB0
    have := (central_source_diagonal_eq hη hq hC hi' (k := 0) (by omega) hp hFT hA hB0 Fj Fk).2
    rw [cellsWin_pos hFT hA, cellsWin_pos hFT hB0]
    exact this
  have hFrSt : ∀ i < span C, cellsWin hFrT (η.width + 1) η.period.toNat d i =
      cellsWin hFrT (η.width + 1) η.period.toNat d 0 := by
    intro i hi'
    have hA := hk_of_lt i hi'
    have hh := original_head_diagonal_pair hF hH hwhole.symm hA hFT hFrT hHT hHrT
    have hk := hKey i hi'
    dsimp only at hh
    rw [← cellsWin_pos hHT hA, ← cellsWin_pos hHrT hA, ← cellsWin_pos hFT hA,
      ← cellsWin_pos hFrT hA] at hh
    have h2 := hh.symm.trans hk
    rw [hFst i hi'] at h2
    exact add_left_cancel h2
  have hp2 : 2 ≤ η.period.toNat := by omega
  have ht : η.period.toNat + q.val < n + 1 := by
    have := q.isLt
    rw [hN]
    nlinarith [Nat.mul_le_mul_right η.period.toNat hM]
  have hne0 : (⟨η.period.toNat + q.val, ht⟩ : Fin (n + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have arith : ∀ i, i + 1 < span C →
      (i * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1 ∧
      i * η.period.toNat + (η.width + 1) + η.period.toNat + (d + 1) ≤ n + 1 ∧
      i * η.period.toNat + 2 * η.period.toNat ≤ n + 1 := by
    intro i hi1
    refine ⟨hk_of_lt i (by omega), ?_, ?_⟩
    · have := hk_of_lt (i + 1) hi1
      rw [Nat.succ_mul] at this
      omega
    · rw [hN]
      obtain ⟨m, hm⟩ : ∃ m, span C = i + 2 + m := ⟨span C - i - 2, by omega⟩
      rw [hm]
      nlinarith
  let v := centralInfinity S
  let ρv := IsLocalRing.residue v.valuationSubring
  let t0 : Fin (n + 1) := ⟨η.period.toNat + q.val, ht⟩
  let Wm (D : Diagram) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
      Matrix (Fin (d + 1)) (Fin (d + 1)) CohField :=
    Shields.toeplitzLower (fun r => columnCoefficients
      ((wholePhysicalCoframeCap (cellProfile D).2 hT).normalized *ᵥ Pi.single t0 1)
        (η.period.toNat + r)) (d + 1)
  have regW (D : Diagram)
      (hD : D = η.compose C ∨ D = rotate (η.compose C) ∨ D = H ∨ D = rotate H)
      (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
      ∀ a b, v (Wm D hT a b) ≤ 1 := by
    obtain ⟨ha, hb, hBig⟩ := arith 0 (by omega)
    exact (cells_adjacent_reduction hη hq hC hC₂ hd hne hH hwhole hD (i := 0) (by omega) hp q hT
      ha hb hBig ht).movingRegular
  have regT : ∀ a b, v (T a b) ≤ 1 := by
    obtain ⟨ha, hb, hBig⟩ := arith 0 (by omega)
    exact (cells_adjacent_reduction hη hq hC hC₂ hd hne hH hwhole
      (Or.inr (Or.inr (Or.inl rfl))) (i := 0) (by omega) hp q hHT ha hb hBig ht).shiftRegular
  have key := central_closed_pointwise_paths_energy S Ts F₁ F₂ A₁ A₂ (span C - 1)
    ((regularMatrix v (Wm H hHT) (regW H (Or.inr (Or.inr (Or.inl rfl))) hHT)).map ρv)
    ((regularMatrix v (Wm (rotate H) hHrT) (regW _ (Or.inr (Or.inr (Or.inr rfl))) hHrT)).map ρv)
    ((regularMatrix v (Wm (η.compose C) hFT) (regW _ (Or.inl rfl) hFT)).map ρv)
    ((regularMatrix v (Wm (rotate (η.compose C)) hFrT)
      (regW _ (Or.inr (Or.inl rfl)) hFrT)).map ρv)
    hEnd hNode hSelf
  dsimp only at key
  have comm (D : Diagram)
      (hD : D = η.compose C ∨ D = rotate (η.compose C) ∨ D = H ∨ D = rotate H)
      (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
      Commute ((centralOmittedResidue S).mapMatrix Ts)
        ((regularMatrix v (Wm D hT) (regW D hD hT)).map ρv) := by
    have h1 := central_reduced_connection_commutes (d := d + 1) S q.val
      (fun r => columnCoefficients
        ((wholePhysicalCoframeCap (cellProfile D).2 hT).normalized *ᵥ Pi.single t0 1)
          (η.period.toNat + r)) regT (regW D hD hT)
    have h2 := central_omitted_matrix_regular_map S T (cells_stride_shift_mem S (d + 1) q.val)
    have h3 : (centralOmittedResidue S).mapMatrix Ts = (regularMatrix v T regT).map ρv := h2
    rw [h3]
    exact h1
  have hsum := key (comm H (Or.inr (Or.inr (Or.inl rfl))) hHT)
    (comm (rotate H) (Or.inr (Or.inr (Or.inr rfl))) hHrT)
    (comm (η.compose C) (Or.inl rfl) hFT) (comm (rotate (η.compose C)) (Or.inr (Or.inl rfl)) hFrT)
    (by
      intro i hi
      have hi1 : i + 1 < span C := by omega
      obtain ⟨ha, hb, hBig⟩ := arith i hi1
      have hb' := hk_of_lt (i + 1) hi1
      have RH := cells_adjacent_reduction hη hq hC hC₂ hd hne hH hwhole (D := H)
        (Or.inr (Or.inr (Or.inl rfl))) hi1 hp q hHT ha hb hBig ht
      have RrH := cells_adjacent_reduction hη hq hC hC₂ hd hne hH hwhole (D := rotate H)
        (Or.inr (Or.inr (Or.inr rfl))) hi1 hp q hHrT ha hb hBig ht
      have RF := cells_adjacent_reduction hη hq hC hC₂ hd hne hH hwhole (D := η.compose C)
        (Or.inl rfl) hi1 hp q hFT ha hb hBig ht
      have RrF := cells_adjacent_reduction hη hq hC hC₂ hd hne hH hwhole
        (D := rotate (η.compose C)) (Or.inr (Or.inl rfl)) hi1 hp q hFrT ha hb hBig ht
      have hc := original_four_read_r2_constants hF hH hwhole.symm hFT hFrT hHT hHrT ha hb
        (S := S) ⟨⟨η.period.toNat + q.val, ht⟩, hne0⟩ RF.derivativeRegular RrF.derivativeRegular
        RH.derivativeRegular RrH.derivativeRegular
      have eH := RH.projection
      have eHr := RrH.projection
      have eF := RF.projection
      have eFr := RrF.projection
      dsimp only at eH eHr eF eFr hc
      rw [eH, eHr, eF, eFr] at hc
      have rA₁ : ∀ k, (centralOmittedResidue S).mapMatrix (A₁ k) =
          (regularMatrix v (cellsWin hHT (η.width + 1) η.period.toNat d k)
            (fun a b => central_infinity_other
              (mem H (Or.inr (Or.inr (Or.inl rfl))) hHT k a b))).map ρv := fun k =>
        central_omitted_matrix_regular_map S _ _
      have rA₂ : ∀ k, (centralOmittedResidue S).mapMatrix (A₂ k) =
          (regularMatrix v (cellsWin hHrT (η.width + 1) η.period.toNat d k)
            (fun a b => central_infinity_other
              (mem (rotate H) (Or.inr (Or.inr (Or.inr rfl))) hHrT k a b))).map ρv := fun k =>
        central_omitted_matrix_regular_map S _ _
      have rF₁ : (centralOmittedResidue S).mapMatrix F₁ =
          (regularMatrix v (cellsWin hFT (η.width + 1) η.period.toNat d 0)
            (fun a b => central_infinity_other
              (mem (η.compose C) (Or.inl rfl) hFT 0 a b))).map ρv :=
        central_omitted_matrix_regular_map S _ _
      have rF₂ : (centralOmittedResidue S).mapMatrix F₂ =
          (regularMatrix v (cellsWin hFrT (η.width + 1) η.period.toNat d 0)
            (fun a b => central_infinity_other
              (mem (rotate (η.compose C)) (Or.inr (Or.inl rfl)) hFrT 0 a b))).map ρv :=
        central_omitted_matrix_regular_map S _ _
      have rT : (centralOmittedResidue S).mapMatrix Ts =
          (regularMatrix v T regT).map ρv := central_omitted_matrix_regular_map S _ _
      rw [rA₁ i, rA₁ (i + 1), rA₂ i, rA₂ (i + 1), rF₁, rF₂, rT]
      convert hc using 3
      · exact cells_reg_map_congr _ (cellsWin_pos _ ha) _ _ _
      · exact cells_reg_map_congr _
          ((cellsWin_pos _ hb').trans (cells_sub_cast _ (by ring) hb' hb)) _ _ _
      · exact cells_reg_map_congr _ (cellsWin_pos _ ha) _ _ _
      · exact cells_reg_map_congr _
          ((cellsWin_pos _ hb').trans (cells_sub_cast _ (by ring) hb' hb)) _ _ _
      · exact cells_reg_map_congr _ ((hFst i (by omega)).symm.trans (cellsWin_pos _ ha)) _ _ _
      · exact cells_reg_map_congr _ ((hFst (i + 1) hi1).symm.trans
          ((cellsWin_pos _ hb').trans (cells_sub_cast _ (by ring) hb' hb))) _ _ _
      · exact cells_reg_map_congr _ ((hFrSt i (by omega)).symm.trans (cellsWin_pos _ ha)) _ _ _
      · exact cells_reg_map_congr _ ((hFrSt (i + 1) hi1).symm.trans
          ((cellsWin_pos _ hb').trans (cells_sub_cast _ (by ring) hb' hb))) _ _ _)
  have h := congrArg (centralOtherRaws S).subtype hsum
  rw [map_sum, map_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [central_map_tracePair, map_sub]
  simp only [A₁, Ts, cells_omitted_map]
  rfl
