/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCentralIdentity
import SkewRestorationBash.Exit.StraightHeadCentralRankIdentity

/-!
# The aggregate central identity of the pure-cell mate

Multiplying the pair identities `det Hj · det H_{M-1-j} = c²` over all central positions and
fixing the sign by the least-weight monomial gives `∏_{j<M} det Hj = c^M`
(`a27geometry:head-budget`, the aggregate square identity), with no hypothesis on the mate's
individual central boards.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField CohRing)

theorem hasUnitMin_one : HasUnitMin (1 : CohRing) 0 := by
  refine ⟨by simp, ?_⟩
  intro a ha hne
  have : a = 0 := by
    have := MvPolynomial.support_one (R := ℚ) (σ := ℕ)
    rw [MvPolynomial.support_one] at ha
    simpa using ha
  exact absurd this hne

theorem exists_unitMin_prod {ι : Type*} (s : Finset ι) (f : ι → CohRing)
    (h : ∀ i ∈ s, ∃ μ, HasUnitMin (f i) μ) : ∃ μ, HasUnitMin (∏ i ∈ s, f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using hasUnitMin_one⟩
  | insert a s ha ih =>
    obtain ⟨μ, hμ⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ν, hν⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    exact ⟨μ + ν, hμ.mul hν⟩

theorem exists_unitMin_pow (P : CohRing) {μ : ℕ →₀ ℕ} (h : HasUnitMin P μ) (k : ℕ) :
    ∃ ν, HasUnitMin (P ^ k) ν := by
  induction k with
  | zero => exact ⟨0, by simpa using hasUnitMin_one⟩
  | succ k ih =>
    obtain ⟨ν, hν⟩ := ih
    rw [pow_succ]
    exact ⟨ν + μ, hν.mul h⟩

open scoped Classical in
theorem cells_central_aggregate {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTFr : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ∃ q : ℕ → CohField,
      (∀ j, j < span C → ∃ (hA : j * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1)
        (B : CentralReadingBoard hTH hA), B.board.det = q j) ∧
      ∏ j ∈ Finset.range (span C), q j =
        (completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
          η.period.toNat η.width).detA) ^ span C := by
  set p := η.period.toNat with hpdef
  set M := span C with hMdef
  have hfit : ∀ j (hj : j < M), j * p + (η.width + 1) + (d + 1) ≤ n + 1 := by
    intro j hj
    have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right _ hj
    have h2 : (j + 1) * p = j * p + p := by ring
    omega
  have hex : ∀ j (hj : j < M), Nonempty (CentralReadingBoard hTH (hfit j hj)) := fun j hj =>
    cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := H) (Or.inr (Or.inr (Or.inl rfl))) hj hp
      hTH (hfit j hj)
  let bd : ∀ j (hj : j < M), CentralReadingBoard hTH (hfit j hj) := fun j hj => (hex j hj).some
  let q : ℕ → CohField := fun j => if h : j < M then (bd j h).board.det else 1
  let P : ℕ → CohRing := fun j => if h : j < M then (bd j h).board.polyDet else 1
  have hPq : ∀ j, physEval (P j) = q j := by
    intro j
    by_cases h : j < M
    · simp only [P, q, dif_pos h]
      exact (bd j h).board.physEval_polyDet
    · simp only [P, q, dif_neg h]
      simp
  have hPu : ∀ j, ∃ μ, HasUnitMin (P j) μ := by
    intro j
    by_cases h : j < M
    · simp only [P, dif_pos h]
      exact ⟨_, (bd j h).board.hasUnitMin (bd j h).board.feasible⟩
    · simp only [P, dif_neg h]
      exact ⟨0, hasUnitMin_one⟩
  -- the source board and the constant
  have h0A : 0 * p + (η.width + 1) + (d + 1) ≤ n + 1 := by
    have := hfit 0 (by omega)
    simpa using this
  have hF : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact span_eq_of_cellSchur_eq hF hH hwhole.symm
  obtain ⟨F0⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := η.compose C) (Or.inl rfl) (by omega : 0 < M) hp hTF h0A
  have hc0 : F0.board.det = completeIntoCohField (middleWeakCap
      (profileProperCap (cellProfile η.E).2) p η.width).detA := by
    have hv : ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (0 * p)
        (0 * p + (p + η.width)) := by
      intro h
      have := cellsStart_zero (η.compose C) p (p + η.width)
      rw [cellsStartIndicator_eq_ite, if_pos h] at this
      omega
    have hgrid : ∀ j, j < M →
        GridBoundaryReturn (η.compose C) (j * p) (p + η.width) (η.width + 1) ∧
        GridBoundaryReturn (η.compose C) (j * p) (p + η.width) p := by
      intro j hj
      have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
        (Or.inl rfl)
      have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
        (Or.inr rfl)
      exact ⟨h1.1.1, h2.1.1⟩
    have e1 := slot_central_window_const hη hq hC hC₂ hd hne hF rfl (by omega) hspanF hp hTF hN
      hgrid h0A F0 (by omega : 0 < M) hv
    have e2 := vacant_central_window_const hη hq hC hC₂ hd hne hF rfl (by omega) hspanF (by omega) hTF hN
      hgrid (by omega : 0 < M) hv
    exact e1.symm.trans e2
  -- the pair identity at every position
  have hpair : ∀ j, j < M → q j * q (M - 1 - j) =
      (completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2) p
        η.width).detA) ^ 2 := by
    intro j hj
    have hm : M - 1 - j < M := by omega
    have := cells_central_det_identity hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw hTH hTF hTHr
      hTFr hj (bd j hj) (bd (M - 1 - j) hm)
    simpa only [q, dif_pos hj, dif_pos hm] using this
  have hsq : (∏ j ∈ Finset.range M, q j) * (∏ j ∈ Finset.range M, q j) =
      (completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2) p
        η.width).detA) ^ M * (completeIntoCohField (middleWeakCap
          (profileProperCap (cellProfile η.E).2) p η.width).detA) ^ M := by
    have hrefl : ∏ j ∈ Finset.range M, q (M - 1 - j) = ∏ j ∈ Finset.range M, q j :=
      Finset.prod_range_reflect q M
    calc (∏ j ∈ Finset.range M, q j) * (∏ j ∈ Finset.range M, q j)
        = (∏ j ∈ Finset.range M, q j) * ∏ j ∈ Finset.range M, q (M - 1 - j) := by rw [hrefl]
      _ = ∏ j ∈ Finset.range M, (q j * q (M - 1 - j)) := (Finset.prod_mul_distrib).symm
      _ = ∏ j ∈ Finset.range M, (completeIntoCohField (middleWeakCap
          (profileProperCap (cellProfile η.E).2) p η.width).detA) ^ 2 :=
          Finset.prod_congr rfl fun j hj => hpair j (Finset.mem_range.mp hj)
      _ = _ := by rw [Finset.prod_const, Finset.card_range]; ring
  -- the sign
  obtain ⟨μ, hμ⟩ := exists_unitMin_prod (Finset.range M) P (fun j _ => hPu j)
  obtain ⟨ν, hν⟩ := exists_unitMin_pow F0.board.polyDet
    (F0.board.hasUnitMin F0.board.feasible) M
  have hPQ : (∏ j ∈ Finset.range M, P j) = F0.board.polyDet ^ M := by
    apply eq_of_sq_eq_of_unitMin hμ hν
    apply physEval_injective
    rw [map_mul, map_mul, map_prod, map_pow, F0.board.physEval_polyDet, hc0]
    simp only [hPq]
    exact hsq
  refine ⟨q, fun j hj => ⟨hfit j hj, bd j hj, by simp only [q, dif_pos hj]⟩, ?_⟩
  have := congrArg physEval hPQ
  rw [map_prod, map_pow, F0.board.physEval_polyDet, hc0] at this
  simpa only [hPq] using this

end SkewRestorationBash
