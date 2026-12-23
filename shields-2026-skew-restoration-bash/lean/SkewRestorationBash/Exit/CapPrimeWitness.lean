/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RowWitness

/-!
# A concrete instance with a cap prime of multiplicity one

The profile `r = (13, 2)`, `g = (1)` has span `14` and one proper flag pair with
`ξ₁ = 2`, `ζ₀ = 1`.  With `M = 2`, `p = 6`, `w = 2` and the single cell as the prime (span one):
its lower cap at precision `3` has determinant `h₁ = π` (multiplicity one), and the lower cap of its
half-turn is empty, with determinant one (multiplicity zero).  The examples below instantiate
`mate_occ_sum_eq_source` and `cap_exponents_eq_occ` with the mate equal to the source, so every cap
hypothesis is discharged with a genuine prime.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

def wP : Profile 1 where
  r := ![13, 2]
  g := ![1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

example : wP.xi 0 = 14 ∧ wP.xi 1 = 2 ∧ wP.zeta 0 = 1 ∧ wP.zeta 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem cut_of_xi_zeta {F : Diagram} {L : ℕ}
    (h : ∀ k : Fin (cellProfile F).1,
      (cellProfile F).2.xi k.succ < (L : ℤ) ↔ (cellProfile F).2.zeta k.castSucc < (L : ℤ)) :
    HasPhysicalSquareCutBefore F L := by
  unfold HasPhysicalSquareCutBefore
  intro B k
  have hk := h k
  simp only [SkewCoframeRigidity.Coframe.rowPos, SkewCoframeRigidity.Coframe.colPos,
    SkewAreaInduction.profileBetaDiagram, B]
  have hz : (cellProfile F).2.zeta (Fin.last (cellProfile F).1) = 0 := (cellProfile F).2.zeta_last
  rw [hz, sub_zero, sub_zero]
  have h1 : 0 ≤ (cellProfile F).2.xi k.succ := ((cellProfile F).2.xi_pos _).le
  have h2 : 0 ≤ (cellProfile F).2.zeta k.castSucc := (cellProfile F).2.zeta_nonneg _
  have e1 : (((cellProfile F).2.xi k.succ).toNat : ℤ) = (cellProfile F).2.xi k.succ :=
    Int.toNat_of_nonneg h1
  have e2 : (((cellProfile F).2.zeta k.castSucc).toNat : ℤ) = (cellProfile F).2.zeta k.castSucc :=
    Int.toNat_of_nonneg h2
  constructor
  · intro hx
    have : (((cellProfile F).2.xi k.succ) < (L : ℤ)) := by omega
    have := hk.mp this
    omega
  · intro hx
    have : (((cellProfile F).2.zeta k.castSucc) < (L : ℤ)) := by omega
    have := hk.mpr this
    omega

theorem wP_conn : IsConnectedSkew wP.cells := Profile.isConnectedSkew_cells wP

theorem wP_cut (L : ℕ) (hL : L ≠ 2) : HasPhysicalSquareCutBefore wP.cells L := by
  apply cut_of_xi_zeta
  rw [cellProfile_cells]
  intro k
  fin_cases k
  have h1 : wP.xi 1 = 2 := by decide
  have h2 : wP.zeta 0 = 1 := by decide
  change wP.xi 1 < (L : ℤ) ↔ wP.zeta 0 < (L : ℤ)
  rw [h1, h2]
  omega

theorem wP_rot_cut (L : ℕ) (hL : L ≠ 13) : HasPhysicalSquareCutBefore (rotate wP.cells) L := by
  apply cut_of_xi_zeta
  rw [cellProfile_rotate wP_conn, cellProfile_cells]
  intro k
  fin_cases k
  have h1 : wP.rotate.xi 1 = 13 := by decide
  have h2 : wP.rotate.zeta 0 = 12 := by decide
  change wP.rotate.xi 1 < (L : ℤ) ↔ wP.rotate.zeta 0 < (L : ℤ)
  rw [h1, h2]
  omega

theorem wP_span : span wP.cells = 14 := by
  have h := SkewRibbonPeriod.span_eq_xi_zero wP_conn
  rw [cellProfile_cells] at h
  have : wP.xi 0 = 14 := by decide
  simp only at h
  omega

theorem cell_schur_one :
    CornerGluing.cellSchur ({((0 : ℤ), (0 : ℤ))} : CornerGluing.Diagram) singleCell_conn.1 =
      MvPolynomial.X 1 := by
  rw [← SkewRibbonPeriod.skewCellSchur_eq_corner singleCell_conn.1]
  exact cellSchur_singleton _

theorem wP_cap_false (hc : HasPhysicalSquareCutBefore wP.cells (2 + 1)) :
    capRational ((((OneTailActualCap.ofCut wP.cells 2 hc).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map 2)).toBias.coherentDet) = MvPolynomial.X 1 := by
  rw [ofCut_capRational_eq_lowerWeakCap_detA hc, cellProfile_cells wP]
  change (lowerWeakCap (profileProperCap wP) (2 + 1)).detA = _
  rw [lowerWeakCap_detA]
  have : Unique (lowerCapSlots (profileProperCap wP) (2 + 1)) :=
    ⟨⟨⟨0, by simp [lowerCapSlots, profileProperCap]; decide⟩⟩,
      fun a => Subtype.ext (Subsingleton.elim _ _)⟩
  rw [Matrix.det_unique]
  simp only [Matrix.submatrix_apply]
  have h0 : ∀ x : (lowerCapSlots (profileProperCap wP) (2 + 1)), x.1 = 0 :=
    fun x => Subsingleton.elim _ _
  rw [h0 default]
  unfold profileJT
  simp only [Matrix.of_apply]
  have h1 : wP.xi (Fin.succ 0) - wP.zeta (Fin.castSucc 0) = 1 := by decide
  rw [h1]
  simp [hh, hPos]

theorem wP_cap_true (hc : HasPhysicalSquareCutBefore (rotate wP.cells) (2 + 1)) :
    capRational ((((OneTailActualCap.ofCut (rotate wP.cells) 2 hc).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map 2)).toBias.coherentDet) = 1 := by
  rw [ofCut_capRational_eq_lowerWeakCap_detA hc, cellProfile_rotate wP_conn,
    cellProfile_cells wP]
  change (lowerWeakCap (profileProperCap wP.rotate) (2 + 1)).detA = _
  rw [lowerWeakCap_detA]
  have : IsEmpty (lowerCapSlots (profileProperCap wP.rotate) (2 + 1)) := by
    refine ⟨fun a => ?_⟩
    have h := a.2
    simp only [lowerCapSlots, Finset.mem_filter, Finset.mem_univ, true_and] at h
    have h1 : (profileProperCap wP.rotate).X a.1 = 13 := by
      have h0 : a.1 = 0 := Subsingleton.elim _ _
      rw [h0]
      change wP.rotate.xi (Fin.succ 0) = 13
      decide
    omega
  exact Matrix.det_isEmpty

theorem wP_cut3 : HasPhysicalSquareCutBefore wP.cells (2 + 1) := wP_cut 3 (by omega)

theorem wP_rot_cut3 : HasPhysicalSquareCutBefore (rotate wP.cells) (2 + 1) :=
  wP_rot_cut 3 (by omega)

theorem cell_prime_not_dvd_one :
    ¬ CornerGluing.cellSchur ({((0 : ℤ), (0 : ℤ))} : CornerGluing.Diagram) singleCell_conn.1 ∣ 1 :=
  fun h => (CornerGluing.irreducible_cellSchur singleCell_conn).not_isUnit (isUnit_of_dvd_one h)

/-- `mate_occ_sum_eq_source` with a prime of multiplicity one: the mate equals the source, the
false cap has the single-cell prime once and the true cap not at all, so the two occupancy counts
of the first site add up to one. -/
example :
    occCount (oneTailOriginalRead wP.cells wP_conn (by rw [wP_span]) false) 6 1
        (CornerGluing.cellSchur ({((0 : ℤ), (0 : ℤ))} : CornerGluing.Diagram)
          singleCell_conn.1) 2 0 +
      occCount (oneTailOriginalRead wP.cells wP_conn (by rw [wP_span]) true) 6 1
        (CornerGluing.cellSchur ({((0 : ℤ), (0 : ℤ))} : CornerGluing.Diagram)
          singleCell_conn.1) 2 0 = ((1 + 0 : ℕ) : ℤ) :=
  mate_occ_sum_eq_source (F := wP.cells) (H := wP.cells) wP_conn wP_conn rfl (N := 13) (w := 2)
    (w' := 11) (p := 6) (by rw [wP_span]) (by rw [wP_span]) (by omega) wP_cut3 wP_cut3
    wP_rot_cut3 wP_rot_cut3 (P := {((0 : ℤ), (0 : ℤ))}) (hP := singleCell_conn) (by decide)
    (rK := 1) (rL := 0) (sK := 1) (sL := 0) (K' := 1) (L' := 1) (M' := 1) (Q' := 1)
    (by rw [wP_cap_false, cell_schur_one]; ring) cell_prime_not_dvd_one
    (by rw [wP_cap_true, pow_zero]; ring) cell_prime_not_dvd_one
    (by rw [wP_cap_false, cell_schur_one]; ring) cell_prime_not_dvd_one
    (by rw [wP_cap_true, pow_zero]; ring) cell_prime_not_dvd_one

end SkewRestorationBash
