/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PrivatePairCount
import SkewRestorationBash.Exit.UpperCapBridge

/-!
# A concrete instance of the grid hypotheses

The row of fourteen cells has a profile of rank zero, so every physical square cut holds, and
it is its own half-turn up to the profile.  With `M = 2`, `p = 6`, `w = 2` (so `N + 1 = 14 =
M * p + w`) and the single cell as the prime (span one), every hypothesis of
`private_pair_sum_eq_source`, `private_counts_sum_eq`, `hr_of_cap_products` and
`ofCut_cap_product_eq` is discharged: the examples below instantiate them.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)


def rowP14 : Profile 0 where
  r := ![14]
  g := Fin.elim0
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem rowP14_conn : IsConnectedSkew rowP14.cells := Profile.isConnectedSkew_cells rowP14

theorem rowP14_rank : (cellProfile rowP14.cells).1 = 0 := by rw [cellProfile_cells]

theorem rowP14_span : span rowP14.cells = 14 := by
  have h := SkewRibbonPeriod.span_eq_xi_zero rowP14_conn
  rw [cellProfile_cells] at h
  have : rowP14.xi 0 = 14 := by decide
  simp only at h
  omega

theorem rowP14_cut (L : ℕ) : HasPhysicalSquareCutBefore rowP14.cells L := by
  unfold HasPhysicalSquareCutBefore
  intro B i
  exfalso
  have := i.2
  have h := rowP14_rank
  omega

theorem rowP14_rot_conn : IsConnectedSkew (rotate rowP14.cells) := isConnectedSkew_rotate rowP14_conn

theorem rowP14_rot_rank : (cellProfile (rotate rowP14.cells)).1 = 0 := by
  rw [cellProfile_rotate rowP14_conn, cellProfile_cells]

theorem rowP14_rot_cut (L : ℕ) : HasPhysicalSquareCutBefore (rotate rowP14.cells) L := by
  unfold HasPhysicalSquareCutBefore
  intro B i
  exfalso
  have := i.2
  have h := rowP14_rot_rank
  omega

theorem rowP14_grid (X : Diagram) (hX : ∀ L, HasPhysicalSquareCutBefore X L) :
    OrdinaryRibbonGridCuts X 2 6 2 := ⟨fun j _ _ => hX _, fun j _ => hX _⟩

theorem singleCell_conn : CornerGluing.IsConnectedSkew ({((0 : ℤ), (0 : ℤ))} : CornerGluing.Diagram) :=
  isConnectedSkew_singleton _

/-- `private_pair_sum_eq_source` at the row, with the single cell as the prime. -/
example := @private_pair_sum_eq_source rowP14.cells rowP14.cells 13 2 6 2 rowP14_conn rowP14_conn rfl
    (by rw [rowP14_span]) (by rw [rowP14_span]) (by omega) (by omega) (by omega)
    (rowP14_grid _ rowP14_cut) (rowP14_grid _ rowP14_rot_cut) (rowP14_grid _ rowP14_cut)
    (rowP14_grid _ rowP14_rot_cut) {((0 : ℤ), (0 : ℤ))} singleCell_conn (by decide) (by decide)

/-- `private_counts_sum_eq` at the row. -/
example := @private_counts_sum_eq rowP14.cells rowP14.cells rowP14_conn rowP14_conn rfl 13 2 6
    (by omega) (by omega) (by rw [rowP14_span]) (by rw [rowP14_span]) (rowP14_cut _) (rowP14_cut _)
    (rowP14_rot_cut _) (rowP14_rot_cut _) (rowP14_cut _) (rowP14_cut _) (rowP14_rot_cut _)
    (rowP14_rot_cut _) {((0 : ℤ), (0 : ℤ))} singleCell_conn (by decide)

/-- `hr_of_cap_products` at the row. -/
example := @hr_of_cap_products rowP14.cells rowP14.cells rowP14_conn rowP14_conn rfl 13 2
    (by omega) (by rw [rowP14_span]) (by rw [rowP14_span]) (rowP14_cut _) (rowP14_cut _)
    (rowP14_rot_cut _) (rowP14_rot_cut _) {((0 : ℤ), (0 : ℤ))} singleCell_conn (by decide)

/-- `ofCut_cap_product_eq` at the row: spans `2 + 1 + 11`. -/
example := ofCut_cap_product_eq rowP14_conn rowP14_conn rfl (w := 2) (w' := 11)
    (by rw [rowP14_span]) (by rw [rowP14_span]) (rowP14_cut _) (rowP14_cut _) (rowP14_rot_cut _)
    (rowP14_rot_cut _)

/-- A diagram of profile rank zero has trivial cap determinants. -/
theorem capRational_rank_zero {D : Diagram} (hD : (cellProfile D).1 = 0) {w : ℕ}
    (hc : HasPhysicalSquareCutBefore D (w + 1)) :
    capRational ((((OneTailActualCap.ofCut D w hc).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) = 1 := by
  rw [ofCut_capRational_eq_lowerWeakCap_detA hc]
  haveI : IsEmpty (Fin (cellProfile D).1) := by rw [hD]; infer_instance
  have hcard : (lowerCapSlots (profileProperCap (cellProfile D).2) (w + 1)).card = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
  haveI : IsEmpty (Fin (lowerCapSlots (profileProperCap (cellProfile D).2) (w + 1)).card) := by
    rw [hcard]; infer_instance
  unfold SkewCoframeRigidity.CapRecognition.WeakCap.detA
  exact Matrix.det_isEmpty

/-- `ofCut_cap_multiplicity_sum_eq` at the row: all four caps have determinant one, so every
exponent is zero. -/
example : 0 + 0 = 0 + 0 :=
  @ofCut_cap_multiplicity_sum_eq rowP14.cells rowP14.cells rowP14_conn rowP14_conn rfl 2 11
    (by rw [rowP14_span]) (by rw [rowP14_span]) (rowP14_cut _) (rowP14_cut _) (rowP14_rot_cut _)
    (rowP14_rot_cut _) (CornerGluing.cellSchur {((0 : ℤ), (0 : ℤ))} singleCell_conn.1)
    (CornerGluing.irreducible_cellSchur singleCell_conn) 0 0 0 0 1 1 1 1
    (by rw [capRational_rank_zero rowP14_rank, pow_zero, one_mul])
    (by rw [capRational_rank_zero rowP14_rot_rank, pow_zero, one_mul])
    (by rw [capRational_rank_zero rowP14_rank, pow_zero, one_mul])
    (by rw [capRational_rank_zero rowP14_rot_rank, pow_zero, one_mul])
    (fun h => (CornerGluing.irreducible_cellSchur singleCell_conn).not_isUnit (isUnit_of_dvd_one h))
    (fun h => (CornerGluing.irreducible_cellSchur singleCell_conn).not_isUnit (isUnit_of_dvd_one h))
    (fun h => (CornerGluing.irreducible_cellSchur singleCell_conn).not_isUnit (isUnit_of_dvd_one h))
    (fun h => (CornerGluing.irreducible_cellSchur singleCell_conn).not_isUnit (isUnit_of_dvd_one h))

end SkewRestorationBash
