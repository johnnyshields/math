-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/StrictSingleton.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.AlignedCover
import SkewRibbonPeriod.Coincident.Entry.CornerHat
import SkewJacobiNegative.CornerMinors
import SkewJacobiNegative.BetaEndpointCounts
import Shields.LinearAlgebra.Matrix.DesnanotJacobi

/-!
# The strict singleton's complete determinant observations

The strict supplier is separate from the geometric chart consumer. The Hall cuts are
reconstructed from the four actual ordered beta supports, and moving the selected row
and column gives the same sign on all condensation products. The weak pivot is not a
connected lower input.
-/

namespace SkewAreaInduction

open SkewGluing MvPolynomial
open scoped BigOperators

private noncomputable def fullBoard {n : ℕ} (P : Profile n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda := Matrix.of fun i j => hh (rawIndex P i j)

/-- The unsigned determinant on deleting the true outer corner: both exterior borders are
removed from the actual ordered complete board, not from a contracted response matrix. -/
noncomputable def singletonProperWhole (D : Diagram) : Lambda :=
  let P := (cellProfile D).2
  betaDet (fun i : Fin (cellProfile D).1 => P.xi i.succ) (fun j => P.zeta j.castSucc)

private theorem proper_whole_ne_zero {D : Diagram} (_hD : IsConnectedSkew D) :
    singletonProperWhole D ≠ 0 := by
  unfold singletonProperWhole betaDet
  let P := (cellProfile D).2
  let u := fun i : Fin (cellProfile D).1 => P.xi i.succ
  let v := fun i : Fin (cellProfile D).1 => P.zeta i.castSucc
  change (Matrix.of fun i j => hh (u i - v j)).det ≠ 0
  have hM : (Matrix.of fun i j => hh (u i - v j)) = SkewJacobiNegative.betaBoard u v := by
    apply Matrix.ext
    intro i j
    exact (SkewJacobiNegative.complete_eq_hh _).symm
  rw [hM]
  exact SkewJacobiNegative.betaBoard_det_ne_zero u v
    (P.xi_strictAnti.comp_strictMono Fin.strictMono_succ)
    (P.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc)
    (fun i => by
      have h := P.xi_succ_sub_zeta_castSucc i
      have hg : (0 : ℤ) ≤ P.g i := by positivity
      dsimp only [u, v]
      omega)

private theorem eq_of_associated_cell_whole {D E : Diagram} (hD : IsSkew D) (hE : IsSkew E)
    (h : Associated (cellSchur D) (cellSchur E)) : cellSchur D = cellSchur E := by
  rw [SkewRibbonPeriod.cellSchur_eq_corner_skew hD, SkewRibbonPeriod.cellSchur_eq_corner_skew hE]
  rw [SkewRibbonPeriod.cellSchur_eq_corner_skew hD, SkewRibbonPeriod.cellSchur_eq_corner_skew hE] at h
  exact CornerGluing.cellSchur_eq_of_associated hD hE h

private theorem connected_whole_irreducible {D : Diagram} (hD : IsConnectedSkew D) :
    Irreducible (cellSchur D) := by
  rw [cellSchur_of_isConnectedSkew hD]
  exact irreducible_schur _ _

private theorem derivative_of_unique_site {n : ℕ} (P : Profile n) (k : ℕ+)
    (i j : Fin (n + 1)) (hsite : rawIndex P i j = ((k : ℕ) : ℤ))
    (hunique : ∀ i' j', rawIndex P i' j' = ((k : ℕ) : ℤ) → i' = i ∧ j' = j) :
    pderiv k P.schur = (-1 : Lambda) ^ (i.val + j.val) *
      ((fullBoard P).submatrix i.succAbove j.succAbove).det := by
  classical
  rw [pderiv_profile_schur]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp only [ite_eq_left hsite, fullBoard]
    · intro i' _ hne
      exact ite_eq_right (fun h => hne (hunique i' j h).1)
    · simp
  · intro j' _ hne
    exact Finset.sum_eq_zero fun i' _ => ite_eq_right (fun h => hne (hunique i' j' h).2)
  · simp

/-- Strict singleton hypotheses on the two physical boards. The global minimum and diagonal
bound are attached to the original; the active occurrence is retained with its own indices. -/
structure StrictSingletonSite {F : Diagram} (G : SingletonGeometry F) (k : ℕ+) where
  iF : Fin ((cellProfile F).1 + 1)
  jF : Fin ((cellProfile F).1 + 1)
  iQ : Fin ((cellProfile G.Q).1 + 1)
  jQ : Fin ((cellProfile G.Q).1 + 1)
  rowF : (cellProfile F).2.xi iF = (span G.P : ℤ) + G.x
  colF : (cellProfile F).2.zeta jF = (span G.P : ℤ) + G.b
  rowQ : (cellProfile G.Q).2.xi iQ = G.x
  colQ : (cellProfile G.Q).2.zeta jQ = G.b
  cost_eq : G.cost = ((k : ℕ) : ℤ)
  least : minPositiveRawIndex (cellProfile F).2 = ((k : ℕ) : ℤ)
  below_diagonal : ((k : ℕ) : ℤ) < minDiagonalIndex (cellProfile F).2
  uniqueF : ∀ i j, rawIndex (cellProfile F).2 i j = ((k : ℕ) : ℤ) → i = iF ∧ j = jF
  uniqueQ : ∀ i j, rawIndex (cellProfile G.Q).2 i j = ((k : ℕ) : ℤ) → i = iQ ∧ j = jQ

private theorem mem_upper_profile {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ} :
    x ∈ closedRows D ↔ ∃ i, (cellProfile D).2.xi i = x := by
  rw [(closed_flags_eq_profile hD).1]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

private theorem mem_lower_profile {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ} :
    x ∈ closedCols D ↔ ∃ i, (cellProfile D).2.zeta i = x := by
  rw [(closed_flags_eq_profile hD).2]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

private theorem shifted_flag {S : Finset ℤ} {a x : ℤ} (h : x ∈ S) :
    a + x ∈ shiftFlags a S :=
  Finset.mem_image.mpr ⟨x, h, add_comm _ _⟩

/-- A unique strict least raw of the original determines the actual active occurrence.
Because every active flag is still present in the original, a second active occurrence would
be a second original occurrence of exactly the same raw. -/
theorem StrictSingletonSite.of_unique_least {F : Diagram} (G : SingletonGeometry F) (k : ℕ+)
    (hcost : G.cost = ((k : ℕ) : ℤ))
    (hleast : minPositiveRawIndex (cellProfile F).2 = ((k : ℕ) : ℤ))
    (hstrict : ((k : ℕ) : ℤ) < minDiagonalIndex (cellProfile F).2)
    (huniq : ∀ i j i' j', rawIndex (cellProfile F).2 i j = ((k : ℕ) : ℤ) →
      rawIndex (cellProfile F).2 i' j' = ((k : ℕ) : ℤ) → i = i' ∧ j = j') :
    Nonempty (StrictSingletonSite G k) := by
  have row_land {x : ℤ} (hx : x ∈ closedRows G.Q) :
      (span G.P : ℤ) + x ∈ closedRows F := by
    rw [G.rowsF]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (shifted_flag hx))
  have col_land {x : ℤ} (hx : x ∈ closedCols G.Q) :
      (span G.P : ℤ) + x ∈ closedCols F := by
    rw [G.colsF]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (shifted_flag hx))
  obtain ⟨i, hi⟩ := (mem_upper_profile G.connectedF).mp (row_land G.row_mem)
  obtain ⟨j, hj⟩ := (mem_lower_profile G.connectedF).mp (col_land G.col_mem)
  obtain ⟨a, ha⟩ := (mem_upper_profile G.connectedQ).mp G.row_mem
  obtain ⟨b, hb⟩ := (mem_lower_profile G.connectedQ).mp G.col_mem
  have hf : rawIndex (cellProfile F).2 i j = ((k : ℕ) : ℤ) := by
    rw [rawIndex, hi, hj, ← hcost]
    unfold SingletonGeometry.cost
    ring
  refine ⟨⟨i, j, a, b, hi, hj, ha, hb, hcost, hleast, hstrict,
    fun i' j' hh => huniq i' j' i j hh hf, ?_⟩⟩
  intro a' b' hab
  obtain ⟨i', hi'⟩ := (mem_upper_profile G.connectedF).mp
    (row_land ((mem_upper_profile G.connectedQ).mpr ⟨a', rfl⟩))
  obtain ⟨j', hj'⟩ := (mem_lower_profile G.connectedF).mp
    (col_land ((mem_lower_profile G.connectedQ).mpr ⟨b', rfl⟩))
  have hf' : rawIndex (cellProfile F).2 i' j' = ((k : ℕ) : ℤ) := by
    rw [rawIndex, hi', hj', ← hab]
    unfold rawIndex
    ring
  obtain ⟨rfl, rfl⟩ := huniq i' j' i j hf' hf
  exact ⟨(cellProfile G.Q).2.xi_strictAnti.injective (by omega),
    (cellProfile G.Q).2.zeta_strictAnti.injective (by omega)⟩

private theorem erase_image_of_succAbove {n : ℕ} (f : Fin (n + 1) → ℤ)
    (hf : Function.Injective f) (i : Fin (n + 1)) :
    (Finset.univ.image f).erase (f i) = Finset.univ.image (f ∘ i.succAbove) := by
  ext a
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨hne, j, rfl⟩
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (fun e => hne (congrArg f e))
    exact ⟨l, congrArg f hl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne i j (hf h), i.succAbove j, rfl⟩

/-- The original minor at the selected site is the actual connected deletion child. Strict
sorting recovers both ordered lists from their erasures, so no reindexing sign is inserted. -/
theorem StrictSingletonSite.child_minor {F : Diagram} {G : SingletonGeometry F} {k : ℕ+}
    (S : StrictSingletonSite G k) :
    ((fullBoard (cellProfile F).2).submatrix S.iF.succAbove S.jF.succAbove).det =
      cellSchur G.C := by
  classical
  let P := (cellProfile F).2
  let Q := (cellProfile G.C).2
  have hX := G.rowsC
  have hY := G.colsC
  obtain ⟨hx, hy⟩ := closed_flags_eq_profile G.connectedF
  obtain ⟨hxC, hyC⟩ := closed_flags_eq_profile G.connectedC
  rw [hxC, hx, ← S.rowF, erase_image_of_succAbove _ P.xi_strictAnti.injective] at hX
  rw [hyC, hy, ← S.colF, erase_image_of_succAbove _ P.zeta_strictAnti.injective] at hY
  have hr : StrictAnti (P.xi ∘ S.iF.succAbove) :=
    P.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove S.iF)
  have hc : StrictAnti (P.zeta ∘ S.jF.succAbove) :=
    P.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove S.jF)
  have hn : (cellProfile G.C).1 + 1 = (cellProfile F).1 := by
    have h := congrArg Finset.card hX
    rw [Finset.card_image_of_injective _ Q.xi_strictAnti.injective,
      Finset.card_image_of_injective _ hr.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at h
    exact h
  let e := finCongr hn
  have he : StrictMono e := by
    intro i j h
    change (e i).val < (e j).val
    exact h
  have er : Q.xi = (P.xi ∘ S.iF.succAbove) ∘ e := by
    apply SkewJacobiNegative.BetaEndpointCounts.strictAnti_eq_of_image _ _ Q.xi_strictAnti
      (hr.comp_strictMono he)
    rw [← Finset.image_image, Finset.image_univ_equiv]
    exact hX
  have ec : Q.zeta = (P.zeta ∘ S.jF.succAbove) ∘ e := by
    apply SkewJacobiNegative.BetaEndpointCounts.strictAnti_eq_of_image _ _ Q.zeta_strictAnti
      (hc.comp_strictMono he)
    rw [← Finset.image_image, Finset.image_univ_equiv]
    exact hY
  rw [cellSchur_of_isConnectedSkew G.connectedC]
  change _ = (fullBoard Q).det
  let M := (fullBoard P).submatrix S.iF.succAbove S.jF.succAbove
  have hM : fullBoard Q = M.submatrix e e := by
    apply Matrix.ext
    intro i j
    change hh (Q.xi i - Q.zeta j) = hh (P.xi (S.iF.succAbove (e i)) - P.zeta (S.jF.succAbove (e j)))
    rw [congrFun er i, congrFun ec j]
    rfl
  rw [hM, Matrix.det_submatrix_equiv_self e]

private theorem weak_minor_from_flags {F : Diagram} (G : SingletonGeometry F)
    {n : ℕ} (P : Profile n) (i j : Fin (n + 1))
    (hr : Finset.univ.image (P.xi ∘ i.succAbove) = (closedRows G.Q).erase G.x)
    (hc : Finset.univ.image (P.zeta ∘ j.succAbove) = (closedCols G.Q).erase G.b) :
    IsSkew G.weakPivot ∧
      ((fullBoard P).submatrix i.succAbove j.succAbove).det = cellSchur G.weakPivot := by
  cases n with
  | zero =>
    have h₁ : (closedRows G.Q).erase G.x = ∅ := by rw [← hr, Finset.univ_eq_empty]; simp
    have h₂ : (closedCols G.Q).erase G.b = ∅ := by rw [← hc, Finset.univ_eq_empty]; simp
    rw [G.weak_pivot_empty h₁ h₂, Matrix.det_isEmpty, cellSchur_empty]
    exact ⟨by simp [IsSkew], rfl⟩
  | succ n =>
    let X := P.xi ∘ i.succAbove
    let Y := P.zeta ∘ j.succAbove
    have hX : StrictAnti X := P.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove i)
    have hY : StrictAnti Y := P.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove j)
    have hz (a : Fin (n + 1)) : 0 ≤ Y a := P.zeta_nonneg _
    have hle (a : Fin (n + 1)) : Y a ≤ X a := by
      have hlo (d : Fin (n + 2)) : a.castSucc ≤ d.succAbove a := by
        rcases lt_or_ge a.castSucc d with h | h
        · rw [Fin.succAbove_of_castSucc_lt _ _ h]
        · rw [Fin.succAbove_of_le_castSucc _ _ h]
          exact Fin.castSucc_lt_succ.le
      have hhi (d : Fin (n + 2)) : d.succAbove a ≤ a.succ := by
        rcases lt_or_ge a.castSucc d with h | h
        · rw [Fin.succAbove_of_castSucc_lt _ _ h]
          exact Fin.castSucc_lt_succ.le
        · rw [Fin.succAbove_of_le_castSucc _ _ h]
      have h := P.xi_succ_sub_zeta_castSucc a
      have hg : (0 : ℤ) ≤ P.g a := by positivity
      exact (P.zeta_strictAnti.antitone (hlo j)).trans
        ((show P.zeta a.castSucc ≤ P.xi a.succ by omega).trans
          (P.xi_strictAnti.antitone (hhi i)))
    have hp := G.weak_pivot_eq_beta_cells hX hY hr hc
    have hs : IsSkew (CornerGluing.betaCells X Y) := by
      rw [CornerGluing.betaCells_eq_skewDiagram hX hY hz]
      exact CornerGluing.isSkew_skewDiagram _ _
    constructor
    · rw [hp]
      exact isSkew_translate _ hs
    · rw [hp, cellSchur_translate, SkewRibbonPeriod.cellSchur_eq_corner_skew hs]
      exact CornerGluing.betaDet_eq_cellSchur hX hY hz hle

/-- The complete padded active minor is an actual weak Schur product, not a connected FULL. -/
theorem StrictSingletonSite.weak_minor {F : Diagram} {G : SingletonGeometry F} {k : ℕ+}
    (S : StrictSingletonSite G k) :
    IsSkew G.weakPivot ∧
      ((fullBoard (cellProfile G.Q).2).submatrix S.iQ.succAbove S.jQ.succAbove).det =
        cellSchur G.weakPivot := by
  let P := (cellProfile G.Q).2
  obtain ⟨hx, hy⟩ := closed_flags_eq_profile G.connectedQ
  apply weak_minor_from_flags G P S.iQ S.jQ
  · rw [hx, ← S.rowQ, erase_image_of_succAbove _ P.xi_strictAnti.injective]
  · rw [hy, ← S.colQ, erase_image_of_succAbove _ P.zeta_strictAnti.injective]

private theorem signed_observations {F : Diagram} {G : SingletonGeometry F} {k : ℕ+}
    (S : StrictSingletonSite G k) :
    Associated (pderiv k (cellSchur F)) (cellSchur G.C) ∧
      Associated (pderiv k (cellSchur G.Q)) (cellSchur G.weakPivot) := by
  have hF : rawIndex (cellProfile F).2 S.iF S.jF = ((k : ℕ) : ℤ) := by
    unfold rawIndex
    rw [S.rowF, S.colF, ← S.cost_eq]
    unfold SingletonGeometry.cost
    ring
  have hQ : rawIndex (cellProfile G.Q).2 S.iQ S.jQ = ((k : ℕ) : ℤ) := by
    simpa only [rawIndex, S.rowQ, S.colQ, SingletonGeometry.cost] using S.cost_eq
  rw [cellSchur_of_isConnectedSkew G.connectedF, cellSchur_of_isConnectedSkew G.connectedQ,
    derivative_of_unique_site _ _ _ _ hF S.uniqueF, derivative_of_unique_site _ _ _ _ hQ S.uniqueQ,
    S.child_minor, S.weak_minor.2]
  exact ⟨associated_unit_mul_left _ _ (isUnit_neg_one.pow _),
    associated_unit_mul_left _ _ (isUnit_neg_one.pow _)⟩

private theorem profile_span_eq {D : Diagram} (hD : IsConnectedSkew D) :
    (cellProfile D).2.xi 0 = (span D : ℤ) := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  conv_rhs => rw [hv, span_translate]
  exact (Profile.span_cells _).symm

private theorem proper_whole_omits_raw {D : Diagram} (k : ℕ+)
    (h : ∀ i j : Fin (cellProfile D).1,
      (cellProfile D).2.xi i.succ - (cellProfile D).2.zeta j.castSucc ≠ ((k : ℕ) : ℤ)) :
    k ∉ (singletonProperWhole D).vars := by
  unfold singletonProperWhole betaDet
  apply SkewJacobiNegative.not_mem_vars_det
  intro i j
  have hb : hh ((cellProfile D).2.xi i.succ - (cellProfile D).2.zeta j.castSucc) =
      SkewJacobiNegative.complete ((cellProfile D).2.xi i.succ - (cellProfile D).2.zeta j.castSucc) :=
    (SkewJacobiNegative.complete_eq_hh _).symm
  change k ∉ (hh ((cellProfile D).2.xi i.succ - (cellProfile D).2.zeta j.castSucc)).vars
  rw [hb, SkewJacobiNegative.mem_vars_complete_iff]
  exact Ne.symm (h i j)

private theorem StrictSingletonSite.exterior_omits_raw {F : Diagram} {G : SingletonGeometry F}
    {k : ℕ+} (S : StrictSingletonSite G k) :
    k ∉ (singletonProperWhole G.P).vars ∧ k ∉ (singletonProperWhole G.T).vars := by
  have nope {a b : ℤ} (ha : a ∈ closedRows F) (hb : b ∈ closedCols F)
      (hne : a ≠ (span G.P : ℤ) + G.x) : a - b ≠ ((k : ℕ) : ℤ) := by
    intro h
    obtain ⟨i, hi⟩ := (mem_upper_profile G.connectedF).mp ha
    obtain ⟨j, hj⟩ := (mem_lower_profile G.connectedF).mp hb
    have hs : rawIndex (cellProfile F).2 i j = ((k : ℕ) : ℤ) := by
      rw [rawIndex, hi, hj, h]
    exact hne (hi.symm.trans ((congrArg (cellProfile F).2.xi (S.uniqueF i j hs).1).trans S.rowF))
  obtain ⟨hxInt, hxw⟩ := Finset.mem_filter.mp G.row_mem
  obtain ⟨hxge, hxq⟩ := Finset.mem_Icc.mp hxInt
  have hx0 : 0 < G.x := by
    by_contra! h
    have he : G.x = 0 := by omega
    rw [he, Xw_zero] at hxw
    omega
  refine ⟨proper_whole_omits_raw k ?_, proper_whole_omits_raw k ?_⟩
  · intro i j
    let a := (cellProfile G.P).2.xi i.succ
    let b := (cellProfile G.P).2.zeta j.castSucc
    have ha : a < (span G.P : ℤ) := by
      dsimp only [a]
      rw [← profile_span_eq G.connectedP]
      exact (cellProfile G.P).2.xi_strictAnti (Fin.succ_pos i)
    have hA : a ∈ closedRows F := by
      rw [G.rowsF]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨ha.ne, (mem_upper_profile G.connectedP).mpr ⟨i.succ, rfl⟩⟩))
    have hB : b ∈ closedCols F := by
      rw [G.colsF]
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        ((mem_lower_profile G.connectedP).mpr ⟨j.castSucc, rfl⟩))
    exact nope hA hB (by omega)
  · intro i j
    let a := (cellProfile G.T).2.xi i.succ
    let b := (cellProfile G.T).2.zeta j.castSucc
    let z : ℤ := (span G.P : ℤ) + span G.Q
    have ha : 0 < a := (cellProfile G.T).2.xi_pos i.succ
    have hb : 0 < b := by
      dsimp only [b]
      rw [← (cellProfile G.T).2.zeta_last]
      exact (cellProfile G.T).2.zeta_strictAnti (Fin.castSucc_lt_last j)
    have hA : z + a ∈ closedRows F := by
      rw [G.rowsF]
      exact Finset.mem_union_right _ (shifted_flag ((mem_upper_profile G.connectedT).mpr ⟨i.succ, rfl⟩))
    have hB : z + b ∈ closedCols F := by
      rw [G.colsF]
      exact Finset.mem_union_right _ (shifted_flag (Finset.mem_erase.mpr
        ⟨hb.ne', (mem_lower_profile G.connectedT).mpr ⟨j.castSucc, rfl⟩⟩))
    have h := nope hA hB (by dsimp only [z]; omega)
    intro e
    apply h
    change a - b = _ at e
    omega

private noncomputable def properBoard (D : Diagram) :
    Matrix (Fin (cellProfile D).1) (Fin (cellProfile D).1) Lambda :=
  (fullBoard (cellProfile D).2).submatrix Fin.succ Fin.castSucc

private theorem det_properBoard (D : Diagram) : (properBoard D).det = singletonProperWhole D := by
  rfl

private theorem det_connectedBoard {D : Diagram} (hD : IsConnectedSkew D) :
    (fullBoard (cellProfile D).2).det = cellSchur D := by
  rw [cellSchur_of_isConnectedSkew hD]
  rfl

/-- An entrywise placement into two consecutive upper-triangular Hall blocks. The two
embeddings need not agree: a received frame sign is checked against their actual permutation. -/
structure OrderedHallSplit {n a b : ℕ} (u : Lambdaˣ) (M : Matrix (Fin n) (Fin n) Lambda)
    (A : Matrix (Fin a) (Fin a) Lambda) (B : Matrix (Fin b) (Fin b) Lambda) where
  rows : (Fin a ⊕ Fin b) ≃ Fin n
  cols : (Fin a ⊕ Fin b) ≃ Fin n
  cross : Matrix (Fin a) (Fin b) Lambda
  placement : M.submatrix rows cols = Matrix.fromBlocks A cross 0 B
  sign : ((Equiv.Perm.sign (rows.symm.trans cols) : ℤˣ) : Lambda) = (↑u⁻¹ : Lambda)

/-- Build a Hall split from the positioned beta arrays. Each of the two diagonal blocks
uses one common shift for its rows and columns, and all cross-block negative entries are
literal `h_k = 0` entries of the original board. -/
noncomputable def OrderedHallSplit.of_beta_arrays {n a b : ℕ} (u : Lambdaˣ)
    (r c : Fin n → ℤ) (r₁ c₁ : Fin a → ℤ) (r₂ c₂ : Fin b → ℤ)
    (e f : (Fin a ⊕ Fin b) ≃ Fin n) (v₁ v₂ : ℤ)
    (hr₁ : ∀ i, r (e (.inl i)) = r₁ i + v₁) (hc₁ : ∀ i, c (f (.inl i)) = c₁ i + v₁)
    (hr₂ : ∀ i, r (e (.inr i)) = r₂ i + v₂) (hc₂ : ∀ i, c (f (.inr i)) = c₂ i + v₂)
    (hsep : ∀ (i : Fin b) (j : Fin a), r₂ i + v₂ < c₁ j + v₁)
    (hs : ((Equiv.Perm.sign (e.symm.trans f) : ℤˣ) : Lambda) = (↑u⁻¹ : Lambda)) :
    OrderedHallSplit u (Matrix.of fun i j => hh (r i - c j))
      (Matrix.of fun i j => hh (r₁ i - c₁ j)) (Matrix.of fun i j => hh (r₂ i - c₂ j)) where
  rows := e
  cols := f
  cross := Matrix.of fun i j => hh (r (e (.inl i)) - c (f (.inr j)))
  placement := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · change hh (r (e (.inl i)) - c (f (.inl j))) = hh (r₁ i - c₁ j)
      rw [hr₁, hc₁]
      congr 1
      ring
    · rfl
    · change hh (r (e (.inr i)) - c (f (.inl j))) = 0
      rw [hr₂, hc₁]
      exact hh_of_neg (sub_neg.mpr (hsep i j))
    · change hh (r (e (.inr i)) - c (f (.inr j))) = hh (r₂ i - c₂ j)
      rw [hr₂, hc₂]
      congr 1
      ring
  sign := hs

private noncomputable def equiv_of_flag_images {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℤ) (g : κ → ℤ) (hf : Function.Injective f) (hg : Function.Injective g)
    (he : Finset.univ.image f = Finset.univ.image g) : { e : κ ≃ ι // ∀ i, f (e i) = g i } := by
  classical
  have hx (i : κ) : ∃ j, f j = g i := by
    have hi : g i ∈ Finset.univ.image f := by rw [he]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    exact ⟨j, hj⟩
  let u := fun i => (hx i).choose
  have hu (i : κ) : f (u i) = g i := (hx i).choose_spec
  have hbij : Function.Bijective u := by
    constructor
    · intro i j hij
      apply hg
      rw [← hu i, ← hu j, hij]
    · intro j
      have hj : f j ∈ Finset.univ.image g := by
        rw [← he]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      exact ⟨i, hf ((hu i).trans hi)⟩
  exact ⟨Equiv.ofBijective u hbij, hu⟩

private theorem image_sum_flags {a b : ℕ} (r : Fin a → ℤ) (s : Fin b → ℤ) :
    Finset.univ.image (Sum.elim r s) = Finset.univ.image r ∪ Finset.univ.image s := by
  ext z
  simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i | i, h⟩
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨i, h⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact ⟨.inl i, h⟩
    · exact ⟨.inr i, h⟩

private theorem injective_sum_flags {a b : ℕ} {r : Fin a → ℤ} {s : Fin b → ℤ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (hsep : ∀ i j, s j < r i) : Function.Injective (Sum.elim r s) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hr h)
  · exact (ne_of_gt (hsep i j) h).elim
  · exact (ne_of_lt (hsep j i) h).elim
  · exact congrArg Sum.inr (hs h)

private theorem sorted_flag_append {a b : ℕ} {r : Fin a → ℤ} {s : Fin b → ℤ}
    (hr : StrictAnti r) (hs : StrictAnti s) (hsep : ∀ i j, s j < r i) :
    StrictAnti (Sum.elim r s ∘ (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)).symm) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h
  · simpa only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl] using
      hr (show i < j from h)
  · simpa only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr] using hsep i j
  · have hj := j.isLt
    change a + i.val < j.val at h
    omega
  · have h' : i < j := by
      change a + i.val < a + j.val at h
      change i.val < j.val
      omega
    simpa only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr] using hs h'

private theorem same_ordered_placement {n a b : ℕ} (e f : (Fin a ⊕ Fin b) ≃ Fin n)
    (hE : StrictMono (e ∘ (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)).symm))
    (hF : StrictMono (f ∘ (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)).symm)) : e = f := by
  let d : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  have hn : (Finset.univ : Finset (Fin n)).card = a + b := by
    simpa using Fintype.card_congr (e.symm.trans d)
  have eE := Finset.orderEmbOfFin_unique hn (fun _ => Finset.mem_univ _) hE
  have eF := Finset.orderEmbOfFin_unique hn (fun _ => Finset.mem_univ _) hF
  apply Equiv.ext
  intro i
  have he := congrFun (eE.trans eF.symm) (d i)
  simpa only [Function.comp_apply, d, Equiv.symm_apply_apply] using he

/-- Recover the actual two Hall embeddings from the physical flag partitions. There is
no matrix-placement equality to supply: the two bijections are selected by the actual
integer labels, and the mixed lower-left entries vanish by native separation. -/
noncomputable def OrderedHallSplit.of_beta_sets {n a b : ℕ}
    (r c : Fin n → ℤ) (r₁ c₁ : Fin a → ℤ) (r₂ c₂ : Fin b → ℤ) (v₁ v₂ : ℤ)
    (hr : StrictAnti r) (hc : StrictAnti c)
    (hr₁ : StrictAnti r₁) (hc₁ : StrictAnti c₁)
    (hr₂ : StrictAnti r₂) (hc₂ : StrictAnti c₂)
    (hrows : Finset.univ.image r = Finset.univ.image (fun i => r₁ i + v₁) ∪
      Finset.univ.image (fun i => r₂ i + v₂))
    (hcols : Finset.univ.image c = Finset.univ.image (fun i => c₁ i + v₁) ∪
      Finset.univ.image (fun i => c₂ i + v₂))
    (hrowSep : ∀ i j, r₂ j + v₂ < r₁ i + v₁)
    (hcolSep : ∀ i j, c₂ j + v₂ < c₁ i + v₁)
    (hsep : ∀ (i : Fin b) (j : Fin a), r₂ i + v₂ < c₁ j + v₁) :
    OrderedHallSplit 1 (Matrix.of fun i j => hh (r i - c j))
      (Matrix.of fun i j => hh (r₁ i - c₁ j)) (Matrix.of fun i j => hh (r₂ i - c₂ j)) := by
  let R : Fin a ⊕ Fin b → ℤ := Sum.elim (fun i => r₁ i + v₁) (fun i => r₂ i + v₂)
  let C : Fin a ⊕ Fin b → ℤ := Sum.elim (fun i => c₁ i + v₁) (fun i => c₂ i + v₂)
  have hR : Function.Injective R := injective_sum_flags
    ((add_left_injective v₁).comp hr₁.injective) ((add_left_injective v₂).comp hr₂.injective) hrowSep
  have hC : Function.Injective C := injective_sum_flags
    ((add_left_injective v₁).comp hc₁.injective) ((add_left_injective v₂).comp hc₂.injective) hcolSep
  let e := equiv_of_flag_images r R hr.injective hR (hrows.trans (image_sum_flags _ _).symm)
  let f := equiv_of_flag_images c C hc.injective hC (hcols.trans (image_sum_flags _ _).symm)
  let d : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  have er : StrictMono (e.1 ∘ d.symm) := by
    have hs : StrictAnti (R ∘ d.symm) := sorted_flag_append
      (fun _ _ h => add_lt_add_left (hr₁ h) _) (fun _ _ h => add_lt_add_left (hr₂ h) _) hrowSep
    intro i j h
    apply (hr.lt_iff_gt).mp
    change r (e.1 (d.symm j)) < r (e.1 (d.symm i))
    rw [e.2, e.2]
    exact hs h
  have ec : StrictMono (f.1 ∘ d.symm) := by
    have hs : StrictAnti (C ∘ d.symm) := sorted_flag_append
      (fun _ _ h => add_lt_add_left (hc₁ h) _) (fun _ _ h => add_lt_add_left (hc₂ h) _) hcolSep
    intro i j h
    apply (hc.lt_iff_gt).mp
    change c (f.1 (d.symm j)) < c (f.1 (d.symm i))
    rw [f.2, f.2]
    exact hs h
  have h := same_ordered_placement e.1 f.1 er ec
  refine OrderedHallSplit.of_beta_arrays 1 r c r₁ c₁ r₂ c₂ e.1 f.1 v₁ v₂
    (fun i => e.2 (.inl i)) (fun j => f.2 (.inl j))
    (fun i => e.2 (.inr i)) (fun j => f.2 (.inr j)) hsep ?_
  rw [h]
  simp

private theorem proper_supports {D : Diagram} (hD : IsConnectedSkew D) :
    Finset.univ.image (fun i : Fin (cellProfile D).1 => (cellProfile D).2.xi i.succ) =
      (closedRows D).erase (span D : ℤ) ∧
    Finset.univ.image (fun j : Fin (cellProfile D).1 => (cellProfile D).2.zeta j.castSucc) =
      (closedCols D).erase 0 := by
  let P := (cellProfile D).2
  obtain ⟨hx, hy⟩ := closed_flags_eq_profile hD
  constructor
  · rw [hx, ← profile_span_eq hD]
    simpa only [P, Function.comp_def, Fin.zero_succAbove] using
      (erase_image_of_succAbove P.xi P.xi_strictAnti.injective 0).symm
  · rw [hy, ← P.zeta_last]
    simpa only [P, Function.comp_def, Fin.succAbove_last] using
      (erase_image_of_succAbove P.zeta P.zeta_strictAnti.injective
        (Fin.last (cellProfile D).1)).symm

private theorem image_shift_flags {n : ℕ} (f : Fin n → ℤ) (a : ℤ) :
    Finset.univ.image (fun i => f i + a) = shiftFlags a (Finset.univ.image f) := by
  rw [shiftFlags, Finset.image_image]
  rfl

private theorem row_beta_le_span {D : Diagram} (hD : IsConnectedSkew D)
    (i : Fin ((cellProfile D).1 + 1)) : (cellProfile D).2.xi i ≤ (span D : ℤ) := by
  rw [← profile_span_eq hD]
  exact (cellProfile D).2.xi_strictAnti.antitone (Fin.zero_le i)

private theorem col_beta_lt_span {D : Diagram} (hD : IsConnectedSkew D)
    (i : Fin ((cellProfile D).1 + 1)) : (cellProfile D).2.zeta i < (span D : ℤ) := by
  have h := (cellProfile D).2.xi_sub_zeta i
  have hr := (cellProfile D).2.r_pos i
  have hs := row_beta_le_span hD i
  omega

private theorem proper_col_beta_pos (D : Diagram) (i : Fin (cellProfile D).1) :
    0 < (cellProfile D).2.zeta i.castSucc := by
  rw [← (cellProfile D).2.zeta_last]
  exact (cellProfile D).2.zeta_strictAnti (Fin.castSucc_lt_last i)

/-- Place the true-row/selected-column minor from the original physical flag lists. After
translation of the exterior betas, it is exactly the right exterior proper board followed
by the actual left coface. -/
noncomputable def StrictSingletonSite.left_hall_from_flags {F : Diagram} {G : SingletonGeometry F}
    {k : ℕ+} (S : StrictSingletonSite G k) :
    OrderedHallSplit 1
      ((fullBoard (cellProfile F).2).submatrix Fin.succ S.jF.succAbove)
      (properBoard G.T) (fullBoard (cellProfile G.L).2) := by
  let PF := (cellProfile F).2
  let PT := (cellProfile G.T).2
  let PL := (cellProfile G.L).2
  let z : ℤ := (span G.P : ℤ) + span G.Q
  obtain ⟨_, _, hX, hY, _, _, _, _⟩ := G.hall_flag_partitions
  obtain ⟨hTr, hTc⟩ := proper_supports G.connectedT
  obtain ⟨hLr, hLc⟩ := closed_flags_eq_profile G.connectedL
  have hYr : Finset.univ.image (PF.zeta ∘ S.jF.succAbove) =
      (closedCols F).erase ((span G.P : ℤ) + G.b) := by
    rw [(closed_flags_eq_profile G.connectedF).2, ← S.colF, erase_image_of_succAbove _
      PF.zeta_strictAnti.injective]
  refine OrderedHallSplit.of_beta_sets
    (fun i => PF.xi i.succ) (PF.zeta ∘ S.jF.succAbove)
    (fun i => PT.xi i.succ) (fun j => PT.zeta j.castSucc) PL.xi PL.zeta z 0
    (PF.xi_strictAnti.comp_strictMono Fin.strictMono_succ)
    (PF.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove S.jF))
    (PT.xi_strictAnti.comp_strictMono Fin.strictMono_succ)
    (PT.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc)
    PL.xi_strictAnti PL.zeta_strictAnti ?_ ?_ ?_ ?_ ?_
  · rw [(proper_supports G.connectedF).1, image_shift_flags, hTr, hX]
    simp only [add_zero, PL, ← hLr, z, Finset.union_comm]
  · rw [hYr, image_shift_flags, hTc, hY]
    simp only [add_zero, PL, ← hLc, z, Finset.union_comm]
  · intro i j
    have h := row_beta_le_span G.connectedL j
    have e := G.spanL
    have h' := PT.xi_pos i.succ
    dsimp only [PL, PT, z] at *
    omega
  · intro i j
    have h := col_beta_lt_span G.connectedL j
    have e := G.spanL
    have h' := proper_col_beta_pos G.T i
    dsimp only [PL, PT, z]
    omega
  · intro i j
    have h := row_beta_le_span G.connectedL i
    have e := G.spanL
    have h' := proper_col_beta_pos G.T j
    dsimp only [PL, PT, z]
    omega

/-- Place the selected-row/true-column minor from the original physical flag lists. Its
blocks are exactly the positioned right coface and the left exterior proper board. -/
noncomputable def StrictSingletonSite.right_hall_from_flags {F : Diagram} {G : SingletonGeometry F}
    {k : ℕ+} (S : StrictSingletonSite G k) :
    OrderedHallSplit 1
      ((fullBoard (cellProfile F).2).submatrix S.iF.succAbove Fin.castSucc)
      (fullBoard (cellProfile G.R).2) (properBoard G.P) := by
  let PF := (cellProfile F).2
  let PP := (cellProfile G.P).2
  let PR := (cellProfile G.R).2
  obtain ⟨_, _, _, _, hX, hY, _, _⟩ := G.hall_flag_partitions
  obtain ⟨hPr, hPc⟩ := proper_supports G.connectedP
  obtain ⟨hRr, hRc⟩ := closed_flags_eq_profile G.connectedR
  have hXr : Finset.univ.image (PF.xi ∘ S.iF.succAbove) =
      (closedRows F).erase ((span G.P : ℤ) + G.x) := by
    rw [(closed_flags_eq_profile G.connectedF).1, ← S.rowF, erase_image_of_succAbove _
      PF.xi_strictAnti.injective]
  refine OrderedHallSplit.of_beta_sets
    (PF.xi ∘ S.iF.succAbove) (fun j => PF.zeta j.castSucc) PR.xi PR.zeta
    (fun i => PP.xi i.succ) (fun j => PP.zeta j.castSucc) (span G.P : ℤ) 0
    (PF.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove S.iF))
    (PF.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc)
    PR.xi_strictAnti PR.zeta_strictAnti
    (PP.xi_strictAnti.comp_strictMono Fin.strictMono_succ)
    (PP.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc) ?_ ?_ ?_ ?_ ?_
  · rw [hXr, image_shift_flags, hX, ← hRr]
    simp only [add_zero, PP, hPr, Finset.union_comm]
  · rw [(proper_supports G.connectedF).2, image_shift_flags, hY, ← hRc]
    simp only [add_zero, PP, hPc, Finset.union_comm]
  · intro i j
    have h := row_beta_le_span G.connectedP j.succ
    have hi := PR.xi_pos i
    dsimp only [PP, PR] at *
    omega
  · intro i j
    have h := col_beta_lt_span G.connectedP j.castSucc
    have hi := PR.zeta_nonneg i
    dsimp only [PP, PR] at *
    omega
  · intro i j
    have h := PP.xi_strictAnti (Fin.succ_pos i)
    have hp := profile_span_eq G.connectedP
    have hj := PR.zeta_nonneg j
    dsimp only [PP, PR] at *
    omega

/-- An ordered Hall split computes its entire determinant, retaining the cross block and
both diagonal determinants; the lower-left zero block is a physical placement premise. -/
theorem OrderedHallSplit.determinant {n a b : ℕ} {u : Lambdaˣ}
    {M : Matrix (Fin n) (Fin n) Lambda} {A : Matrix (Fin a) (Fin a) Lambda}
    {B : Matrix (Fin b) (Fin b) Lambda} (H : OrderedHallSplit u M A B) :
    M.det = u.val * (A.det * B.det) := by
  let σ := H.rows.symm.trans H.cols
  have hM : M.submatrix H.rows H.cols = (M.submatrix id σ).submatrix H.rows H.rows := by
    apply Matrix.ext
    intro i j
    simp [Matrix.submatrix, σ]
  have h := congrArg Matrix.det H.placement
  rw [hM, Matrix.det_submatrix_equiv_self H.rows, Matrix.det_permute',
    Matrix.det_fromBlocks_zero₂₁, H.sign] at h
  calc
    M.det = u.val * ((↑u⁻¹ : Lambda) * M.det) := by simp [← mul_assoc]
    _ = _ := by rw [h]

/-- Three ordered Hall blocks are placed by two consecutive cuts. The rear principal
matrix keeps its order in the second cut, so that cut spends no additional sign. -/
structure OrderedHallTriple {n a b c : ℕ} (u : Lambdaˣ)
    (M : Matrix (Fin n) (Fin n) Lambda) (A : Matrix (Fin a) (Fin a) Lambda)
    (B : Matrix (Fin b) (Fin b) Lambda) (C : Matrix (Fin c) (Fin c) Lambda) where
  rear : Matrix (Fin (b + c)) (Fin (b + c)) Lambda
  first : OrderedHallSplit u M A rear
  last : OrderedHallSplit 1 rear B C

private def appendFlags {a b : ℕ} (r : Fin a → ℤ) (s : Fin b → ℤ) : Fin (a + b) → ℤ :=
  Sum.elim r s ∘ finSumFinEquiv.symm

private theorem image_append_flags {a b : ℕ} (r : Fin a → ℤ) (s : Fin b → ℤ) :
    Finset.univ.image (appendFlags r s) = Finset.univ.image r ∪ Finset.univ.image s := by
  rw [appendFlags, ← Finset.image_image, Finset.image_univ_equiv, image_sum_flags]

private theorem append_flags_property {a b : ℕ} {r : Fin a → ℤ} {s : Fin b → ℤ}
    {P : ℤ → Prop} (hr : ∀ i, P (r i)) (hs : ∀ j, P (s j)) (i : Fin (a + b)) :
    P (appendFlags r s i) := by
  rcases h : (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)).symm i with i' | j'
  · simpa only [appendFlags, Function.comp_apply, h, Sum.elim_inl] using hr i'
  · simpa only [appendFlags, Function.comp_apply, h, Sum.elim_inr] using hs j'

/-- Three exact beta supports in descending order determine both consecutive Hall cuts,
including the block with weak or empty rows. -/
noncomputable def OrderedHallTriple.of_beta_sets {n a b c : ℕ}
    (R C : Fin n → ℤ) (r₁ c₁ : Fin a → ℤ) (r₂ c₂ : Fin b → ℤ) (r₃ c₃ : Fin c → ℤ)
    (v₁ v₂ v₃ : ℤ) (hR : StrictAnti R) (hC : StrictAnti C)
    (hr₁ : StrictAnti r₁) (hc₁ : StrictAnti c₁) (hr₂ : StrictAnti r₂) (hc₂ : StrictAnti c₂)
    (hr₃ : StrictAnti r₃) (hc₃ : StrictAnti c₃)
    (hrs : Finset.univ.image R = Finset.univ.image (fun i => r₁ i + v₁) ∪
      (Finset.univ.image (fun i => r₂ i + v₂) ∪ Finset.univ.image (fun i => r₃ i + v₃)))
    (hcs : Finset.univ.image C = Finset.univ.image (fun i => c₁ i + v₁) ∪
      (Finset.univ.image (fun i => c₂ i + v₂) ∪ Finset.univ.image (fun i => c₃ i + v₃)))
    (h12 : ∀ i j, r₂ j + v₂ < r₁ i + v₁ ∧ c₂ j + v₂ < c₁ i + v₁ ∧ r₂ j + v₂ < c₁ i + v₁)
    (h13 : ∀ i j, r₃ j + v₃ < r₁ i + v₁ ∧ c₃ j + v₃ < c₁ i + v₁ ∧ r₃ j + v₃ < c₁ i + v₁)
    (h23 : ∀ i j, r₃ j + v₃ < r₂ i + v₂ ∧ c₃ j + v₃ < c₂ i + v₂ ∧ r₃ j + v₃ < c₂ i + v₂) :
    OrderedHallTriple 1 (Matrix.of fun i j => hh (R i - C j))
      (Matrix.of fun i j => hh (r₁ i - c₁ j)) (Matrix.of fun i j => hh (r₂ i - c₂ j))
      (Matrix.of fun i j => hh (r₃ i - c₃ j)) := by
  let r := appendFlags (fun i => r₂ i + v₂) (fun i => r₃ i + v₃)
  let cx := appendFlags (fun i => c₂ i + v₂) (fun i => c₃ i + v₃)
  have hr : StrictAnti r := sorted_flag_append (fun _ _ h => add_lt_add_left (hr₂ h) _)
    (fun _ _ h => add_lt_add_left (hr₃ h) _) (fun i j => (h23 i j).1)
  have hc : StrictAnti cx := sorted_flag_append (fun _ _ h => add_lt_add_left (hc₂ h) _)
    (fun _ _ h => add_lt_add_left (hc₃ h) _) (fun i j => (h23 i j).2.1)
  have hri := image_append_flags (fun i => r₂ i + v₂) (fun i => r₃ i + v₃)
  have hci := image_append_flags (fun i => c₂ i + v₂) (fun i => c₃ i + v₃)
  refine ⟨Matrix.of (fun i j => hh (r i - cx j)), ?_, ?_⟩
  · refine OrderedHallSplit.of_beta_sets R C r₁ c₁ r cx v₁ 0 hR hC hr₁ hc₁ hr hc ?_ ?_ ?_ ?_ ?_
    · rw [hrs]
      have e : (fun i : Fin (b + c) => r i + 0) = r := by funext i; exact add_zero _
      rw [e]
      change _ = _ ∪ Finset.univ.image
        (appendFlags (fun i => r₂ i + v₂) (fun i => r₃ i + v₃))
      rw [image_append_flags]
    · rw [hcs]
      have e : (fun i : Fin (b + c) => cx i + 0) = cx := by funext i; exact add_zero _
      rw [e]
      change _ = _ ∪ Finset.univ.image
        (appendFlags (fun i => c₂ i + v₂) (fun i => c₃ i + v₃))
      rw [image_append_flags]
    · intro i j
      simpa only [add_zero] using append_flags_property (P := (· < r₁ i + v₁))
        (fun l => (h12 i l).1) (fun l => (h13 i l).1) j
    · intro i j
      simpa only [add_zero] using append_flags_property (P := (· < c₁ i + v₁))
        (fun l => (h12 i l).2.1) (fun l => (h13 i l).2.1) j
    · intro i j
      simpa only [add_zero] using append_flags_property (P := (· < c₁ j + v₁))
        (fun l => (h12 j l).2.2) (fun l => (h13 j l).2.2) i
  · exact OrderedHallSplit.of_beta_sets r cx r₂ c₂ r₃ c₃ v₂ v₃ hr hc hr₂ hc₂ hr₃ hc₃ hri hci
      (fun i j => (h23 i j).1) (fun i j => (h23 i j).2.1) (fun i j => (h23 j i).2.2)

private noncomputable def three_hall_of_native_center {F : Diagram} (G : SingletonGeometry F)
    {n a : ℕ} (R C : Fin n → ℤ) (U V : Fin a → ℤ)
    (hR : StrictAnti R) (hC : StrictAnti C) (hU : StrictAnti U) (hV : StrictAnti V)
    (hUr : ∀ i, 0 < U i ∧ U i ≤ (span G.Q : ℤ))
    (hVc : ∀ i, 0 ≤ V i ∧ V i < (span G.Q : ℤ))
    (hX : Finset.univ.image R = (((closedRows G.P).erase (span G.P : ℤ)) ∪
      shiftFlags (span G.P : ℤ) (Finset.univ.image U)) ∪
        shiftFlags ((span G.P : ℤ) + span G.Q) ((closedRows G.T).erase (span G.T : ℤ)))
    (hY : Finset.univ.image C = (((closedCols G.P).erase 0) ∪
      shiftFlags (span G.P : ℤ) (Finset.univ.image V)) ∪
        shiftFlags ((span G.P : ℤ) + span G.Q) ((closedCols G.T).erase 0)) :
    OrderedHallTriple 1 (Matrix.of fun i j => hh (R i - C j)) (properBoard G.T)
      (Matrix.of fun i j => hh (U i - V j)) (properBoard G.P) := by
  let PT := (cellProfile G.T).2
  let PP := (cellProfile G.P).2
  let p : ℤ := span G.P
  let q : ℤ := span G.Q
  obtain ⟨hTr, hTc⟩ := proper_supports G.connectedT
  obtain ⟨hPr, hPc⟩ := proper_supports G.connectedP
  have hpRow (i : Fin (cellProfile G.P).1) : PP.xi i.succ < p := by
    have h := PP.xi_strictAnti (Fin.succ_pos i)
    have htop := profile_span_eq G.connectedP
    change PP.xi 0 = p at htop
    omega
  have hpCol (i : Fin (cellProfile G.P).1) : PP.zeta i.castSucc < p :=
    col_beta_lt_span G.connectedP i.castSucc
  have htRow (i : Fin (cellProfile G.T).1) : 0 < PT.xi i.succ := PT.xi_pos i.succ
  have htCol (i : Fin (cellProfile G.T).1) : 0 < PT.zeta i.castSucc := proper_col_beta_pos G.T i
  have hq : 0 < q := by have := span_pos G.connectedQ; omega
  refine OrderedHallTriple.of_beta_sets R C (fun i => PT.xi i.succ) (fun j => PT.zeta j.castSucc)
    U V (fun i => PP.xi i.succ) (fun j => PP.zeta j.castSucc)
    (p + q) p 0 hR hC
    (PT.xi_strictAnti.comp_strictMono Fin.strictMono_succ)
    (PT.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc) hU hV
    (PP.xi_strictAnti.comp_strictMono Fin.strictMono_succ)
    (PP.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc) ?_ ?_ ?_ ?_ ?_
  · change Finset.univ.image (fun i : Fin (cellProfile G.P).1 => PP.xi i.succ) = _ at hPr
    rw [hX, image_shift_flags, image_shift_flags, hTr]
    simp only [add_zero]
    rw [hPr]
    ac_rfl
  · change Finset.univ.image (fun i : Fin (cellProfile G.P).1 => PP.zeta i.castSucc) = _ at hPc
    rw [hY, image_shift_flags, image_shift_flags, hTc]
    simp only [add_zero]
    rw [hPc]
    ac_rfl
  · intro i j
    obtain ⟨h₁, h₂⟩ := hUr j
    obtain ⟨h₃, h₄⟩ := hVc j
    have htr := htRow i
    have htc := htCol i
    change U j ≤ q at h₂
    change V j < q at h₄
    omega
  · intro i j
    have hpr := hpRow j
    have hpc := hpCol j
    have htr := htRow i
    have htc := htCol i
    omega
  · intro i j
    have hpr := hpRow j
    have hpc := hpCol j
    have hur := (hUr i).1
    have hvc := (hVc i).1
    omega

/-- The unsigned proper corner of the original has the three actual Hall blocks:
right exterior, entire active board, left exterior. -/
noncomputable def SingletonGeometry.proper_hall_from_flags {F : Diagram} (G : SingletonGeometry F) :
    OrderedHallTriple 1 (properBoard F) (properBoard G.T)
      (fullBoard (cellProfile G.Q).2) (properBoard G.P) := by
  let PF := (cellProfile F).2
  let PQ := (cellProfile G.Q).2
  obtain ⟨hX, hY, _, _, _, _, _, _⟩ := G.hall_flag_partitions
  refine three_hall_of_native_center G (fun i => PF.xi i.succ) (fun j => PF.zeta j.castSucc)
    PQ.xi PQ.zeta (PF.xi_strictAnti.comp_strictMono Fin.strictMono_succ)
    (PF.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc)
    PQ.xi_strictAnti PQ.zeta_strictAnti ?_ ?_ ?_ ?_
  · exact fun i => ⟨PQ.xi_pos i, row_beta_le_span G.connectedQ i⟩
  · exact fun i => ⟨PQ.zeta_nonneg i, col_beta_lt_span G.connectedQ i⟩
  · rw [(proper_supports G.connectedF).1, ← (closed_flags_eq_profile G.connectedQ).1]
    exact hX
  · rw [(proper_supports G.connectedF).2, ← (closed_flags_eq_profile G.connectedQ).2]
    exact hY

private def omitIdx : {n : ℕ} → Fin n → Fin (n - 1) → Fin n
  | 0, i => i.elim0
  | _n + 1, i => fun j => i.succAbove j

private theorem omitIdx_strictMono {n : ℕ} (i : Fin n) : StrictMono (omitIdx i) := by
  cases n with
  | zero => exact i.elim0
  | succ n => exact Fin.strictMono_succAbove i

private theorem erase_image_of_omitIdx {n : ℕ} (f : Fin n → ℤ)
    (hf : Function.Injective f) (i : Fin n) :
    (Finset.univ.image f).erase (f i) = Finset.univ.image (f ∘ omitIdx i) := by
  cases n with
  | zero => exact i.elim0
  | succ n => exact erase_image_of_succAbove f hf i

/-- Delete the selected site from the true proper corner in its physical order. The central
Hall block is the complete weak minor, not a connected replacement. -/
noncomputable def StrictSingletonSite.pivot_hall_from_flags {F : Diagram}
    {G : SingletonGeometry F} {k : ℕ+} (S : StrictSingletonSite G k)
    (i j : Fin (cellProfile F).1) (hi : i.succ = S.iF) (hj : j.castSucc = S.jF) :
    OrderedHallTriple 1 ((properBoard F).submatrix (omitIdx i) (omitIdx j)) (properBoard G.T)
      ((fullBoard (cellProfile G.Q).2).submatrix S.iQ.succAbove S.jQ.succAbove)
      (properBoard G.P) := by
  let PF := (cellProfile F).2
  let PQ := (cellProfile G.Q).2
  let R := fun z => PF.xi (omitIdx i z).succ
  let C := fun z => PF.zeta (omitIdx j z).castSucc
  let U := PQ.xi ∘ S.iQ.succAbove
  let V := PQ.zeta ∘ S.jQ.succAbove
  have hRX : Finset.univ.image R =
      ((closedRows F).erase (span F : ℤ)).erase ((span G.P : ℤ) + G.x) := by
    rw [← (proper_supports G.connectedF).1, ← S.rowF, ← hi]
    exact (erase_image_of_omitIdx _ (PF.xi_strictAnti.comp_strictMono Fin.strictMono_succ).injective
      i).symm
  have hCY : Finset.univ.image C =
      ((closedCols F).erase 0).erase ((span G.P : ℤ) + G.b) := by
    rw [← (proper_supports G.connectedF).2, ← S.colF, ← hj]
    exact (erase_image_of_omitIdx _ (PF.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc).injective
      j).symm
  have hUX : Finset.univ.image U = (closedRows G.Q).erase G.x := by
    rw [(closed_flags_eq_profile G.connectedQ).1, ← S.rowQ, erase_image_of_succAbove _
      PQ.xi_strictAnti.injective]
  have hVY : Finset.univ.image V = (closedCols G.Q).erase G.b := by
    rw [(closed_flags_eq_profile G.connectedQ).2, ← S.colQ, erase_image_of_succAbove _
      PQ.zeta_strictAnti.injective]
  obtain ⟨_, _, _, _, _, _, hX, hY⟩ := G.hall_flag_partitions
  apply three_hall_of_native_center G R C U V
    ((PF.xi_strictAnti.comp_strictMono Fin.strictMono_succ).comp_strictMono
      (omitIdx_strictMono i))
    ((PF.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc).comp_strictMono
      (omitIdx_strictMono j))
    (PQ.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove S.iQ))
    (PQ.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove S.jQ))
  · exact fun z => ⟨PQ.xi_pos _, row_beta_le_span G.connectedQ _⟩
  · exact fun z => ⟨PQ.zeta_nonneg _, col_beta_lt_span G.connectedQ _⟩
  · rw [hRX, hUX]; exact hX
  · rw [hCY, hVY]; exact hY

/-- The three-factor form of ordered Hall factorization. -/
theorem OrderedHallTriple.determinant {n a b c : ℕ} {u : Lambdaˣ}
    {M : Matrix (Fin n) (Fin n) Lambda} {A : Matrix (Fin a) (Fin a) Lambda}
    {B : Matrix (Fin b) (Fin b) Lambda} {C : Matrix (Fin c) (Fin c) Lambda}
    (H : OrderedHallTriple u M A B C) : M.det = u.val * (A.det * B.det * C.det) := by
  rw [H.first.determinant, H.last.determinant]
  simp only [Units.val_one, one_mul, mul_assoc]

private noncomputable def moveFront {n : ℕ} (p : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.cases p p.succAbove) (by
    constructor
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro h
      · rfl
      · exact (Fin.succAbove_ne p j h.symm).elim
      · exact (Fin.succAbove_ne p i h).elim
      · exact congrArg Fin.succ (Fin.succAbove_right_injective h)
    · intro i
      by_cases h : i = p
      · exact ⟨0, h.symm⟩
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h
        exact ⟨j.succ, hj⟩)

private theorem moveFront_zero {n : ℕ} (p : Fin (n + 1)) : moveFront p 0 = p := by
  change Fin.cases p p.succAbove 0 = p
  rfl

private theorem moveFront_succ {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    moveFront p i.succ = p.succAbove i := by
  change Fin.cases p p.succAbove i.succ = p.succAbove i
  rfl

private noncomputable def moveBack {n : ℕ} (p : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (finRotate (n + 1)).trans (moveFront p)

private theorem moveBack_last {n : ℕ} (p : Fin (n + 1)) : moveBack p (Fin.last n) = p := by
  rw [moveBack, Equiv.trans_apply, finRotate_last, moveFront_zero]

private theorem moveBack_castSucc {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    moveBack p i.castSucc = p.succAbove i := by
  have hr : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [moveBack, Equiv.trans_apply, hr, moveFront_succ]

private theorem det_two_perms {n : ℕ} (M : Matrix (Fin n) (Fin n) Lambda)
    (σ τ : Equiv.Perm (Fin n)) :
    (M.submatrix σ τ).det = (σ.sign : Lambda) * (τ.sign : Lambda) * M.det := by
  have h : M.submatrix σ τ = (M.submatrix id τ).submatrix σ id := rfl
  rw [h, Matrix.det_permute, Matrix.det_permute']
  ring

private theorem sign_cast_nonzero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.sign : Lambda) ≠ 0 := by
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

/-- Condensation in the original ordered arrays, with the selected row after the true
first row and the selected column before the true last column. Moving only the selected
sites gives a common row/column sign on every product, including the opposite cofaces. -/
private theorem ordered_singleton_condensation_aux {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) Lambda) (i j : Fin (n + 1)) :
    M.det * ((M.submatrix Fin.succ Fin.castSucc).submatrix i.succAbove j.succAbove).det +
      (M.submatrix Fin.succ Fin.castSucc).det *
        (M.submatrix i.succ.succAbove j.castSucc.succAbove).det =
      (M.submatrix Fin.succ j.castSucc.succAbove).det *
        (M.submatrix i.succ.succAbove Fin.castSucc).det := by
  let ρ := moveBack i
  let κ := moveFront j
  let er : Fin (n + 1) ↪ Fin (n + 2) := ⟨Fin.succ, Fin.strictMono_succ.injective⟩
  let ec : Fin (n + 1) ↪ Fin (n + 2) := ⟨Fin.castSucc, Fin.strictMono_castSucc.injective⟩
  let σ := ρ.viaFintypeEmbedding er
  let τ := κ.viaFintypeEmbedding ec
  have hr₀ : σ 0 = 0 := by
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨x, hx⟩
    exact Fin.succ_ne_zero x hx
  have hcN : τ (Fin.last (n + 1)) = Fin.last (n + 1) := by
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨x, hx⟩
    exact (Fin.castSucc_lt_last x).ne hx
  have hrs (x : Fin (n + 1)) : σ x.succ = (ρ x).succ :=
    Equiv.Perm.viaFintypeEmbedding_apply_image ρ er x
  have hcc (x : Fin (n + 1)) : τ x.castSucc = (κ x).castSucc :=
    Equiv.Perm.viaFintypeEmbedding_apply_image κ ec x
  have hr (x : Fin (n + 1)) : σ x.castSucc = i.succ.succAbove x := by
    refine Fin.cases ?_ (fun x => ?_) x
    · simpa only [Fin.castSucc_zero, Fin.succ_succAbove_zero] using hr₀
    · change σ x.castSucc.succ = _
      rw [hrs]
      dsimp only [ρ]
      rw [moveBack_castSucc, Fin.succ_succAbove_succ]
  have hc (x : Fin (n + 1)) : τ x.succ = j.castSucc.succAbove x := by
    refine Fin.lastCases ?_ (fun x => ?_) x
    · change τ (Fin.last (n + 1)) = _
      rw [hcN, Fin.succAbove_ne_last_last (Fin.castSucc_lt_last j).ne]
    · change τ x.succ.castSucc = _
      rw [hcc]
      dsimp only [κ]
      rw [moveFront_succ, Fin.castSucc_succAbove_castSucc]
  have hsr : σ.sign = ρ.sign := Equiv.Perm.sign_extendDomain ρ er.toEquivRange
  have hsc : τ.sign = κ.sign := Equiv.Perm.sign_extendDomain κ ec.toEquivRange
  let A := M.submatrix σ τ
  have hA : A.det = (ρ.sign : Lambda) * (κ.sign : Lambda) * M.det := by
    change (M.submatrix σ τ).det = _
    rw [det_two_perms, hsr, hsc]
  have hL : A.submatrix Fin.succ Fin.succ =
      (M.submatrix Fin.succ j.castSucc.succAbove).submatrix ρ id := by
    apply Matrix.ext
    intro x y
    change M (σ x.succ) (τ y.succ) = M (ρ x).succ (j.castSucc.succAbove y)
    rw [hrs, hc]
  have hR : A.submatrix Fin.castSucc Fin.castSucc =
      (M.submatrix i.succ.succAbove Fin.castSucc).submatrix id κ := by
    apply Matrix.ext
    intro x y
    change M (σ x.castSucc) (τ y.castSucc) = M (i.succ.succAbove x) (κ y).castSucc
    rw [hr, hcc]
  have hP : A.submatrix Fin.succ Fin.castSucc = (M.submatrix Fin.succ Fin.castSucc).submatrix ρ κ := by
    apply Matrix.ext
    intro x y
    change M (σ x.succ) (τ y.castSucc) = M (ρ x).succ (κ y).castSucc
    rw [hrs, hcc]
  have hC : A.submatrix Fin.castSucc Fin.succ = M.submatrix i.succ.succAbove j.castSucc.succAbove := by
    apply Matrix.ext
    intro x y
    change M (σ x.castSucc) (τ y.succ) = M (i.succ.succAbove x) (j.castSucc.succAbove y)
    rw [hr, hc]
  have hW : A.submatrix (fun x : Fin n => x.castSucc.succ) (fun y : Fin n => y.castSucc.succ) =
      (M.submatrix Fin.succ Fin.castSucc).submatrix i.succAbove j.succAbove := by
    apply Matrix.ext
    intro x y
    change M (σ x.castSucc.succ) (τ y.succ.castSucc) = M (i.succAbove x).succ (j.succAbove y).castSucc
    rw [hrs, hcc]
    dsimp only [ρ, κ]
    rw [moveBack_castSucc, moveFront_succ]
  have h := Shields.desnanot_jacobi A
  rw [hA, hW, hL, hR, hP, hC, Matrix.det_permute, Matrix.det_permute', det_two_perms] at h
  apply mul_left_cancel₀ (mul_ne_zero (sign_cast_nonzero ρ) (sign_cast_nonzero κ))
  linear_combination h

private theorem ordered_singleton_condensation {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda) (i j : Fin n) :
    M.det * ((M.submatrix Fin.succ Fin.castSucc).submatrix (omitIdx i) (omitIdx j)).det +
      (M.submatrix Fin.succ Fin.castSucc).det *
        (M.submatrix i.succ.succAbove j.castSucc.succAbove).det =
      (M.submatrix Fin.succ j.castSucc.succAbove).det *
        (M.submatrix i.succ.succAbove Fin.castSucc).det := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact ordered_singleton_condensation_aux M i j

/-- Condensation at the true terminal row and initial column, and at any two
selected positions of the proper corner. All minors retain their original order. -/
theorem ordered_terminal_condensation {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) Lambda) (i j : Fin (n + 1)) :
    M.det *
          ((M.submatrix Fin.succ Fin.castSucc).submatrix i.succAbove j.succAbove).det +
        (M.submatrix Fin.succ Fin.castSucc).det *
          (M.submatrix i.succ.succAbove j.castSucc.succAbove).det =
      (M.submatrix Fin.succ j.castSucc.succAbove).det *
        (M.submatrix i.succ.succAbove Fin.castSucc).det :=
  ordered_singleton_condensation_aux M i j

/-- The original proper determinant factors through the entire active board and both
proper exterior determinants, in the physical original order. -/
theorem SingletonGeometry.proper_factor_from_flags {F : Diagram} (G : SingletonGeometry F) :
    singletonProperWhole F = singletonProperWhole G.P * cellSchur G.Q * singletonProperWhole G.T := by
  have h := G.proper_hall_from_flags.determinant
  rw [Units.val_one, one_mul, det_properBoard, det_connectedBoard G.connectedQ,
    det_properBoard, det_properBoard] at h
  rw [h]
  ring

/-- `as91:singleton`: native condensation on the actual original and its two actual cofaces.
All four minor readings and the common sign are derived from the original flags. -/
theorem StrictSingletonSite.condensation_from_flags {F : Diagram} {G : SingletonGeometry F}
    {k : ℕ+} (S : StrictSingletonSite G k) :
    cellSchur G.weakPivot * cellSchur F + cellSchur G.Q * cellSchur G.C =
      cellSchur G.L * cellSchur G.R := by
  let PF := (cellProfile F).2
  have hp := span_pos G.connectedP
  have ht := span_pos G.connectedT
  have hF := G.spanF
  have hx := (Finset.mem_Icc.mp (Finset.mem_filter.mp G.row_mem).1).2
  have hb := (Finset.mem_Icc.mp (Finset.mem_filter.mp G.col_mem).1).1
  have hi₀ : S.iF ≠ 0 := by
    intro hi
    have h := S.rowF
    rw [hi, profile_span_eq G.connectedF] at h
    omega
  have hjN : S.jF ≠ Fin.last (cellProfile F).1 := by
    intro hj
    have h := S.colF
    rw [hj, PF.zeta_last] at h
    omega
  let i := S.iF.pred hi₀
  let j := S.jF.castPred hjN
  have hi : i.succ = S.iF := Fin.succ_pred _ _
  have hj : j.castSucc = S.jF := Fin.castSucc_castPred _ _
  have h := ordered_singleton_condensation (fullBoard PF) i j
  rw [hi, hj] at h
  change (fullBoard PF).det * ((properBoard F).submatrix (omitIdx i) (omitIdx j)).det +
    (properBoard F).det * ((fullBoard PF).submatrix S.iF.succAbove S.jF.succAbove).det =
      ((fullBoard PF).submatrix Fin.succ S.jF.succAbove).det *
        ((fullBoard PF).submatrix S.iF.succAbove Fin.castSucc).det at h
  have hW := (S.pivot_hall_from_flags i j hi hj).determinant
  have hL := S.left_hall_from_flags.determinant
  have hR := S.right_hall_from_flags.determinant
  simp only [Units.val_one, one_mul, det_properBoard, det_connectedBoard G.connectedL,
    det_connectedBoard G.connectedR, S.weak_minor.2] at hW hL hR
  rw [det_connectedBoard G.connectedF, hW, hL, hR, det_properBoard,
    G.proper_factor_from_flags, S.child_minor] at h
  apply mul_left_cancel₀
    (mul_ne_zero (proper_whole_ne_zero G.connectedP) (proper_whole_ne_zero G.connectedT))
  linear_combination h

private theorem proper_whole_associated {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (he : cellSchur F = cellSchur H) :
    Associated (singletonProperWhole F) (singletonProperWhole H) := by
  have hs := span_eq_of_cellSchur_eq hF hH he
  have top (D : Diagram) (hD : IsConnectedSkew D) :
      ((((cellProfile D).2.topVar : ℕ+) : ℕ) : ℤ) = (span D : ℤ) := by
    obtain ⟨t, ht⟩ := hD.exists_translate_cells
    rw [Profile.topVar_coe]
    have ht' := congrArg span ht
    rw [span_translate] at ht'
    rw [ht']
    exact (Profile.span_cells _).symm
  have htop : (cellProfile F).2.topVar = (cellProfile H).2.topVar := by
    have hf := top F hF
    have hh := top H hH
    have ee := hf.trans ((congrArg (fun n : ℕ => (n : ℤ)) hs).trans hh.symm)
    exact_mod_cast ee
  have e := congrArg (pderiv (cellProfile F).2.topVar) he
  rw [cellSchur_of_isConnectedSkew hF, cellSchur_of_isConnectedSkew hH] at e
  conv_rhs at e => rw [htop]
  rw [Profile.pderiv_schur_top, Profile.pderiv_schur_top] at e
  have h₁ : Associated ((-1 : Lambda) ^ (cellProfile F).1 * singletonProperWhole F)
      (singletonProperWhole F) := associated_unit_mul_left _ _ (isUnit_neg_one.pow _)
  have h₂ : Associated ((-1 : Lambda) ^ (cellProfile H).1 * singletonProperWhole H)
      (singletonProperWhole H) := associated_unit_mul_left _ _ (isUnit_neg_one.pow _)
  change (-1 : Lambda) ^ (cellProfile F).1 * singletonProperWhole F =
    (-1 : Lambda) ^ (cellProfile H).1 * singletonProperWhole H at e
  rw [← e] at h₂
  exact h₁.symm.trans h₂

private theorem not_dvd_exterior {f g : Lambda} {k : ℕ+} (h : g ≠ 0)
    (hf : k ∈ f.vars) (hg : k ∉ g.vars) : ¬ f ∣ g := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by rintro rfl; exact h (by simpa using hr)
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  rw [mem_vars_iff_degreeOf_ne_zero] at hf hg
  rw [hr, degreeOf_mul_eq hf0 hr0] at hg
  exact hg (by omega)

private theorem coface_match_of_product {L R L' R' : Diagram}
    (hL : IsConnectedSkew L) (_hR : IsConnectedSkew R)
    (hL' : IsConnectedSkew L') (hR' : IsConnectedSkew R')
    (h : cellSchur L * cellSchur R = cellSchur L' * cellSchur R') :
    (cellSchur L = cellSchur L' ∧ cellSchur R = cellSchur R') ∨
      (cellSchur L = cellSchur R' ∧ cellSchur R = cellSchur L') := by
  have hp := connected_whole_irreducible hL
  have hdiv : cellSchur L ∣ cellSchur L' * cellSchur R' := ⟨cellSchur R, h.symm⟩
  rcases hp.prime.dvd_mul.mp hdiv with hl | hr
  · have hLfull := eq_of_associated_cell_whole hL.1 hL'.1
      (hp.associated_of_dvd (connected_whole_irreducible hL') hl)
    exact Or.inl ⟨hLfull, mul_left_cancel₀ (connected_whole_irreducible hL').ne_zero
      (by simpa only [hLfull] using h)⟩
  · have hLfull := eq_of_associated_cell_whole hL.1 hR'.1
      (hp.associated_of_dvd (connected_whole_irreducible hR') hr)
    have hc : cellSchur R' * cellSchur R = cellSchur R' * cellSchur L' := calc
      _ = cellSchur L * cellSchur R := by rw [hLfull]
      _ = cellSchur L' * cellSchur R' := h
      _ = _ := mul_comm _ _
    exact Or.inr ⟨hLfull, mul_left_cancel₀ (connected_whole_irreducible hR').ne_zero hc⟩

/-- The connected comparisons of the paid singleton packet. The weak pivot comparison is
recorded separately from the three strict lower calls, and neither coface is discarded when
the two wholes happen to coincide. -/
structure SingletonFullPacket {F H : Diagram} (G : SingletonGeometry F)
    (G' : SingletonGeometry H) : Prop where
  original : cellSchur F = cellSchur H
  active : cellSchur G.Q = cellSchur G'.Q
  weak_pivot : cellSchur G.weakPivot = cellSchur G'.weakPivot
  weak_nonzero : cellSchur G.weakPivot ≠ 0
  child : cellSchur G.C = cellSchur G'.C
  cofaces : (cellSchur G.L = cellSchur G'.L ∧ cellSchur G.R = cellSchur G'.R) ∨
    (cellSchur G.L = cellSchur G'.R ∧ cellSchur G.R = cellSchur G'.L)
  condensation : cellSchur G.weakPivot * cellSchur F + cellSchur G.Q * cellSchur G.C =
    cellSchur G.L * cellSchur G.R
  condensation_mate : cellSchur G'.weakPivot * cellSchur H + cellSchur G'.Q * cellSchur G'.C =
    cellSchur G'.L * cellSchur G'.R
  strict : G.C.card < F.card ∧ G.L.card < F.card ∧ G.R.card < F.card
  strict_mate : G'.C.card < H.card ∧ G'.L.card < H.card ∧ G'.R.card < H.card

/-- `as91:singleton`: strict payment from the full original equality and the identified
actual minors. The connected prime that sees the selected generator cannot divide either
exterior proper board, even if that board has multiple factors. -/
theorem strict_singleton_full_packet {F H : Diagram} {G : SingletonGeometry F}
    {G' : SingletonGeometry H} {k : ℕ+} (S : StrictSingletonSite G k) (S' : StrictSingletonSite G' k)
    (he : cellSchur F = cellSchur H) : SingletonFullPacket G G' := by
  obtain ⟨hC, hW⟩ := signed_observations S
  obtain ⟨hC', hW'⟩ := signed_observations S'
  have hweak := Plan.MarkFacts.cellSchur_ne_zero S.weak_minor.1
  have hQvar : k ∈ (cellSchur G.Q).vars := by
    by_contra hnot
    have hz := pderiv_eq_zero_of_notMem_vars hnot
    rw [hz] at hW
    exact hweak ((associated_zero_iff_eq_zero _).mp hW.symm)
  have hh := proper_whole_associated G.connectedF G'.connectedF he
  rw [G.proper_factor_from_flags, G'.proper_factor_from_flags] at hh
  have hp := connected_whole_irreducible G.connectedQ
  have hdiv : cellSchur G.Q ∣ singletonProperWhole G'.P * cellSchur G'.Q *
      singletonProperWhole G'.T := by
    apply dvd_trans _ hh.dvd
    refine ⟨singletonProperWhole G.P * singletonProperWhole G.T, ?_⟩
    ring
  obtain ⟨hPfree, hTfree⟩ := S'.exterior_omits_raw
  have hzeroRight := not_dvd_exterior (proper_whole_ne_zero G'.connectedT) hQvar hTfree
  have hzeroLeft := not_dvd_exterior (proper_whole_ne_zero G'.connectedP) hQvar hPfree
  have hdiv' := (hp.prime.dvd_mul.mp hdiv).resolve_right hzeroRight
  have hQ := eq_of_associated_cell_whole G.connectedQ.1 G'.connectedQ.1
    (hp.associated_of_dvd (connected_whole_irreducible G'.connectedQ)
      ((hp.prime.dvd_mul.mp hdiv').resolve_left hzeroLeft))
  rw [← he] at hC'
  rw [← hQ] at hW'
  have hchild := eq_of_associated_cell_whole G.connectedC.1 G'.connectedC.1
    (hC.symm.trans hC')
  have hw := eq_of_associated_cell_whole S.weak_minor.1 S'.weak_minor.1
    (hW.symm.trans hW')
  have hcond := S.condensation_from_flags
  have hcond' := S'.condensation_from_flags
  have hprod : cellSchur G.L * cellSchur G.R = cellSchur G'.L * cellSchur G'.R :=
    hcond.symm.trans (calc
      _ = cellSchur G'.weakPivot * cellSchur H + cellSchur G'.Q * cellSchur G'.C := by
        rw [hw, he, hQ, hchild]
      _ = _ := hcond')
  have hcofaces := coface_match_of_product G.connectedL G.connectedR G'.connectedL G'.connectedR hprod
  exact ⟨he, hQ, hw, hweak, hchild, hcofaces, hcond, hcond', G.strict_areas, G'.strict_areas⟩

end SkewAreaInduction
