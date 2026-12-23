/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkWindow
import SkewRestorationBash.SameChildWindowReceipt

/-!
# Sub-boards of a beta diagram on two increasing index lists, and the link board

Take any strictly increasing lists `ρ`, `κ` of row and column indices of a beta diagram `D`.  Paired
position by position and shifted by the last selected column, the selected rows and columns form a
beta diagram as soon as every selected row exceeds its paired column.  If moreover each selected
column lies at most at the next selected row, the board is connected, and (with its last column
zero) the beta diagram of a profile.

The link between two consecutive occurrences of a selected prime (`a22repeat:actual-links`) is the
sub-board on the flags `F, ..., L` of the original proper lists (flag `j` has row `ξ_{j+1}` and
column `ζ_j`) with the row of the first flag of the later block and the column of the last flag of
the earlier block deleted.  Its two index lists are `linkRowIndex` and `linkColIndex`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- The sub-board on increasing row indices `ρ` and column indices `κ`, shifted by the last
column. -/
def sublistBoard {m n : ℕ} (D : BetaDiagram (m + 1)) (ρ κ : Fin (n + 1) → Fin (m + 1))
    (hρ : StrictMono ρ) (hκ : StrictMono κ) (hne : ∀ i, D.col (κ i) < D.row (ρ i)) :
    BetaDiagram (n + 1) where
  row i := D.row (ρ i) - D.col (κ (Fin.last n))
  col i := D.col (κ i) - D.col (κ (Fin.last n))
  row_strictAnti := by
    intro i j hij
    have := D.row_strictAnti (hρ hij)
    simp only; omega
  col_strictAnti := by
    intro i j hij
    have := D.col_strictAnti (hκ hij)
    simp only; omega
  row_nonempty := by
    intro i
    have := hne i
    omega

theorem sublistBoard_last_col {m n : ℕ} (D : BetaDiagram (m + 1)) (ρ κ : Fin (n + 1) → Fin (m + 1))
    (hρ hκ hne) : (sublistBoard D ρ κ hρ hκ hne).col (Fin.last n) = 0 := by
  change D.col (κ (Fin.last n)) - D.col (κ (Fin.last n)) = 0
  exact sub_self _

theorem sublistBoard_connected {m n : ℕ} (D : BetaDiagram (m + 1))
    (ρ κ : Fin (n + 1) → Fin (m + 1)) (hρ hκ hne)
    (hconn : ∀ i : Fin (n + 1), ∀ hi : i.val + 1 < n + 1,
      D.col (κ i) ≤ D.row (ρ ⟨i.val + 1, hi⟩)) :
    (sublistBoard D ρ κ hρ hκ hne).Connected := by
  refine ⟨Nat.succ_pos _, ?_⟩
  intro i hi
  have := hconn i hi
  change D.col (κ i) - D.col (κ (Fin.last n)) ≤ D.row (ρ ⟨i.val + 1, hi⟩) - D.col (κ (Fin.last n))
  omega

/-- A connected sub-board is the beta diagram of a profile. -/
theorem exists_profile_of_sublist_board {m n : ℕ} (D : BetaDiagram (m + 1))
    (ρ κ : Fin (n + 1) → Fin (m + 1)) (hρ hκ hne)
    (hconn : ∀ i : Fin (n + 1), ∀ hi : i.val + 1 < n + 1,
      D.col (κ i) ≤ D.row (ρ ⟨i.val + 1, hi⟩)) :
    ∃ P : SkewGluing.Profile n,
      P.xi = (sublistBoard D ρ κ hρ hκ hne).row ∧ P.zeta = (sublistBoard D ρ κ hρ hκ hne).col :=
  exists_profile_of_beta _ (sublistBoard_connected D ρ κ hρ hκ hne hconn)
    (sublistBoard_last_col D ρ κ hρ hκ hne)

/-- The Jacobi-Trudi matrix of a sub-board is the submatrix of the original on the two lists. -/
theorem sublistBoard_matrix {m n : ℕ} (D : BetaDiagram (m + 1))
    (ρ κ : Fin (n + 1) → Fin (m + 1)) (hρ hκ hne) (i j : Fin (n + 1)) :
    (sublistBoard D ρ κ hρ hκ hne).matrix i j = D.matrix (ρ i) (κ j) := by
  change SkewCofactorIndependence.complete _ = SkewCofactorIndependence.complete _
  congr 1
  change D.row (ρ i) - D.col (κ (Fin.last n)) - (D.col (κ j) - D.col (κ (Fin.last n))) = _
  ring

/-- Row indices of the link on flags `F, ..., L`: the flag rows `ξ_{j+1}` except that of the flag
`u` (the first flag of the later block). -/
def linkRowIndex (F u : ℕ) (i : ℕ) : ℕ := (if F + i < u then F + i else F + i + 1) + 1

/-- Column indices of the link on flags `F, ..., L`: the flag columns `ζ_j` except that of the flag
`v` (the last flag of the earlier block). -/
def linkColIndex (F v : ℕ) (i : ℕ) : ℕ := if F + i < v then F + i else F + i + 1

theorem linkRowIndex_strictMono (F u : ℕ) : StrictMono (linkRowIndex F u) := by
  intro i j hij
  unfold linkRowIndex
  split_ifs <;> omega

theorem linkColIndex_strictMono (F v : ℕ) : StrictMono (linkColIndex F v) := by
  intro i j hij
  unfold linkColIndex
  split_ifs <;> omega

/-- The row index list of the link, as a function into the row indices of a profile with `m`
proper flags. -/
def linkRho (m F u n' : ℕ) (hL : F + n' + 2 ≤ m) : Fin (n' + 1) → Fin (m + 1) :=
  fun i => ⟨linkRowIndex F u i.val, by unfold linkRowIndex; split_ifs <;> omega⟩

/-- The column index list of the link. -/
def linkKappa (m F v n' : ℕ) (hL : F + n' + 2 ≤ m) : Fin (n' + 1) → Fin (m + 1) :=
  fun i => ⟨linkColIndex F v i.val, by unfold linkColIndex; split_ifs <;> omega⟩

theorem linkRho_strictMono (m F u n' : ℕ) (hL : F + n' + 2 ≤ m) :
    StrictMono (linkRho m F u n' hL) := fun i j hij => by
  have := linkRowIndex_strictMono F u (show i.val < j.val from hij)
  exact this

theorem linkKappa_strictMono (m F v n' : ℕ) (hL : F + n' + 2 ≤ m) :
    StrictMono (linkKappa m F v n' hL) := fun i j hij => by
  have := linkColIndex_strictMono F v (show i.val < j.val from hij)
  exact this

section Link

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

/-- Genuine and cut-free hypotheses of the link, as inequalities of the profile lists. -/
structure LinkHyps (P : SkewGluing.Profile m) (F v u n' : ℕ) : Prop where
  hFv : F ≤ v
  hvu : v < u
  huL : u ≤ F + n' + 1
  hL : F + n' + 2 ≤ m
  hA : ∀ (j : ℕ) (hj : j + 1 < m + 1), F ≤ j → j < v →
    P.zeta ⟨j, by omega⟩ < P.xi ⟨j + 1, hj⟩
  hB : ∀ (j : ℕ) (hj : j + 1 < m + 1), u < j → j ≤ F + n' + 1 →
    P.zeta ⟨j, by omega⟩ < P.xi ⟨j + 1, hj⟩
  hcutA : ∀ (j : ℕ) (hj : j + 2 < m + 1), F ≤ j → j + 1 ≤ v →
    P.zeta ⟨j, by omega⟩ ≤ P.xi ⟨j + 2, hj⟩
  hcutB : ∀ (j : ℕ) (hj : j + 2 < m + 1), u ≤ j → j + 1 ≤ F + n' + 1 →
    P.zeta ⟨j, by omega⟩ ≤ P.xi ⟨j + 2, hj⟩

theorem link_hne (h : LinkHyps P F v u n') (i : Fin (n' + 1)) :
    (profileBetaDiagram P).col (linkKappa m F v n' h.hL i) <
      (profileBetaDiagram P).row (linkRho m F u n' h.hL i) := by
  change P.zeta ⟨linkColIndex F v i.val, _⟩ < P.xi ⟨linkRowIndex F u i.val, _⟩
  unfold linkColIndex linkRowIndex
  have hi := i.isLt
  have hL := h.hL
  have hvu := h.hvu
  have huL := h.huL
  have hFv := h.hFv
  by_cases h1 : F + i.val < v
  · have h2 : F + i.val < u := by omega
    simp only [h1, h2, ↓reduceIte]
    exact h.hA (F + i.val) (by omega) (by omega) h1
  · by_cases h2 : F + i.val < u
    · simp only [h1, h2, ↓reduceIte]
      have := P.xi_sub_zeta ⟨F + i.val + 1, by omega⟩
      have hr : (0 : ℤ) < P.r ⟨F + i.val + 1, by omega⟩ := by exact_mod_cast P.r_pos _
      change P.zeta ⟨F + i.val + 1, _⟩ < P.xi ⟨F + i.val + 1, _⟩
      omega
    · simp only [h1, h2, ↓reduceIte]
      have := h.hB (F + i.val + 1) (by omega) (by omega) (by omega)
      exact this

theorem link_hconn (h : LinkHyps P F v u n') (i : Fin (n' + 1)) (hi : i.val + 1 < n' + 1) :
    (profileBetaDiagram P).col (linkKappa m F v n' h.hL i) ≤
      (profileBetaDiagram P).row (linkRho m F u n' h.hL ⟨i.val + 1, hi⟩) := by
  change P.zeta ⟨linkColIndex F v i.val, _⟩ ≤ P.xi ⟨linkRowIndex F u (i.val + 1), _⟩
  unfold linkColIndex linkRowIndex
  have hi' := i.isLt
  have hL := h.hL
  have hvu := h.hvu
  have huL := h.huL
  have hFv := h.hFv
  by_cases h1 : F + i.val < v
  · have h2 : F + (i.val + 1) < u := by omega
    simp only [h1, h2, ↓reduceIte]
    have := h.hcutA (F + i.val) (by omega) (by omega) (by omega)
    have e : F + (i.val + 1) + 1 = F + i.val + 2 := by omega
    simp only [e]
    exact this
  · by_cases h2 : F + (i.val + 1) < u
    · simp only [h1, h2, ↓reduceIte]
      have := P.zeta_le_xi_succ ⟨F + i.val + 1, by omega⟩
      have e : F + (i.val + 1) + 1 = F + i.val + 1 + 1 := by omega
      simp only [e]
      exact this
    · simp only [h1, h2, ↓reduceIte]
      have := h.hcutB (F + i.val + 1) (by omega) (by omega) (by omega)
      have e : F + (i.val + 1) + 1 + 1 = F + i.val + 1 + 2 := by omega
      simp only [e]
      exact this

/-- **The link profile.** -/
theorem exists_link_profile (h : LinkHyps P F v u n') :
    ∃ Q : SkewGluing.Profile n',
      Q.xi = (sublistBoard (profileBetaDiagram P) (linkRho m F u n' h.hL)
        (linkKappa m F v n' h.hL) (linkRho_strictMono m F u n' h.hL)
        (linkKappa_strictMono m F v n' h.hL) (link_hne P h)).row ∧
      Q.zeta = (sublistBoard (profileBetaDiagram P) (linkRho m F u n' h.hL)
        (linkKappa m F v n' h.hL) (linkRho_strictMono m F u n' h.hL)
        (linkKappa_strictMono m F v n' h.hL) (link_hne P h)).col :=
  exists_profile_of_sublist_board _ _ _ _ _ _ (link_hconn P h)

end Link

open SkewCornerDescent.Matrix in
/-- No cut between two flags of one interior block: `ζ_j ≤ ξ_{j+2}` for consecutive flags. -/
theorem zeta_le_xi_of_same_block {m : ℕ} (P : SkewGluing.Profile m) {j : ℕ} (hj : j + 1 < m)
    (h : interiorBlock (SkewRibbonPeriod.toCornerProfile P) ⟨j, by omega⟩ = interiorBlock (SkewRibbonPeriod.toCornerProfile P) ⟨j + 1, hj⟩) :
    P.zeta ⟨j, by omega⟩ ≤ P.xi ⟨j + 2, by omega⟩ := by
  by_contra hn
  have hlt : P.xi ⟨j + 2, by omega⟩ < P.zeta ⟨j, by omega⟩ := not_le.mp hn
  have hk : (⟨j + 1, hj⟩ : Fin m) ∈ interiorCuts (SkewRibbonPeriod.toCornerProfile P) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, by simp, ?_⟩
    exact hlt
  have := interiorBlock_lt_of_cut (SkewRibbonPeriod.toCornerProfile P) hk (show (⟨j, by omega⟩ : Fin m) < ⟨j + 1, hj⟩ from
    Fin.mk_lt_mk.mpr (by omega)) le_rfl
  omega

open SkewCornerDescent.Matrix in
/-- **The link hypotheses from two interior blocks.**  The flags `F, ..., v` form the earlier block
and `u, ..., L` the later one (each with a nonempty interior row at its first flag). -/
theorem linkHyps_of_blocks {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}
    (hFv : F ≤ v) (hvu : v < u) (huL : u ≤ F + n' + 1) (hL : F + n' + 2 ≤ m)
    (hlabA : ∀ (j : ℕ) (hj : j < m), F ≤ j → j ≤ v →
      interiorBlock (SkewRibbonPeriod.toCornerProfile P) ⟨j, hj⟩ = interiorBlock (SkewRibbonPeriod.toCornerProfile P) ⟨F, by omega⟩)
    (hlabB : ∀ (j : ℕ) (hj : j < m), u ≤ j → j ≤ F + n' + 1 →
      interiorBlock (SkewRibbonPeriod.toCornerProfile P) ⟨j, hj⟩ = interiorBlock (SkewRibbonPeriod.toCornerProfile P) ⟨u, by omega⟩)
    (hgenA : P.zeta (⟨F, by omega⟩ : Fin m).castSucc < P.xi (⟨F, by omega⟩ : Fin m).succ)
    (hgenB : P.zeta (⟨u, by omega⟩ : Fin m).castSucc < P.xi (⟨u, by omega⟩ : Fin m).succ) :
    LinkHyps P F v u n' where
  hFv := hFv
  hvu := hvu
  huL := huL
  hL := hL
  hA := fun j hj h1 h2 => interior_block_row_nonempty (SkewRibbonPeriod.toCornerProfile P) (i := ⟨F, by omega⟩) (j := ⟨j, by omega⟩)
    hgenA (hlabA j (by omega) h1 h2.le)
  hB := fun j hj h1 h2 => interior_block_row_nonempty (SkewRibbonPeriod.toCornerProfile P) (i := ⟨u, by omega⟩) (j := ⟨j, by omega⟩)
    hgenB (hlabB j (by omega) h1.le h2)
  hcutA := fun j hj h1 h2 => zeta_le_xi_of_same_block P (by omega)
    ((hlabA j (by omega) h1 (by omega)).trans (hlabA (j + 1) (by omega) (by omega) h2).symm)
  hcutB := fun j hj h1 h2 => zeta_le_xi_of_same_block P (by omega)
    ((hlabB j (by omega) h1 (by omega)).trans (hlabB (j + 1) (by omega) (by omega) h2).symm)

end SkewRestorationBash
