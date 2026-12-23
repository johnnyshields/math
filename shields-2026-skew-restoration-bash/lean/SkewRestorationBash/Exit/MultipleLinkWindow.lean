/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleSpliceProfile

/-!
# Windows of a beta diagram as connected normalized boards

An interval `a ≤ i ≤ b` of the full beta lists of a connected diagram, taken with the same indices
in the row and the column list and shifted so that the last column is zero, is again a beta
diagram with the same adjacent-overlap inequalities, hence a connected normalized board, hence the
beta diagram of a profile.  Its Jacobi-Trudi matrix is the corresponding principal block of the
original one.  Two square cuts of the original lists bound such an aligned window.

A window whose row indices start `α` and column indices start `β` need not be aligned; this is the
shape of the links between consecutive occurrences of a selected prime, which delete the extreme
row and column of the two occurrences.  Its niceness and connectivity are then hypotheses
(`shiftedBetaWindow`), not consequences of the connectivity of the original diagram.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- The interval `[a, b]` of the full beta lists, shifted by the last column. -/
def betaWindow {m : ℕ} (D : BetaDiagram (m + 1)) (a b : ℕ) (hab : a ≤ b) (hb : b < m + 1) :
    BetaDiagram (b - a + 1) where
  row i := D.row ⟨a + i.val, by omega⟩ - D.col ⟨b, hb⟩
  col i := D.col ⟨a + i.val, by omega⟩ - D.col ⟨b, hb⟩
  row_strictAnti := by
    intro i j hij
    have := D.row_strictAnti (show (⟨a + i.val, by omega⟩ : Fin (m + 1)) <
      ⟨a + j.val, by omega⟩ from by simp only [Fin.mk_lt_mk]; omega)
    simp only; omega
  col_strictAnti := by
    intro i j hij
    have := D.col_strictAnti (show (⟨a + i.val, by omega⟩ : Fin (m + 1)) <
      ⟨a + j.val, by omega⟩ from by simp only [Fin.mk_lt_mk]; omega)
    simp only; omega
  row_nonempty := by
    intro i
    have := D.row_nonempty ⟨a + i.val, by omega⟩
    omega

theorem betaWindow_connected {m : ℕ} {D : BetaDiagram (m + 1)} (hD : D.Connected)
    (a b : ℕ) (hab : a ≤ b) (hb : b < m + 1) : (betaWindow D a b hab hb).Connected := by
  refine ⟨Nat.succ_pos _, ?_⟩
  intro i hi
  have := hD.2 ⟨a + i.val, by omega⟩ (by simp only; omega)
  change D.col ⟨a + i.val, _⟩ - D.col ⟨b, hb⟩ ≤ D.row ⟨a + (i.val + 1), _⟩ - D.col ⟨b, hb⟩
  have e : (⟨a + i.val + 1, by omega⟩ : Fin (m + 1)) = ⟨a + (i.val + 1), by omega⟩ := by
    simp only [Fin.mk.injEq]; omega
  rw [e] at this
  omega

theorem betaWindow_last_col {m : ℕ} (D : BetaDiagram (m + 1)) (a b : ℕ) (hab : a ≤ b)
    (hb : b < m + 1) : (betaWindow D a b hab hb).col (Fin.last (b - a)) = 0 := by
  change D.col ⟨a + (b - a), by omega⟩ - D.col ⟨b, hb⟩ = 0
  have : (⟨a + (b - a), by omega⟩ : Fin (m + 1)) = ⟨b, hb⟩ := by
    simp only [Fin.mk.injEq]; omega
  rw [this, sub_self]

/-- A contiguous window of a connected beta diagram is the beta diagram of a profile. -/
theorem exists_profile_of_beta_window {m : ℕ} {D : BetaDiagram (m + 1)} (hD : D.Connected)
    (a b : ℕ) (hab : a ≤ b) (hb : b < m + 1) :
    ∃ P : SkewGluing.Profile (b - a),
      P.xi = (betaWindow D a b hab hb).row ∧ P.zeta = (betaWindow D a b hab hb).col :=
  exists_profile_of_beta _ (betaWindow_connected hD a b hab hb) (betaWindow_last_col D a b hab hb)

/-- The Jacobi-Trudi matrix of the window is the principal block of the original one. -/
theorem betaWindow_matrix {m : ℕ} (D : BetaDiagram (m + 1)) (a b : ℕ) (hab : a ≤ b)
    (hb : b < m + 1) (i j : Fin (b - a + 1)) :
    (betaWindow D a b hab hb).matrix i j =
      D.matrix ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩ := by
  change SkewCofactorIndependence.complete _ = SkewCofactorIndependence.complete _
  congr 1
  change D.row ⟨a + i.val, _⟩ - D.col ⟨b, hb⟩ - (D.col ⟨a + j.val, _⟩ - D.col ⟨b, hb⟩) = _
  ring

/-- A window with row indices `α + i` and column indices `β + i` (`0 ≤ i ≤ len`), shifted by its
last column, given the two inequalities that make it a connected board. -/
def shiftedBetaWindow {m : ℕ} (D : BetaDiagram (m + 1)) (α β len : ℕ) (hα : α + len < m + 1)
    (hβ : β + len < m + 1)
    (hne : ∀ i : Fin (len + 1), D.col ⟨β + i.val, by omega⟩ < D.row ⟨α + i.val, by omega⟩) :
    BetaDiagram (len + 1) where
  row i := D.row ⟨α + i.val, by omega⟩ - D.col ⟨β + len, hβ⟩
  col i := D.col ⟨β + i.val, by omega⟩ - D.col ⟨β + len, hβ⟩
  row_strictAnti := by
    intro i j hij
    have := D.row_strictAnti (show (⟨α + i.val, by omega⟩ : Fin (m + 1)) <
      ⟨α + j.val, by omega⟩ from by simp only [Fin.mk_lt_mk]; omega)
    simp only; omega
  col_strictAnti := by
    intro i j hij
    have := D.col_strictAnti (show (⟨β + i.val, by omega⟩ : Fin (m + 1)) <
      ⟨β + j.val, by omega⟩ from by simp only [Fin.mk_lt_mk]; omega)
    simp only; omega
  row_nonempty := by
    intro i
    have := hne i
    omega

theorem shiftedBetaWindow_last_col {m : ℕ} (D : BetaDiagram (m + 1)) (α β len : ℕ)
    (hα : α + len < m + 1) (hβ : β + len < m + 1) (hne) :
    (shiftedBetaWindow D α β len hα hβ hne).col (Fin.last len) = 0 := by
  change D.col ⟨β + len, _⟩ - D.col ⟨β + len, hβ⟩ = 0
  exact sub_self _

theorem shiftedBetaWindow_connected {m : ℕ} (D : BetaDiagram (m + 1)) (α β len : ℕ)
    (hα : α + len < m + 1) (hβ : β + len < m + 1) (hne)
    (hconn : ∀ i : Fin (len + 1), ∀ hi : i.val + 1 < len + 1,
      D.col ⟨β + i.val, by omega⟩ ≤ D.row ⟨α + (i.val + 1), by omega⟩) :
    (shiftedBetaWindow D α β len hα hβ hne).Connected := by
  refine ⟨Nat.succ_pos _, ?_⟩
  intro i hi
  have := hconn i hi
  change D.col ⟨β + i.val, _⟩ - D.col ⟨β + len, hβ⟩ ≤
    D.row ⟨α + (i.val + 1), _⟩ - D.col ⟨β + len, hβ⟩
  omega

/-- A shifted window is the beta diagram of a profile. -/
theorem exists_profile_of_shifted_window {m : ℕ} (D : BetaDiagram (m + 1)) (α β len : ℕ)
    (hα : α + len < m + 1) (hβ : β + len < m + 1) (hne)
    (hconn : ∀ i : Fin (len + 1), ∀ hi : i.val + 1 < len + 1,
      D.col ⟨β + i.val, by omega⟩ ≤ D.row ⟨α + (i.val + 1), by omega⟩) :
    ∃ P : SkewGluing.Profile len,
      P.xi = (shiftedBetaWindow D α β len hα hβ hne).row ∧
        P.zeta = (shiftedBetaWindow D α β len hα hβ hne).col :=
  exists_profile_of_beta _ (shiftedBetaWindow_connected D α β len hα hβ hne hconn)
    (shiftedBetaWindow_last_col D α β len hα hβ hne)

/-- The Jacobi-Trudi matrix of a shifted window is a (non-principal) submatrix of the original. -/
theorem shiftedBetaWindow_matrix {m : ℕ} (D : BetaDiagram (m + 1)) (α β len : ℕ)
    (hα : α + len < m + 1) (hβ : β + len < m + 1) (hne) (i j : Fin (len + 1)) :
    (shiftedBetaWindow D α β len hα hβ hne).matrix i j =
      D.matrix ⟨α + i.val, by omega⟩ ⟨β + j.val, by omega⟩ := by
  change SkewCofactorIndependence.complete _ = SkewCofactorIndependence.complete _
  congr 1
  change D.row ⟨α + i.val, _⟩ - D.col ⟨β + len, hβ⟩ -
    (D.col ⟨β + j.val, _⟩ - D.col ⟨β + len, hβ⟩) = _
  ring

end SkewRestorationBash
