/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairMark.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2HeadToCell
import SkewRestorationClock.Strip.WordsPairN20

/-!
# The cell of the `N = 20` pair is the inner of the known mark

`prop:admission`: the common inner `K` of the large components admits a legal mark.  At the pair the
cell `pairCell` is the diagram of the positive component `[6, 11]` of the mate, a profile built
from the flags by `compProfile`; the known mark `pairMark` has inner `E = (3, 2, 2) / (1)`.

* `cellQ`: the profile `(2, 2, 2; 0, 1)` of `E`.
* `pairCell_sigma`: `pairCell` and `cellQ` are the same profile (equal beta lists
  `ξ = (5, 3, 2)`, `ζ = (3, 1, 0)`, read off the flags of the component by `compProfile_xi`,
  `compProfile_zeta`).
* `pairMark_E_translate_pairCell`: `∃ u, pairMark.E = translate u pairCell.cells`, so the legal mark
  produced by `pair_admitsLegalMark` can be taken to be `pairMark` (`pairMark_admits`); the
  existential of `AdmitsLegalMark` does not by itself say that the chain's witness is `pairMark`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip

/-- The profile `(2, 2, 2; 0, 1)` of the inner `(3, 2, 2) / (1)` of the mark of the pair. -/
def cellQ : Profile 2 where
  r := ![2, 2, 2]
  g := ![0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem decEnum_of_eq {S S' : Finset ℕ} (e : S = S') {k : ℕ} (h : S.card = k) (h' : S'.card = k)
    (j : Fin k) : decEnum S h j = decEnum S' h' j := by subst e; rfl

theorem pairCell_rowsSet : compSet (profRows pairMate) 6 11 = {2, 3, 5} := by
  rw [pairMate_rows]; decide +kernel

theorem pairCell_colsSet : compSet (profCols pairMate) 6 11 = {0, 1, 3} := by
  rw [pairMate_cols]; decide +kernel

theorem pairCell_card : (compSet (profCols pairMate) 6 11).card - 1 = 2 := by
  rw [pairCell_colsSet]; decide

theorem dec_rows : ∀ j : Fin 3,
    (decEnum ({2, 3, 5} : Finset ℕ) (show ({2, 3, 5} : Finset ℕ).card = 3 by decide) j : ℤ) =
      ![5, 3, 2] j := by
  intro j
  have hm := decEnum_mem ({2, 3, 5} : Finset ℕ) (show ({2, 3, 5} : Finset ℕ).card = 3 by decide)
  have ha := decEnum_strictAnti ({2, 3, 5} : Finset ℕ)
    (show ({2, 3, 5} : Finset ℕ).card = 3 by decide)
  have h01 := ha (show (0 : Fin 3) < 1 by decide)
  have h12 := ha (show (1 : Fin 3) < 2 by decide)
  have m0 := hm 0
  have m1 := hm 1
  have m2 := hm 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2
  fin_cases j <;> simp <;> omega

theorem dec_cols : ∀ j : Fin 3,
    (decEnum ({0, 1, 3} : Finset ℕ) (show ({0, 1, 3} : Finset ℕ).card = 3 by decide) j : ℤ) =
      ![3, 1, 0] j := by
  intro j
  have hm := decEnum_mem ({0, 1, 3} : Finset ℕ) (show ({0, 1, 3} : Finset ℕ).card = 3 by decide)
  have ha := decEnum_strictAnti ({0, 1, 3} : Finset ℕ)
    (show ({0, 1, 3} : Finset ℕ).card = 3 by decide)
  have h01 := ha (show (0 : Fin 3) < 1 by decide)
  have h12 := ha (show (1 : Fin 3) < 2 by decide)
  have m0 := hm 0
  have m1 := hm 1
  have m2 := hm 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2
  fin_cases j <;> simp <;> omega

theorem pairCell_xi (i : Fin 3)
    (hi : (i : ℕ) + 1 ≤ (compSet (profCols pairMate) 6 11).card - 1 + 1) :
    pairCell.xi ⟨i, by omega⟩ = ![5, 3, 2] i := by
  rw [show pairCell.xi ⟨i, by omega⟩ = ((decEnum (compSet (profRows pairMate) 6 11)
      (compCard pairMate_comp1) ⟨i, by omega⟩ : ℕ) : ℤ) from compProfile_xi pairMate_comp1 _,
    decEnum_of_eq pairCell_rowsSet _ (by rw [pairCell_colsSet]; decide)]
  exact dec_rows i

theorem pairCell_zeta (i : Fin 3)
    (hi : (i : ℕ) + 1 ≤ (compSet (profCols pairMate) 6 11).card - 1 + 1) :
    pairCell.zeta ⟨i, by omega⟩ = ![3, 1, 0] i := by
  rw [show pairCell.zeta ⟨i, by omega⟩ = ((decEnum (compSet (profCols pairMate) 6 11)
      (compCardA pairMate_comp1) ⟨i, by omega⟩ : ℕ) : ℤ) from compProfile_zeta pairMate_comp1 _,
    decEnum_of_eq pairCell_colsSet _ (by rw [pairCell_colsSet]; decide)]
  exact dec_cols i

theorem cellQ_xi : ∀ i : Fin 3, cellQ.xi i = ![5, 3, 2] i := by decide +kernel

theorem cellQ_zeta : ∀ i : Fin 3, cellQ.zeta i = ![3, 1, 0] i := by decide +kernel

theorem sigma_of_beta : ∀ (n : ℕ) (hn : n = 2) (P : Profile n),
    (∀ i : Fin (n + 1), P.xi i = ![5, 3, 2] (Fin.cast (by omega) i)) →
    (∀ i : Fin (n + 1), P.zeta i = ![3, 1, 0] (Fin.cast (by omega) i)) →
    (⟨n, P⟩ : AnyProfile) = ⟨2, cellQ⟩ := by
  intro n hn
  subst hn
  intro P hx hz
  congr 1
  apply Profile.eq_of_beta_eq
  · funext i; rw [hx i, cellQ_xi]; rfl
  · funext i; rw [hz i, cellQ_zeta]; rfl

/-- **The cell of the pair is the profile `(2, 2, 2; 0, 1)`.** -/
theorem pairCell_sigma : (⟨_, pairCell⟩ : AnyProfile) = ⟨2, cellQ⟩ :=
  sigma_of_beta _ pairCell_card pairCell
    (fun i => by
      have := pairCell_xi ⟨i, by have := pairCell_card; omega⟩ i.2
      exact this)
    (fun i => by
      have := pairCell_zeta ⟨i, by have := pairCell_card; omega⟩ i.2
      exact this)

/-- **The inner of the known mark is a translate of the cell of the pair.** -/
theorem pairMark_E_translate_pairCell : ∃ u, pairMark.E = translate u pairCell.cells := by
  have hv : ∃ v ∈ ([(0, 0), (0, -1), (0, 1), (1, 0), (-1, 0), (0, -2), (0, 2), (1, -1), (-1, 1),
      (1, 1), (-1, -1), (2, 0), (-2, 0), (0, -3), (0, 3)] : List (ℤ × ℤ)),
      pairMark.E = translate v cellQ.cells := by decide
  obtain ⟨v, -, hv⟩ := hv
  have h1 : cellProfile pairMark.E = ⟨2, cellQ⟩ := cellProfile_of_eq_translate hv
  have h2 : cellProfile pairCell.cells = ⟨2, cellQ⟩ := by
    rw [cellProfile_cells, pairCell_sigma]
  have hc : IsConnectedSkew pairMark.E := by
    rw [hv]; exact isConnectedSkew_translate v cellQ.isConnectedSkew_cells
  exact exists_translate_of_cellProfile_eq (Profile.isConnectedSkew_cells pairCell) hc
    (h2.trans h1.symm)

/-- **The known mark `pairMark` is a witness of `AdmitsLegalMark 3 2` for the cell of the pair.** -/
theorem pairMark_admits : AdmitsLegalMark 3 2 pairCell.cells :=
  ⟨pairMark, pairMark_legal, pairMark_period, pairMark_width, pairMark_E_translate_pairCell⟩

end SkewRestorationClock.Cell
