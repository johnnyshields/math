/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsBoardCut.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsCompCut
import SkewRestorationClock.Cell.CompUnitCellRead
import SkewRestorationClock.Domino.CutHeight

/-!
# The private cuts of a component from the cuts of the board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `lem:two-starts`): "The proper part has the two private cuts"; "The cuts after
`w` and before `p` in the cell".

For a component `[g, y]`, `y = g + p + w`, `w < p`, of a board `L` with the cuts at `w + 1` and `p`,
and with the flags of the first `p` positions equal to those of `g, …, g + p - 1` (columns from `1`,
rows from `0`, the column `0` of the board not selected), the proper inverse `compInv L g y` has the
cuts at `g + w + 1` and `g + p` (`compInv_cuts_of_board`).  The cut of the board at `d` balances the
selections in `[0, d - 1]` (`card_eq_of_cut`); the first-window flags carry the balance to
`[g, g + d - 1]`, which is the cut condition of the proper part (`isCut_compInv_of_count`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Windows Matrix PowerSeries
  Finset

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}

/-- **The cut of the board at `d ≤ p` gives the cut of the proper inverse of the component at
`g + d`**, from the flags of the first `p` positions. -/
theorem isCut_compInv_of_board
    (hcomp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {p w d : ℕ}
    (hy : (y : ℕ) = g + (p + w)) (hd1 : 1 ≤ d) (hdp : d ≤ p) (h0C : (0 : Fin (m + 1)) ∉ C)
    (hcutd : IsCut L d)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I)) :
    IsCut (compInv L g y) (g + d) := by
  have hym := y.2
  have hinv : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I := by
    have := hcomp.inv; rwa [toep_eq_mulMat_gen] at this
  have hbal := card_eq_of_cut (n := m + 1) (M := mulMat m (jtSeries : LambdaField⟦X⟧)) hinv
    (fun i c h => Ribbon.mulMat_lower _ i c h) (d := d) (fun k l hk hl => by
      have := hcutd k l hk hl
      simpa [Operators.ext_fin] using this)
  have hpos : ∀ (S : Finset (Fin (m + 1))) (c : ℕ) (hc : c < m + 1),
      c ∈ posSet S ↔ (⟨c, hc⟩ : Fin (m + 1)) ∈ S := fun S c hc => mem_posSet_iff hc
  have hrows : (I.filter fun i : Fin (m + 1) => (i : ℕ) < d).card =
      (((I ∩ Icc g y).erase y).filter fun i : Fin (m + 1) => (i : ℕ) ≤ g + d - 1).card := by
    refine Finset.card_bij (fun a ha => (⟨(g : ℕ) + a, by have := (Finset.mem_filter.mp ha).2; omega⟩ : Fin (m + 1)))
      (fun a ha => ?_) (fun a _ b _ h => ?_) (fun b hb => ?_)
    · obtain ⟨haI, had⟩ := Finset.mem_filter.mp ha
      have h1 := (hI a (by omega)).mp ((hpos I a a.2).mpr haI)
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def,
        ne_eq, Fin.ext_iff]
      refine ⟨⟨by omega, (hpos I _ (by have := a.2; omega)).mp h1, by omega, by omega⟩, by omega⟩
    · exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
    · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
      simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq,
        Fin.ext_iff] at hb1
      obtain ⟨hne, hbI, hg, hyb⟩ := hb1
      have hbl : (b : ℕ) - g < m + 1 := by have := b.2; omega
      have h1 := (hI ((b : ℕ) - g) (by omega)).mpr (by
        rw [show (g : ℕ) + ((b : ℕ) - g) = b by omega]; exact (hpos I b b.2).mpr hbI)
      refine ⟨⟨(b : ℕ) - g, hbl⟩, Finset.mem_filter.mpr ⟨(hpos I _ hbl).mp h1, by
        simp only; omega⟩, Fin.ext (by simp only; omega)⟩
  have hcols : (C.filter fun i : Fin (m + 1) => (i : ℕ) < d).card =
      (((C ∩ Icc g y).erase g).filter fun i : Fin (m + 1) => (i : ℕ) ≤ g + d - 1).card := by
    refine Finset.card_bij (fun a ha => (⟨(g : ℕ) + a, by have := (Finset.mem_filter.mp ha).2; omega⟩ : Fin (m + 1)))
      (fun a ha => ?_) (fun a _ b _ h => ?_) (fun b hb => ?_)
    · obtain ⟨haC, had⟩ := Finset.mem_filter.mp ha
      have ha0 : (a : ℕ) ≠ 0 := fun h0 => h0C (by
        have : a = 0 := Fin.ext h0
        rwa [this] at haC)
      have h1 := (hC a (by omega) (by omega)).mp ((hpos C a a.2).mpr haC)
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def,
        ne_eq, Fin.ext_iff]
      refine ⟨⟨by omega, (hpos C _ (by have := a.2; omega)).mp h1, by omega, by omega⟩, by omega⟩
    · exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
    · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
      simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq,
        Fin.ext_iff] at hb1
      obtain ⟨hne, hbC, hg, hyb⟩ := hb1
      have hbl : (b : ℕ) - g < m + 1 := by have := b.2; omega
      have h1 := (hC ((b : ℕ) - g) (by omega) (by omega)).mpr (by
        rw [show (g : ℕ) + ((b : ℕ) - g) = b by omega]; exact (hpos C b b.2).mpr hbC)
      refine ⟨⟨(b : ℕ) - g, hbl⟩, Finset.mem_filter.mpr ⟨(hpos C _ hbl).mp h1, by
        simp only; omega⟩, Fin.ext (by simp only; omega)⟩
  refine isCut_compInv_of_count hcomp hd1 ?_
  rw [← hrows, ← hcols]
  exact hbal

/-- **The two private cuts of the component from the cuts of the board** (`hcA`, `hcT` of
`startVariation_of_cells`): the cuts of `L` at `w + 1` and `p`. -/
theorem compInv_cuts_of_board
    (hcomp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {p w : ℕ}
    (hy : (y : ℕ) = g + (p + w)) (hwp : w < p) (h0C : (0 : Fin (m + 1)) ∉ C)
    (hcutA : IsCut L (w + 1)) (hcutT : IsCut L p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I)) :
    IsCut (compInv L g y) (g + (w + 1)) ∧ IsCut (compInv L g y) (g + p) :=
  ⟨isCut_compInv_of_board hcomp hy (by omega) (by omega) h0C hcutA hC hI,
    isCut_compInv_of_board hcomp hy (by omega) le_rfl h0C hcutT hC hI⟩

end SkewRestorationClock.Cell
