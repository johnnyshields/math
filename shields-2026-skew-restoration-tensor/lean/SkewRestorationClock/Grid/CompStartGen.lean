/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CompStartGen.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionMirrorEnd
import SkewRestorationClock.Cell.TwoStartsWindow
import SkewRestorationClock.Cell.TwoStartsBoardCut
import SkewRestorationClock.Cell.CopyBoard
import SkewRestorationClock.Cell.CompUnitCellRead

/-!
# The start of a large component of any span: initial positive rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:cell-blocks`, first head) for a component `[g, y]` of the flags whose span
`y - g` is any `S >= p + w`, not only `p + w`.

The first head of the principal block of the board at the start `g` is the first head of the proper
part plus a term supported on the first row, whatever the span: the first factor of the rank-one term
of the bordered inverse is the coefficient `i` of `U_A / U`, which vanishes for `1 <= i < p`
(`first_head_rows_gen`).  The proper part has the initial block when the proper inverse is cut after
the first window and the first windows of the flags agree (`properP_block_eq_initial_gen`).  The value
of the first-row term (`e r_sigma` of `eq:cell-blocks`) is not computed: the positive rows are the
statement.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Cell Matrix PowerSeries Finset

section Gen

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}

theorem isCut_compInv_of_board_gen
    (hcomp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {p w d : ℕ}
    (hy : g + p ≤ (y : ℕ)) (hd1 : 1 ≤ d) (hdp : d ≤ p) (h0C : (0 : Fin (m + 1)) ∉ C)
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


/-- **The first head of the proper part and of the board differ on the first row only**, for a
component of any span `y - g >= p`. -/
theorem first_head_rows_gen {p w : ℕ}
    (comp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y)
    (h0C : (0 : Fin (m + 1)) ∉ C) (hwp : w < p) (hgy : (g : ℕ) + p ≤ y)
    (hagree : ∀ k, k < p → coeff k (compU jtSeries L g y) = coeff k (uSer jtSeries L))
    (hs : (g : ℕ) + w < m + 1) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Cell.blk (w := w) (bigP jtSeries L) g hs i j = Cell.blk (w := w) (properP jtSeries L g y) g hs i j := by
  intro i hi0 j
  have hi := i.2
  have hj := j.2
  have U1 : constantCoeff (uSer jtSeries L) = 1 := constantCoeff_uSer comp.inv h0C
  have hU : constantCoeff (uSer jtSeries L) ≠ 0 := by rw [U1]; exact one_ne_zero
  have hAd : ∀ x : Fin (m + 1), toep (m + 1) (uSer jtSeries L)⁻¹ x x ≠ 0 := fun x => by
    rw [toep_self, PowerSeries.constantCoeff_inv, U1]; simp
  have hBd : ∀ x : Fin (m + 1), toep (m + 1) (jtSeries * uSer jtSeries L) x x ≠ 0 := fun x => by
    rw [toep_self, map_mul, U1, mul_one, constantCoeff_jtSeries]; exact one_ne_zero
  have hx : (⟨(g : ℕ) + i, by omega⟩ : Fin (m + 1)) ∈ Icc g y :=
    Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  have hz : (⟨(g : ℕ) + j, by omega⟩ : Fin (m + 1)) ∈ Icc g y :=
    Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  have hbr := block_rank_one comp (isLower_toep' (uSer jtSeries L)⁻¹)
    (isLower_toep' (jtSeries * uSer jtSeries L)) hAd hBd hx hz
  have hQ : coeff (i : ℕ) (compU jtSeries L g y * (uSer jtSeries L)⁻¹) = 0 := by
    rw [coeff_Q comp U1 (fun k hk1 hkp => fw_of_agree hagree hk1 hkp hU) (by omega), if_neg]
    exact fun h => hi0 (Fin.ext h)
  simp only [Cell.blk, Matrix.of_apply]
  unfold bigP properP
  rw [hbr, first_factor comp _ hx]
  simp only [Nat.add_sub_cancel_left]
  rw [mul_comm (uSer jtSeries L)⁻¹, hQ, zero_mul, add_zero]

/-- **The proper part has the initial block at the start of a component of any span.** -/
theorem properP_block_eq_initial_gen {p w : ℕ}
    (comp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y)
    (h0C : (0 : Fin (m + 1)) ∉ C) (hwp : w < p) (hgy : (g : ℕ) + p ≤ y)
    (hcA : IsCut (compInv L g y) (g + (w + 1))) (hcut : IsCut L (w + 1))
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I))
    (hs1 : (g : ℕ) + w < m + 1) :
    Cell.blk (w := w) (properP jtSeries L g y) g hs1 =
      Operators.blk (projOp m L jtSeries) 0 0 (w + 1) := by
  have hgm := y.2
  have hH : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I := by
    have := comp.inv; rwa [toep_eq_mulMat_gen] at this
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have hwg : (g : ℕ) + (w + 1) ≤ m + 1 := by omega
  have hc0 : IsCut L (0 + (w + 1)) := by simpa using hcut
  have hb1 := isPaddedInverse_blk hH hw0 (Operators.isCut_zero L) hc0
  have h' : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) (compInv L g y)
      ((C ∩ Icc g y).erase g) ((I ∩ Icc g y).erase y) := by
    rw [← toep_eq_mulMat_gen]; exact comp.compInv_isPaddedInverse
  have hb2 := isPaddedInverse_blk h' hwg (compInv_isCut_left L g y) hcA
  have hselC : (Finset.univ.filter fun j : Fin (w + 1) => winEmb 0 w hw0 j ∈ C) =
      Finset.univ.filter fun j : Fin (w + 1) => winEmb g w hwg j ∈ (C ∩ Icc g y).erase g := by
    refine Finset.filter_congr fun j _ => ?_
    have hj := j.2
    simp only [winEmb, Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq,
      Fin.ext_iff]
    by_cases h0 : (j : ℕ) = 0
    · have : (⟨0 + (j : ℕ), by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp [h0])
      rw [this]
      simp only [h0C, false_iff]
      intro h
      exact h.1 (by omega)
    · have e1 := hC j (by omega) (by omega)
      rw [mem_posSet_iff (by omega), mem_posSet_iff (by omega)] at e1
      have e2 : (⟨0 + (j : ℕ), by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp)
      rw [e2, e1]
      constructor
      · intro h
        exact ⟨by omega, h, by omega, by omega⟩
      · intro h; exact h.2.1
  have hselI : (Finset.univ.filter fun j : Fin (w + 1) => winEmb 0 w hw0 j ∈ I) =
      Finset.univ.filter fun j : Fin (w + 1) => winEmb g w hwg j ∈ (I ∩ Icc g y).erase y := by
    refine Finset.filter_congr fun j _ => ?_
    have hj := j.2
    simp only [winEmb, Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq,
      Fin.ext_iff]
    have e1 := hI j (by omega)
    rw [mem_posSet_iff (by omega), mem_posSet_iff (by omega)] at e1
    have e2 : (⟨0 + (j : ℕ), by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp)
    rw [e2, e1]
    constructor
    · intro h
      exact ⟨by omega, h, by omega, by omega⟩
    · intro h; exact h.2.1
  have hb2' : IsPaddedInverse (mulMat w (jtSeries : LambdaField⟦X⟧))
      (Operators.blk (compInv L g y) g g (w + 1))
      (Finset.univ.filter fun j : Fin (w + 1) => winEmb 0 w hw0 j ∈ C)
      (Finset.univ.filter fun j : Fin (w + 1) => winEmb 0 w hw0 j ∈ I) := by
    rw [hselC, hselI]; exact hb2
  have hbl : Operators.blk L 0 0 (w + 1) = Operators.blk (compInv L g y) g g (w + 1) :=
    hb1.unique hb2'
  rw [cellBlk_eq_blk_gen, properP_eq_projOpOf,
    blk_projOpOf (compInv L g y) jtSeries (uSer jtSeries L) hwg (compInv_isCut_left L g y) hcA]
  unfold projOp
  rw [blk_projOpOf L jtSeries (unitU m L jtSeries) hw0 (Operators.isCut_zero L) hc0, ← uSer_eq_unitU, hbl]

/-- **Initial positive rows at the start of a component of any span** (`eq:cell-blocks`, first head). -/
theorem start_rows_initial_gen {p w : ℕ}
    (comp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y)
    (h0C : (0 : Fin (m + 1)) ∉ C) (hwp : w < p) (hgy : (g : ℕ) + p ≤ y)
    (hagree : ∀ k, k < p → coeff k (compU jtSeries L g y) = coeff k (uSer jtSeries L))
    (hcA : IsCut (compInv L g y) (g + (w + 1))) (hcut : IsCut L (w + 1))
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I))
    (hs1 : (g : ℕ) + w < m + 1) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m L jtSeries) g g (w + 1) i j =
        Operators.blk (projOp m L jtSeries) 0 0 (w + 1) i j := by
  intro i hi j
  have h1 := first_head_rows_gen comp h0C hwp hgy hagree hs1 i hi j
  rw [cellBlk_eq_blk_gen, bigP_eq_projOp] at h1
  have h2 := properP_block_eq_initial_gen comp h0C hwp hgy hcA hcut hC hI hs1
  rw [h1, h2]

end Gen

end SkewRestorationClock.Grid
