/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairConverse
import SkewRestorationClock.Compensation.Comp2SingleCellN20
import SkewRestorationClock.Compensation.Comp2PairNativeChoices
import SkewRestorationClock.Compensation.Comp2GaugeSupportN20
import SkewRestorationClock.Windows.BordersLocality

/-!
# `pair_head_native` at the single-cell head of the `N = 20` mate

The window `[3, 5]` of the proper board of `pairMate` is a single cell (flags `{0}`, `{2}`), with
the board cut after its first window in both readings.  This module checks the hypotheses of
`pair_head_native` there: the head matrix `-K` has the native residue (through
`headResidueNative_of_series_eq`, the creation column and terminal row being the constant `1` and
the evaluated gauges of both readings being `e_0` at the pole `0`), the coframe-coordinate
conditions are vacuous or the nonzero letter `h_1`, and the cap table is that of the base
`(b, 1, 0, {2}, {0})`.  `pairMate_head_native` is `pair_head_native` there, so the combined
hypotheses have an instance.

* `headCreation_of_isEmpty`, `headTerminal_of_isEmpty`: a head without proper seats has creation
  column and terminal row `1`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

section Empty

variable {L : Type*} [Field L] {w : ℕ} {J : Type*} [Fintype J] [DecidableEq J] [IsEmpty J]

theorem headCreation_of_isEmpty (a : ℕ → L) (rows cols : (J ⊕ Unit) ↪ Fin (w + 1))
    (hc : cols (Sum.inr ()) = 0) (B : Matrix J J L) :
    headCreation a rows cols B = 1 := by
  refine PowerSeries.ext fun n => ?_
  unfold headCreation windowSeries
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n < w + 1
  · rw [dif_pos hn, placedAnchorOutput_apply]
    simp [Fintype.sum_sum_type, anchorOutput, hc, Fin.ext_iff, eq_comm]
  · rw [dif_neg hn, if_neg (by omega)]

theorem headTerminal_of_isEmpty (a : ℕ → L) (rows cols : (J ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (B : Matrix J J L) :
    headTerminal a rows cols B = 1 := by
  refine PowerSeries.ext fun n => ?_
  unfold headTerminal windowSeries
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n < w + 1
  · rw [dif_pos hn]
    beta_reduce
    rw [placedAnchorInput_apply]
    simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Finset.univ_unique, Finset.sum_singleton, anchorInput, Sum.elim_inr, hr, one_mul]
    by_cases h0 : n = 0
    · subst h0
      simp [Fin.ext_iff]
    · rw [if_neg h0, if_neg]
      intro h
      apply h0
      have := congrArg Fin.val h
      simp only [Fin.val_last, Fin.val_rev] at this
      omega
  · rw [dif_neg hn, if_neg (by omega)]

theorem trunc_map_eq_one {S : Type*} [Field S] {w : ℕ} (α : S) (g : PowerSeries S[X])
    (h : ∀ k : Fin (w + 1), Polynomial.eval α (PowerSeries.coeff (k : ℕ) g) =
      if (k : ℕ) = 0 then 1 else 0) :
    PowerSeries.trunc (w + 1) (PowerSeries.map (evalRingHom α) g) =
      PowerSeries.trunc (w + 1) 1 := by
  refine Polynomial.ext fun k => ?_
  simp only [PowerSeries.coeff_trunc, PowerSeries.coeff_map, PowerSeries.coeff_one]
  by_cases hk : k < w + 1
  · simp only [hk, ↓reduceIte]
    exact h ⟨k, hk⟩
  · simp [hk]

end Empty

section N20

open SkewGluing SkewRestorationClock.Windows SkewRestorationClock.Cell SkewRestorationClock.Ribbon

theorem pairMate_hm : 2 + 1 ≤ Prof.span pairMate + 1 := by rw [pairMate_span]; norm_num

theorem lowerLetters_two_one_ne_zero : lowerLetters 2 1 ≠ 0 := by
  intro h
  have h1 := coe_lowerLetters (w := 2) (j := 1) (by norm_num)
  rw [h, coeff_jtSeries_eq_letter] at h1
  exact letter_one_ne_zero (by simpa using h1.symm)

theorem pairMate_rev_not_col :
    ∀ y : Fin (Prof.span pairMate + 1), (y : ℕ) < 2 →
      Fin.rev y ∉ Finset.univ.image (Prof.properCol pairMate) := by
  decide +kernel

/-- The embeddings of the flags `{0}`, `{2}` of a single cell. -/
def cellRows : (Fin 0 ⊕ Unit) ↪ Fin (2 + 1) :=
  ⟨fun _ => Fin.last 2, by
    rintro (x | ⟨⟩) (y | ⟨⟩) h <;> first | exact x.elim0 | exact y.elim0 | rfl⟩

def cellCols : (Fin 0 ⊕ Unit) ↪ Fin (2 + 1) :=
  ⟨fun _ => 0, by rintro (x | ⟨⟩) (y | ⟨⟩) h <;> first | exact x.elim0 | exact y.elim0 | rfl⟩

theorem cellRows_map : Finset.univ.map cellRows = {Fin.last 2} := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨a | ⟨⟩, rfl⟩
    · exact a.elim0
    · rfl
  · rintro rfl; exact ⟨Sum.inr (), rfl⟩

theorem cellCols_map : Finset.univ.map cellCols = {0} := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨a | ⟨⟩, rfl⟩
    · exact a.elim0
    · rfl
  · rintro rfl; exact ⟨Sum.inr (), rfl⟩

theorem liveSchurRoot_cell (B : Matrix (Fin 0) (Fin 0) (markedCapLowerField 2)) :
    liveSchurRoot (lowerLetters 2) cellRows cellCols B = 0 := by
  simp [liveSchurRoot]

theorem cell_gauge_trunc {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    (g0 : (PowerSeries (markedCapLowerField 2)[X])ˣ)
    (hg0 : ∀ k : Fin (2 + 1), Polynomial.eval (0 : markedCapLowerField 2)
      (PowerSeries.coeff (k : ℕ) (g0 : PowerSeries _)) = if k = 0 then 1 else 0)
    (hag0 : ∀ n ≤ 2, markedCapRawEval 2 (PowerSeries.coeff n (g0 : PowerSeries _)) =
      PowerSeries.coeff n (unitU m L jtSeries))
    (g : (PowerSeries (markedCapLowerField 2)[X])ˣ)
    (hag : ∀ n ≤ 2, markedCapRawEval 2 (PowerSeries.coeff n (g : PowerSeries _)) =
      PowerSeries.coeff n (unitU m L jtSeries)) (α : markedCapLowerField 2) (hα : α = 0) :
    PowerSeries.trunc (2 + 1) (PowerSeries.map (evalRingHom α) (g : PowerSeries _)) =
      PowerSeries.trunc (2 + 1) 1 := by
  subst hα
  apply trunc_map_eq_one
  intro k
  have hk : PowerSeries.coeff (k : ℕ) (g : PowerSeries (markedCapLowerField 2)[X]) =
      PowerSeries.coeff (k : ℕ) (g0 : PowerSeries _) :=
    marked_cap_raw_eval_injective (by norm_num) ((hag _ (Nat.lt_succ_iff.mp k.isLt)).trans
      (hag0 _ (Nat.lt_succ_iff.mp k.isLt)).symm)
  rw [hk, hg0 k]
  by_cases h : (k : ℕ) = 0
  · have : k = 0 := Fin.ext h
    simp [this]
  · have : k ≠ 0 := fun h' => h (by rw [h']; rfl)
    simp [h, this]

/-- The first-window flags of the mate board and of its turn, as sets of window seats. -/
def n20CA : Finset (Fin (2 + 1)) :=
  Finset.univ.filter fun k => (⟨k, by have := pairMate_hm; omega⟩ : Fin (Prof.span pairMate + 1)) ∈
    Finset.univ.image (Prof.properCol pairMate)

def n20IA : Finset (Fin (2 + 1)) :=
  Finset.univ.filter fun k => (⟨k, by have := pairMate_hm; omega⟩ : Fin (Prof.span pairMate + 1)) ∈
    Finset.univ.image (Prof.properRow pairMate)

def n20CJ : Finset (Fin (2 + 1)) :=
  Finset.univ.filter fun k => (⟨k, by have := pairMate_hm; omega⟩ : Fin (Prof.span pairMate + 1)) ∈
    (Finset.univ.image (Prof.properRow pairMate)).map Fin.revPerm.toEmbedding

def n20IJ : Finset (Fin (2 + 1)) :=
  Finset.univ.filter fun k => (⟨k, by have := pairMate_hm; omega⟩ : Fin (Prof.span pairMate + 1)) ∈
    (Finset.univ.image (Prof.properCol pairMate)).map Fin.revPerm.toEmbedding

theorem n20_hI : slotHead .b 1 0 {2} {0} 0 1 =
    (n20IA.image Fin.val, insert 0 (n20CA.image Fin.val)) := by
  unfold n20IA n20CA
  decide +kernel

theorem n20_hT : slotHead .b 1 0 {2} {0} 1 0 =
    turnFlags 2 (n20IJ.image Fin.val, insert 0 (n20CJ.image Fin.val)) := by
  unfold n20IJ n20CJ
  decide +kernel

/-- **`pair_head_native` at the single-cell head of the `N = 20` mate**: the window `[3, 5]` of the
proper board has the flags of one of the two neutral choices of the base `(b, 1, 0, {2}, {0})`, and
its padded inverse (hence every gauged head) is that of any padded inverse with those flags. -/
theorem pairMate_head_native :
    ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      ((Finset.univ.map cellRows).image Fin.val, (Finset.univ.map cellCols).image Fin.val) =
        slotHead .b 1 0 {2} {0} e e ∧
      ∀ (Ln : Matrix (Fin (2 + 1)) (Fin (2 + 1)) PhysicalCoframeField)
        (Cn In : Finset (Fin (2 + 1))),
        IsPaddedInverse (mulMat 2 jtSeries) Ln Cn In →
        In.image Fin.val = (slotHead .b 1 0 {2} {0} e e).1 →
        Cn.image Fin.val = (slotHead .b 1 0 {2} {0} e e).2 →
        Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1) = Ln ∧
          ∀ a : PhysicalCoframeField⟦X⟧,
            gaugedHead jtSeries a (Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1)) =
              gaugedHead jtSeries a Ln := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have hw3 : 3 + (2 + 1) ≤ Prof.span pairMate + 1 := by rw [hsp]; norm_num
  have hc1 : IsCut (Prof.properPaddedInverse pairMate) 3 := pairG_boardCuts.1
  have hc2 : IsCut (Prof.properPaddedInverse pairMate) (3 + (2 + 1)) := pairG_cut6
  have hblk := isPaddedInverse_blk hL hw3 hc1 hc2
  rw [pairMate_window_cols, pairMate_window_rows] at hblk
  have hblk' : IsPaddedInverse (mulMat 2 jtSeries)
      (Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1))
      (Finset.univ.map cellCols) (Finset.univ.map cellRows) := by
    rw [cellCols_map, cellRows_map]; exact hblk
  have h0 := Prof.properPadded_zero_notMem pairMate
  have hwm := pairMate_hm
  have hL' := Windows.isPaddedInverse_antiT (H := jtSeries) hL
  have h0' : (0 : Fin (Prof.span pairMate + 1)) ∉
      (Finset.univ.image (Prof.properRow pairMate)).map Fin.revPerm.toEmbedding := by
    intro h
    obtain ⟨a, ha, h⟩ := Finset.mem_map.mp h
    have : a = Fin.last _ := by
      have := congrArg Fin.rev h
      simpa using this
    exact Prof.properPadded_last_notMem pairMate (this ▸ ha)
  have hcut' : IsCut (antiT (Prof.properPaddedInverse pairMate)) (2 + 1) := pairG_boardCuts.2
  have hI : ∀ x y : Fin (Prof.span pairMate + 1), (x : ℕ) ≤ 2 → (y : ℕ) < 2 →
      Prof.properPaddedInverse pairMate x y = 0 := fun x y _ hy =>
    hL.col_eq_zero x y (pairMate_no_low_input y hy)
  have hI' : ∀ x y : Fin (Prof.span pairMate + 1), (x : ℕ) ≤ 2 → (y : ℕ) < 2 →
      antiT (Prof.properPaddedInverse pairMate) x y = 0 := fun x y _ hy => by
    rw [antiT_apply]
    exact hL.row_eq_zero _ (pairMate_rev_not_col y hy) _
  obtain ⟨g0, hag0, hg0⟩ := exists_gauge_pole_zero hL h0 hwm hc1 hI
  obtain ⟨g0', hag0', hg0'⟩ := exists_gauge_pole_zero hL' h0' hwm hcut' hI'
  obtain ⟨g', hg'1, hg'⟩ := exists_gauge_lift (w := 2) (by norm_num) hL' h0' hwm hcut'
  have hU' : PowerSeries.constantCoeff (unitU (Prof.span pairMate)
      (antiT (Prof.properPaddedInverse pairMate)) jtSeries) ≠ 0 := by
    rw [unitU_const hL' h0']; exact one_ne_zero
  have hK := headResidueNative_of_series_eq (w := 2) (by norm_num) cellRows cellCols rfl rfl
    hblk' rfl rfl (by simp) hL h0 hwm hc1 hU' g' hg'1 hg' (by
      intro B g hgag hAB
      rw [liveSchurRoot_cell]
      refine ⟨?_, ?_⟩
      · rw [headCreation_of_isEmpty _ _ _ rfl, map_one]
        exact (cell_gauge_trunc g0 hg0 hag0 g hgag 0 rfl).symm
      · rw [headTerminal_of_isEmpty _ _ _ rfl, map_one]
        exact (cell_gauge_trunc g0' hg0' hag0' g' hg' 0 rfl).symm)
  refine pair_head_native (w := 2) (by norm_num) cellRows cellCols rfl rfl hblk' (by simp) hL h0 hwm
    hc1 hL' h0' hwm hcut' hK (fun B _ i => i.elim0) (fun B _ j => j.elim0) ?_ ?_
    (CA := n20CA) (IA := n20IA) (CJ := n20CJ) (IJ := n20IJ) ?_ ?_ ?_ ?_
    (cs := .b) (s := 1) (t := 0) (R := {2}) (Cb := {0}) (by unfold IsBase; decide) (by decide)
    n20_hI n20_hT
  · intro B _ k hk0 hk2 _
    have hk : (k : ℕ) = 1 := by omega
    rw [headCreation_of_isEmpty _ _ _ rfl, map_one, mul_one, liveSchurRoot_cell, Hpole,
      PowerSeries.coeff_mk, hk]
    simpa using lowerLetters_two_one_ne_zero
  · intro B _ d hd0 hd2 _
    have hk : d = 1 := by omega
    rw [headTerminal_of_isEmpty _ _ _ rfl, map_one, mul_one, liveSchurRoot_cell, Hpole,
      PowerSeries.coeff_mk, hk]
    simpa using lowerLetters_two_one_ne_zero
  all_goals (intro k; simp [n20CA, n20IA, n20CJ, n20IJ])

end N20

end SkewRestorationClock.Compensation
