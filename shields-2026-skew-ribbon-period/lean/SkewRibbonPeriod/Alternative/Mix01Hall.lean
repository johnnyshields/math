/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.Mix01Ext
import SkewRibbonPeriod.Alternative.Mix01Sets
import SkewRibbonPeriod.Coincident.Clock.SpliceUnits

/-!
# The Hall observer of a parent as a row-extension contraction

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `prop:alternative-scalar`, mixed state `01`, and
`lem:column-extension`, its row-extension mirror): "In mixed `01` the right vector is the row-`r`
contact and the left vector is its row-extension counterpart."

`splice_hall_row` is the Hall version of `splice_contact_dir` in state `01`.  For the parent labels
`rowsH`, `colsH` with top `N` and bottom `0`, the Hall observer of the parent
(`hall_wSum_eq_zero`) is the pairing of the restricted coframes (`hallSum_eq_pairing`).  The right
restricted coframe, normalized at global column `0` (`Rh 0 = 1`), is the row-`r` contact vector of
the first window `Ê` (`restR_row_g`); the left restricted coframe, normalized at global row
`m = N - s` (`Lh N = 1`), annihilates every column of the last window `F̂` and lives on its rows
plus the deleted row `u`.  Hence a vanishing Hall observer gives `Z_Ê ⊆ Z_F̂` under the
row-extension domain `Z_Ê ∖ Z_F̂ ⊂ (u, r)`.  Only the nonvanishing of the proper determinant of the
parent is used, so no further board has to be nonvanishing.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response HahnSeries

section Splice

variable {X Y ZE ZF rowsH colsH : Finset ℤ} {N : ℤ} {s : ℕ} {u r : ℤ}

/-- **The Hall observer of a parent is a row-extension contraction of its two windows.**  The first
window has rows `X ∪ Z_E = rowsEg rowsH r (N - s)` and columns `Y ∪ Z_E = colsE colsH (N - s)`; the
last window has the `s`-shifted columns and the `s`-shifted rows with the row `u` deleted.  Under
the row-extension domain, a vanishing Hall zero of the normalized function gives `Z_E ⊆ Z_F`. -/
theorem splice_hall_row (HH : Heights rowsH colsH N) (hN : N ∈ rowsH) (h0 : 0 ∈ colsH)
    (hs : 1 ≤ s) (hsN : (s : ℤ) < N) (hc : (colsH.erase 0).card = (rowsH.erase N).card)
    (S : StandingF X Y ZF ZE (N - s) r 0) (hu0 : 0 ≤ u) (hur : u < r) (huX : u ∉ X)
    (huE : u ∉ ZF) (huF : u ∉ ZE) (hdom : ∀ z ∈ ZE \ ZF, u < z ∧ z < r)
    (hEr : X ∪ ZE = rowsEg rowsH r (N - s)) (hEc : Y ∪ ZE = colsE colsH (N - s))
    (hFr : insert u (X ∪ ZF) = rowsF rowsH s) (hFc : Y ∪ ZF = Alt.colsFs colsH s)
    (hDz : fracDer (Response.hallDer s)
      (srcF (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N) = 0) :
    ZE ⊆ ZF := by
  classical
  have hrowsH : ∀ x ∈ rowsH, x ≤ N := fun x hx => (HH.X_sub x hx).2
  have hcolsH : ∀ y ∈ colsH, 0 ≤ y := fun y hy => (HH.Y_sub y hy).1
  have fH := heights_proper_feas HH hN h0
  obtain ⟨hr, hneg, hExnz, H⟩ := row_extension_ex S hu0 hur huX huE huF hdom
    {(rowsH.erase N, colsH.erase 0)}
    (by intro q hq; rw [mem_singleton] at hq; rw [hq]; exact fH)
  have dH : (lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) (hSeries hr)).det ≠ 0 :=
    properDet_ne_zero hr hc (hExnz (rowsH.erase N, colsH.erase 0) (mem_singleton_self _))
  have hmN : N - (s : ℤ) + s = N := by ring
  have hm0 : 0 ≤ N - (s : ℤ) := by omega
  refine (H (restL (Lh hr hc) s) (restR (Rh hr hc) (N - s)) ?_ ?_ ?_ ?_ ?_ ?_).mp ?_
  · intro i hi
    rw [hFr] at hi
    exact restL_supp hr hN hc hi
  · intro j hj
    rw [hFr]
    have hj' : j ∈ colsFg colsH s (-1) := by
      rw [hFc, Alt.mem_colsFs] at hj
      exact mem_colsFg'.mpr (Or.inr hj)
    have hj0 : 0 ≤ j := by rw [hFc, Alt.mem_colsFs] at hj; exact hj.1
    exact restL_col_g hr hneg hN hs hc dH hj' (by omega)
  · simp only [restL, if_pos hm0, hmN]
    exact coframeL_N (I := desc (rowsH.erase N) rfl) (C := desc (colsH.erase 0) hc)
      (hSeries hr)
  · intro j hj
    rw [hEc] at hj
    exact restR_supp hr h0 hc hj
  · intro i hi hir
    rw [hEc]
    refine restR_row_g hr hneg h0 hs hc dH (r := r) ?_ hir hsN
    rw [← hEr]; exact hi
  · simp only [restR, if_pos hm0]
    exact coframeR_zero (I := desc (rowsH.erase N) rfl) (C := desc (colsH.erase 0) hc)
      (hSeries hr)
  · have hRU : rowsF rowsH s ⊆ insert u ((X ∪ ZF) ∪ (X ∪ ZE)) := by
      rw [← hFr]; exact insert_subset_insert _ subset_union_left
    have hCU : colsE colsH (N - s) ⊆ (Y ∪ ZF) ∪ (Y ∪ ZE) := by
      rw [← hEc]; exact subset_union_right
    have hw : wSum (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N (hSeries hr)
        (fun z => hSeries hr (z - s)) = 0 :=
      hall_wSum_eq_zero (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N hneg hs hDz dH
    rw [hallSum_eq_pairing hr hneg hN h0 hrowsH hcolsH hc hRU hCU] at hw
    exact hw

end Splice

section Mixed01

open Alt

variable {X Y : Finset ℤ} {N c σ τ : ℤ} {s : ℕ}

theorem Alt.AltMix01.r_mem_F (h : AltMix01 X Y N (s : ℤ) c σ τ) :
    N - s - c + σ ∈ rowsF01 X s τ := by
  have := h.r_notX
  have hrp := h.r_pos
  have hτr := h.τ_lt_r
  rw [mem_rowsF01]
  exact ⟨by omega, by omega, by rw [show N - (s : ℤ) - c + σ + s = N - c + σ by ring]; exact h.rq_X⟩

/-- **`prop:alternative-scalar`, mixed state `01`, on the full beta lists.**  The Hall zero of the
normalized function of the source gives `Z_Ê ⊆ Z_F̂`: the modified upper coface `Ê` (rows
`{a + σ} ∪ (X ∩ [1, N - s])`, columns `Y ∩ [0, N - s]`) has its units among those of the modified
lower coface `F̂` (the `s`-shifted rows with `τ` deleted, the `s`-shifted columns). -/
theorem Alt.AltMix01.hall (h : AltMix01 X Y N (s : ℤ) c σ τ) (hc : (Y.erase 0).card = (X.erase N).card)
    (hDz : fracDer (Response.hallDer s)
      (srcF (desc (X.erase N) rfl) (desc (Y.erase 0) hc) N) = 0) :
    rowsEg X (N - s - c + σ) (N - s) ∩ colsE Y (N - s) ⊆ rowsF01 X s τ ∩ colsFs Y s := by
  classical
  have hq := h.q_pos
  have hca := h.c_lt_a
  have hτr := h.τ_lt_r
  have hrl := h.r_le
  have hrp := h.r_pos
  have hτ0 := h.τ0
  set r : ℤ := N - s - c + σ with hr
  set A := rowsEg X r (N - s) with hA
  set C := colsE Y (N - s) with hC
  set F := rowsF01 X s τ with hF
  set Cf := colsFs Y s with hCf
  obtain ⟨hcore1, hcore2⟩ := h.core_eq
  rw [← hr, ← hA, ← hC, ← hF, ← hCf] at hcore1 hcore2
  have hCH := h.core_heights
  rw [← hA, ← hC] at hCH
  have hX1 : (A \ C) ∪ (A ∩ C) = A := sdiff_union_inter A C
  have hY1 : (C \ A) ∪ (A ∩ C) = C := by rw [inter_comm]; exact sdiff_union_inter C A
  have hX2 : (F \ Cf) ∪ (F ∩ Cf) = F := sdiff_union_inter F Cf
  have hY2 : (Cf \ F) ∪ (F ∩ Cf) = Cf := by rw [inter_comm]; exact sdiff_union_inter Cf F
  have hrA : r ∈ A := by rw [hA, mem_rowsEg]; exact Or.inl rfl
  have hrF : r ∈ F := h.r_mem_F
  have h0C : (0 : ℤ) ∈ C := by rw [hC, mem_colsE]; exact ⟨h.h0, by omega⟩
  have h0Cf : (0 : ℤ) ∈ Cf := by rw [hCf, mem_colsFs]; exact ⟨le_rfl, by rw [zero_add]; exact h.q_Y⟩
  have hτF : τ ∉ F := fun hh => (mem_rowsF01.mp hh).1 rfl
  have hτA : τ ∉ A := by
    rw [hA, mem_rowsEg]
    rintro (hh | ⟨hh, -⟩)
    · omega
    · exact h.hτX hh
  have hSt : StandingF (A \ C) (C \ A) (F ∩ Cf) (A ∩ C) (N - s) r 0 := by
    refine ⟨⟨hCH, disjoint_sdiff_sdiff, ?_, le_rfl, by omega, hrl, ?_, ?_⟩, disjoint_inter_symm A C,
      ?_, ?_⟩
    · rw [hcore1, hcore2]; exact disjoint_inter_symm F Cf
    · rw [hcore1, hX2]; exact hrF
    · rw [hcore2, hY2]; exact h0Cf
    · rw [hX1]; exact hrA
    · rw [hY1]; exact h0C
  have hdom : ∀ z ∈ (A ∩ C) \ (F ∩ Cf), τ < z ∧ z < r := h.hE_dom
  have hsN : (s : ℤ) < N := by omega
  have hτmem : τ ∈ rowsF X s := by
    rw [mem_rowsF']; exact ⟨hτ0, by rw [add_comm]; exact h.hτq⟩
  have hEr : (A \ C) ∪ (A ∩ C) = rowsEg X r (N - (s : ℤ)) := hX1
  have hEc : (C \ A) ∪ (A ∩ C) = colsE Y (N - (s : ℤ)) := hY1
  have hFr : insert τ ((A \ C) ∪ (F ∩ Cf)) = rowsF X (s : ℤ) := by
    rw [hcore1, hX2, hF, rowsF01]
    exact insert_erase hτmem
  have hFc : (C \ A) ∪ (F ∩ Cf) = colsFs Y (s : ℤ) := by rw [hcore2]; exact hY2
  exact splice_hall_row h.H h.hN h.h0 (by omega) hsN hc hSt hτ0 h.τ_lt_r
    (fun hh => hτA (by rw [← hX1]; exact mem_union_left _ hh))
    (fun hh => hτF (mem_inter.mp hh).1)
    (fun hh => hτA (mem_inter.mp hh).1) hdom hEr hEc hFr hFc hDz

end Mixed01

end SkewRibbonPeriod
