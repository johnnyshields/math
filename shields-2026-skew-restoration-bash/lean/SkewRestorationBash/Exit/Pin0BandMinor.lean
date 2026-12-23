/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MateLiveWindow
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkWindow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymEmbedRange

/-!
# The pin-0 band is the minor of the live board

The window at position `0` has proper rows `R` without the slot `a` and proper columns `C` without
column `0`, which are the flags of the minor of a live board with slots `(a, 0)`.  With the raw
matrix independent of the window, the pin-0 band is the normalized inverse of that minor, in the same
gauge.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

theorem position_zero_not_proper {D : Diagram} {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h0 : 0 < n + 1) :
    (⟨0, h0⟩ : Fin (n + 1)) ∉ Set.range (wholeProperRows (cellProfile D).2 hN) ∧
    (⟨0, h0⟩ : Fin (n + 1)) ∉ Set.range (wholeProperCols (cellProfile D).2 hN) := by
  obtain ⟨hr, hc⟩ := asym_proper_embedding_positions D hN
  constructor
  · rintro ⟨i, hi⟩
    have h := hr i
    rw [hi] at h
    have h2 : rowPos (profileBetaDiagram (cellProfile D).2) i =
        ((cellProfile D).2.xi i.succ).toNat := by
      change ((cellProfile D).2.xi i.succ - (cellProfile D).2.zeta (Fin.last _)).toNat = _
      rw [(cellProfile D).2.zeta_last, sub_zero]
    have := (cellProfile D).2.xi_pos i.succ
    change (0 : ℕ) = rowPos (profileBetaDiagram (cellProfile D).2) i at h
    rw [h2] at h
    omega
  · rintro ⟨i, hi⟩
    have h := hc i
    rw [hi] at h
    have h2 : colPos (profileBetaDiagram (cellProfile D).2) i =
        ((cellProfile D).2.zeta i.castSucc).toNat := by
      change ((cellProfile D).2.zeta i.castSucc - (cellProfile D).2.zeta (Fin.last _)).toNat = _
      rw [(cellProfile D).2.zeta_last, sub_zero]
    have hlt : (cellProfile D).2.zeta (Fin.last _) < (cellProfile D).2.zeta i.castSucc :=
      (cellProfile D).2.zeta_strictAnti (Fin.castSucc_lt_last i)
    rw [(cellProfile D).2.zeta_last] at hlt
    change (0 : ℕ) = colPos (profileBetaDiagram (cellProfile D).2) i at h
    rw [h2] at h
    omega

theorem pin0_band_eq_minor {D Wm : Diagram} (hD : IsConnectedSkew D) {n w t₁ a : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1 : 1 ≤ t₁)
    (ht₁ : t₁ + (w + 1) ≤ n + 1) (hw0 : 0 + (w + 1) ≤ n + 1)
    (hcap0 : HasPhysicalSquareCutBefore D (0 + (w + 1)))
    (hwords : ∀ k : ℕ, k ≤ w → Xw D ((t₁ + k : ℕ) : ℤ) = Xw Wm (k : ℤ) ∧
      Yw D ((t₁ + k : ℕ) : ℤ) = Yw Wm (k : ℤ))
    {s : Type} [Fintype s] [DecidableEq s] (r c : s ↪ Fin (w + 1)) (V : Matrix s s CohField)
    (iAB : (physicalRawMatrix (w + 1)).submatrix r c * V = 1)
    (iBA : V * (physicalRawMatrix (w + 1)).submatrix r c = 1)
    (hR : ∀ x, x ∈ Set.range r ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperRows (cellProfile D).2 hTop))
    (hC : ∀ x, x ∈ Set.range c ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperCols (cellProfile D).2 hTop))
    (t bot : s) (htv : (r t).val = a) (hbv : (c bot).val = 0) (hne : V bot t ≠ 0)
    (hR0 : ∀ x : Fin (w + 1), 1 ≤ x.val →
      (strideWindow hw0 x ∈ Set.range (wholeProperRows (cellProfile D).2 hTop) ↔
        (x.val ≠ a ∧ Xw Wm (x.val : ℤ) = 1)))
    (hC0 : ∀ x : Fin (w + 1), 1 ≤ x.val →
      (strideWindow hw0 x ∈ Set.range (wholeProperCols (cellProfile D).2 hTop) ↔
        Yw Wm (x.val : ℤ) = 1))
    (hg : wholeCreationCoefficients (cellProfile D).2 hTop 0 = 1) :
    (emptyRibbonPhysicalQ D hTop).submatrix (strideWindow hw0) (strideWindow hw0) =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
        (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) := by
  have hcut0 : HasPhysicalSquareCutBefore D 0 := by
    intro i; exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨hg0, s0, r0, c0, V0, hAV0, hVA0, hr0, hc0, hQ0⟩ :=
    link_window_data D hTop (t := 0) (d := w + 1) hw0 hcut0 hcap0
  have rowIff : ∀ x : Fin (w + 1), strideWindow ht₁ x ∈
      Set.range (wholeProperRows (cellProfile D).2 hTop) ↔ Xw D ((t₁ + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_row_mem_iff_Xw D hD hTop (p := t₁ + x.val) (by omega)
      (by have := x.isLt; omega) (by have := x.isLt; omega)
  have colIff : ∀ x : Fin (w + 1), strideWindow ht₁ x ∈
      Set.range (wholeProperCols (cellProfile D).2 hTop) ↔ Yw D ((t₁ + x.val : ℕ) : ℤ) = 1 :=
    fun x => proper_col_mem_iff_Yw D hD hTop (p := t₁ + x.val) (by omega)
      (by have := x.isLt; omega) (by have := x.isLt; omega)
  obtain ⟨hz0r, hz0c⟩ := position_zero_not_proper (D := D) hTop (by omega : 0 < n + 1)
  have hrr : Set.range (rowsWithout r t) = Set.range r0 := by
    ext x
    rw [mem_range_rowsWithout, hr0 x]
    have hxl := x.isLt
    by_cases hx : x.val = 0
    · have hxe : strideWindow hw0 x = ⟨0, by omega⟩ := Fin.ext (by simp [strideWindow, hx])
      rw [hxe]
      constructor
      · rintro ⟨hx1, -⟩
        exfalso
        have h := (rowIff x).mp ((hR x).mp hx1)
        rw [(hwords x.val (by omega)).1, hx, Nat.cast_zero, Xw_zero] at h
        omega
      · intro h; exact (hz0r h).elim
    · have hx1 : 1 ≤ x.val := by omega
      rw [hR0 x hx1, hR x, rowIff x, (hwords x.val (by omega)).1]
      constructor
      · rintro ⟨h, hne'⟩
        exact ⟨fun hh => hne' (Fin.ext (by rw [hh, htv])), h⟩
      · rintro ⟨hne', h⟩
        exact ⟨h, fun hh => hne' (by rw [← htv, hh])⟩
  have hcc : Set.range (colsWithout c bot) = Set.range c0 := by
    ext x
    rw [mem_range_colsWithout, hc0 x]
    have hxl := x.isLt
    by_cases hx : x.val = 0
    · have hxe : strideWindow hw0 x = ⟨0, by omega⟩ := Fin.ext (by simp [strideWindow, hx])
      rw [hxe]
      constructor
      · rintro ⟨-, hne'⟩
        exfalso
        apply hne'
        exact Fin.ext (by rw [hx, hbv])
      · intro h; exact (hz0c h).elim
    · have hx1 : 1 ≤ x.val := by omega
      rw [hC0 x hx1, hC x, colIff x, (hwords x.val (by omega)).2]
      constructor
      · rintro ⟨h, -⟩; exact h
      · intro h
        exact ⟨h, fun hh => hx (by rw [hh]; exact hbv)⟩
  have hmin := (inverse_minor_eq_schur ((physicalRawMatrix (w + 1)).submatrix r c) V iAB iBA
    t bot hne).1
  have hemb := embedded_eq_of_range (physicalRawMatrix (w + 1)) (rowsWithout r t)
    (colsWithout c bot) (minorInverse V t bot) r0 c0 V0 hrr hcc (by exact hmin) hVA0
  rw [hQ0, ← hemb]

end SkewRestorationBash
