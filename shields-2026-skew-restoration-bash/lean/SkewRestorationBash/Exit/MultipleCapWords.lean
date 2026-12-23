/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleFirstPeriodCut

/-!
# The closed words of the top cap, and its first-period cut

The top cap starts at the least column `a p` of the highest occurrence.  Its closed words at a
position `k`, `0 < k < Q.xi 0`, other than the deleted row, are the mate's at `k + ζ_l`; and, as for
the link, the cap's own diagram has a square cut at `p` when the occurrence's first period has one.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

section Cap

variable {f l : ℕ}

/-- **The words of the top cap at a non-deleted position.** -/
theorem cap_words_transfer {H : Diagram} (hH : IsConnectedSkew H)
    (h : CapHyps (cellProfile H).2 f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (capBoard (cellProfile H).2 h).col)
    (hLcut : ∀ hlt : l + 2 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨l + 2, by omega⟩ <
      (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩)
    {k z : ℕ} (hk0 : 0 < k) (hk : (k : ℤ) < Q.xi 0)
    (hz : (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩ = (z : ℤ)) (hkz : k + z < span H)
    (hdelR : ((k + z : ℕ) : ℤ) ≠ (cellProfile H).2.xi ⟨f + 1, by
      have := h.hl; have := h.hfl; omega⟩) :
    Xw Q.cells (k : ℤ) = Xw H ((k + z : ℕ) : ℤ) ∧ Yw Q.cells (k : ℤ) = Yw H ((k + z : ℕ) : ℤ) := by
  have hl := h.hl
  have hfl := h.hfl
  let Qc := SkewRibbonPeriod.toCornerProfile Q
  have hspanQ : (span Q.cells : ℤ) = Q.xi 0 := by
    change (CornerGluing.span Qc.cells : ℤ) = _
    rw [Qc.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
    rfl
  have hconn : IsConnectedSkew Q.cells := Q.isConnectedSkew_cells
  have hkS : (k : ℤ) < (span Q.cells : ℤ) := by rw [hspanQ]; exact hk
  have hkpos : (0 : ℤ) < k := by exact_mod_cast hk0
  have hpos : ((k + z : ℕ) : ℤ) = (k : ℤ) + (cellProfile H).2.zeta ⟨l, by omega⟩ := by
    rw [hz]; push_cast; ring
  have hR := cap_row_mem_iff (cellProfile H).2 h Q hQx (x := (k : ℤ)) hkpos hLcut
  have hC := cap_col_mem_iff (cellProfile H).2 h Q hQz (x := (k : ℤ)) hkpos
  rw [← hpos] at hR hC
  have hQw := original_profile_proper_flag_words Qc (k := (k : ℤ)) hkpos hkS
  have hHr := rows_mem_iff_word hH (x := k + z) (by omega) hkz
  have hHc := cols_mem_iff_word hH (x := k + z) (by omega) hkz
  constructor
  · rcases Xw_bit hconn (k := (k : ℤ)) hkpos.le hkS.le with hb | hb
    · rcases Xw_bit hH (k := ((k + z : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hkz.le) with hb' | hb'
      · rw [hb, hb']
      · exfalso
        have h2 := hHr.mpr hb'
        have h3 := hR.mpr ⟨h2, hdelR⟩
        have h4 := hQw.1.mp h3
        exact absurd (h4.symm.trans hb) one_ne_zero
    · have h1 := hQw.1.mpr hb
      have h2 := (hR.mp h1).1
      rw [hb, hHr.mp h2]
  · rcases Yw_bit hconn (k := (k : ℤ)) hkpos.le hkS.le with hb | hb
    · rcases Yw_bit hH (k := ((k + z : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hkz.le) with hb' | hb'
      · rw [hb, hb']
      · exfalso
        have h2 := hHc.mpr hb'
        have h3 := hC.mpr h2
        have h4 := hQw.2.mp h3
        exact absurd (h4.symm.trans hb) one_ne_zero
    · have h1 := hQw.2.mpr hb
      have h2 := hC.mp h1
      rw [hb, hHc.mp h2]

/-- **The top cap has a square cut at `p` when the highest occurrence's chart has.** -/
theorem cap_first_period_cut {H C : Diagram} (hH : IsConnectedSkew H) (hC : IsConnectedSkew C)
    (h : CapHyps (cellProfile H).2 f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (capBoard (cellProfile H).2 h).col)
    (hLcut : ∀ hlt : l + 2 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨l + 2, by omega⟩ <
      (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩)
    {p z S : ℕ} (hp : 0 < p) (hSp : p ≤ S)
    (hz : (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩ = (z : ℤ))
    (hξ : (cellProfile H).2.xi ⟨f + 1, by have := h.hl; have := h.hfl; omega⟩ =
      ((z + S : ℕ) : ℤ))
    (hQtop : S < ((Q.topVar : ℕ) : ℤ).toNat)
    (hzp : z + p < span H)
    (hwords : ∀ k : ℕ, 0 < k → k < p →
      Xw H ((z + k : ℕ) : ℤ) = Xw C (k : ℤ) ∧ Yw H ((z + k : ℕ) : ℤ) = Yw C (k : ℤ))
    (hCcut : HasPhysicalSquareCutBefore C p) (hCp : p - 1 < span C) :
    HasPhysicalSquareCutBefore Q.cells p := by
  have hl := h.hl
  have hfl := h.hfl
  have hconnQ : IsConnectedSkew Q.cells := Q.isConnectedSkew_cells
  let Qc := SkewRibbonPeriod.toCornerProfile Q
  have hspanQ : (span Q.cells : ℤ) = Q.xi 0 := by
    change (CornerGluing.span Qc.cells : ℤ) = _
    rw [Qc.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
    rfl
  have h4 : (Q.topVar : ℤ) = Q.xi 0 := Q.topVar_coe
  have hQxi : (S : ℤ) < Q.xi 0 := by
    rw [← h4]; simpa using hQtop
  have hpQ : p - 1 < span Q.cells := by
    have : (((p - 1 : ℕ)) : ℤ) < (span Q.cells : ℤ) := by
      rw [hspanQ]
      have : ((p : ℕ) : ℤ) ≤ (S : ℤ) := by exact_mod_cast hSp
      have h6 : (((p - 1 : ℕ)) : ℤ) < (p : ℤ) := by
        have : 0 < p := hp
        omega
      linarith
    exact_mod_cast this
  have hQcut := physical_square_cut_after_iff_word_height hconnQ hpQ
  have hCcut' := (physical_square_cut_after_iff_word_height hC hCp).mp (by
    rwa [Nat.sub_add_cancel hp] at *)
  rw [← Nat.sub_add_cancel hp, hQcut]
  rw [← hCcut']
  unfold hwd
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  by_cases h0 : i = 0
  · subst h0; simp [Xw_zero, Yw_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) := ⟨i.toNat, (Int.toNat_of_nonneg hi.1).symm⟩
    have hk0 : 0 < k := by
      have : k ≠ 0 := fun e => h0 (by rw [e]; rfl)
      omega
    have hkp : k < p := by
      have := hi.2
      have : (k : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by simpa using this
      omega
    have hkz : k + z < span H := by omega
    have hk : (k : ℤ) < Q.xi 0 := by
      have : (k : ℤ) < (S : ℤ) := by exact_mod_cast (by omega : k < S)
      linarith
    have hdelR : ((k + z : ℕ) : ℤ) ≠ (cellProfile H).2.xi ⟨f + 1, by omega⟩ := by
      rw [hξ]; push_cast; omega
    obtain ⟨hx, hy⟩ := cap_words_transfer hH h Q hQx hQz hLcut hk0 hk hz hkz hdelR
    obtain ⟨hx', hy'⟩ := hwords k hk0 hkp
    have e : k + z = z + k := by ring
    rw [e] at hx hy
    rw [hx, hy, hx', hy']

end Cap

end SkewRestorationBash
