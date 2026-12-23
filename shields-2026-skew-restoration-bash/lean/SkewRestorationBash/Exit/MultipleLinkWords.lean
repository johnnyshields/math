/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleSlotValues

/-!
# The closed words of a link are the mate's

At a position `k` of the link, `0 < k < Q.xi 0`, not the deleted row or column, the link's row and
column bits are the mate's bits at `k + ζ_L`.  The two bits are the closed words
(`original_profile_proper_flag_words`), and each is `0` or `1`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

section Words

variable {F v u n' : ℕ}

/-- **The words of a link at a non-deleted position.** -/
theorem link_words_transfer {H : Diagram} (hH : IsConnectedSkew H)
    (h : LinkHyps (cellProfile H).2 F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard (cellProfile H).2 h).row) (hQz : Q.zeta = (linkBoard (cellProfile H).2 h).col)
    (hLcut : ∀ hlt : F + n' + 3 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨F + n' + 3, by have := h.hL; omega⟩ <
      (cellProfile H).2.zeta ⟨F + n' + 1, by have := h.hL; omega⟩)
    (hFcut : ∀ hF : 0 < F, (cellProfile H).2.xi ⟨F + 1, by have := h.hL; omega⟩ <
      (cellProfile H).2.zeta ⟨F - 1, by have := h.hL; omega⟩)
    {k z : ℕ} (hk0 : 0 < k) (hk : (k : ℤ) < Q.xi 0)
    (hz : (cellProfile H).2.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ = (z : ℤ)) (hkz : k + z < span H)
    (hdelR : ((k + z : ℕ) : ℤ) ≠ (cellProfile H).2.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩)
    (hdelC : ((k + z : ℕ) : ℤ) ≠ (cellProfile H).2.zeta ⟨v, by
      have := h.hL; have := h.hvu; have := h.huL; omega⟩) :
    Xw Q.cells (k : ℤ) = Xw H ((k + z : ℕ) : ℤ) ∧ Yw Q.cells (k : ℤ) = Yw H ((k + z : ℕ) : ℤ) := by
  let Qc := SkewRibbonPeriod.toCornerProfile Q
  have hspanQ : (span Q.cells : ℤ) = Q.xi 0 := by
    change (CornerGluing.span Qc.cells : ℤ) = _
    rw [Qc.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
    rfl
  have hconn : IsConnectedSkew Q.cells := Q.isConnectedSkew_cells
  have hkS : (k : ℤ) < (span Q.cells : ℤ) := by rw [hspanQ]; exact hk
  have hkpos : (0 : ℤ) < k := by exact_mod_cast hk0
  have hpos : ((k + z : ℕ) : ℤ) = (k : ℤ) + (cellProfile H).2.zeta ⟨F + n' + 1, by
      have := h.hL; omega⟩ := by rw [hz]; push_cast; ring
  have hR := link_row_mem_iff (cellProfile H).2 h Q hQx (x := (k : ℤ)) hkpos hk hLcut
  have hC := link_col_mem_iff (cellProfile H).2 h Q hQx hQz (x := (k : ℤ)) hkpos hk hFcut
  rw [← hpos] at hR hC
  have hQw := original_profile_proper_flag_words Qc (k := (k : ℤ)) hkpos hkS
  have hHr := rows_mem_iff_word hH (x := k + z) (by omega) hkz
  have hHc := cols_mem_iff_word hH (x := k + z) (by omega) hkz
  constructor
  · rcases Xw_bit hconn (k := (k : ℤ)) hkpos.le hkS.le with hb | hb
    · -- Q has no row at `k`
      rcases Xw_bit hH (k := ((k + z : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hkz.le) with hb' | hb'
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
        have h3 := hC.mpr ⟨h2, hdelC⟩
        have h4 := hQw.2.mp h3
        exact absurd (h4.symm.trans hb) one_ne_zero
    · have h1 := hQw.2.mpr hb
      have h2 := (hC.mp h1).1
      rw [hb, hHc.mp h2]

end Words

end SkewRestorationBash
