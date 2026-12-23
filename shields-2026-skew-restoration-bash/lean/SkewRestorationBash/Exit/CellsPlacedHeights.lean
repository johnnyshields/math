/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPlacedBlock

/-!
# A block between two height-one positions is a placed component

A connected diagram whose height word is `1` at the positions `q - 1` and `q + L` and stays
at least `2` on `[q, q + L - 1]` has a strict cut before `q` and before `q + L + 1` and none
between, so the block `[q, q + L]` is a placed component.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (colPos colPos_cast rowPos rowPos_cast)

/-- **A block between two height-one positions is a placed component.** -/
theorem placed_of_heights {D : Diagram} (hD : IsConnectedSkew D) {q L : ℕ} (hq : 1 ≤ q)
    (hL : 0 < L) (hspan : q + L < span D)
    (h0 : hwd D ((q - 1 : ℕ) : ℤ) = 1) (h1 : hwd D ((q + L : ℕ) : ℤ) = 1)
    (hmid : ∀ c : ℕ, q ≤ c → c < q + L → 2 ≤ hwd D (c : ℤ)) :
    PlacedPositiveComponent (chartBeta D) q (q + L) := by
  obtain ⟨n, hn⟩ : ∃ n, span D = n + 1 := ⟨span D - 1, by omega⟩
  have hT := cells_top_of_span hD hn
  have c0 : HasPhysicalSquareCutBefore D q := by
    have := (physical_square_cut_after_iff_word_height hD (w := q - 1) (by omega)).mpr h0
    have e : q - 1 + 1 = q := by omega
    rwa [e] at this
  have c1 : HasPhysicalSquareCutBefore D (q + L + 1) :=
    (physical_square_cut_after_iff_word_height hD (w := q + L) hspan).mpr h1
  have hno : ∀ c, q < c → c ≤ q + L →
      ¬ HasSquareCutBefore (rowPos (chartBeta D)) (colPos (chartBeta D)) c := by
    intro c hc1 hc2 hcut
    have hc' : HasPhysicalSquareCutBefore D (c - 1 + 1) := by
      have e : c - 1 + 1 = c := by omega
      rw [e]; exact hcut
    have := (physical_square_cut_after_iff_word_height hD (w := c - 1) (by omega)).mp hc'
    have h2 := hmid (c - 1) (by omega) (by omega)
    omega
  have hY : Yw D (q : ℤ) = 1 := by
    have hs := hwd_succ D (k := ((q - 1 : ℕ) : ℤ)) (by omega)
    have e : ((q - 1 : ℕ) : ℤ) + 1 = (q : ℤ) := by omega
    rw [e] at hs
    have h2 := hmid q le_rfl (by omega)
    have hXb := Xw_bit hD (k := (q : ℤ)) (by omega) (by omega)
    have hYb := Yw_bit hD (k := (q : ℤ)) (by omega) (by omega)
    omega
  have hpm := proper_col_mem_iff_Yw D hD hT (p := q) hq (by omega) (by omega)
  obtain ⟨i0, hi0⟩ := hpm.mpr hY
  have hcol : colPos (chartBeta D) i0 = q := by
    rw [colPos_chartBeta_eq hT, hi0]
  exact placed_of_cuts_no_inner (profileBetaDiagram_connected _) (cellProfile D).2.zeta_last
    hL i0 hcol c0 c1 hno

end SkewRestorationBash
